# /// script
# requires-python = ">=3.11"
# dependencies = ["z3-solver==4.15.3.0"]
# ///
"""Validate the executable egglog registry: `uv run tools/verify_rules.py`.

Each concrete-width query uses symbolic IR values. Widths themselves are SMT
integers for guard feasibility, sort preservation and (where applicable) the
algebraic proof. Z3 has no variable-width bitvector sort.
"""

import itertools
import operator
import re
import sys
from dataclasses import dataclass
from pathlib import Path

import z3

REGISTRY = Path(__file__).resolve().parents[1] / "crates/ir-passes/src/saturate.egg"
WIDTHS = (1, 2, 8, 32, 64, 128, 512, 513, 514, 515)
MAX_WIDTH = 65535  # ir-core Width is a positive u16.
MAX_LITERAL = 65535  # K and the OnesLshr count use u16 immediates.


class Infeasible(ValueError):
    pass


class Counterexample(ValueError):
    pass


@dataclass(frozen=True)
class Rule:
    name: str
    lhs: tuple
    rhs: tuple
    guards: tuple


def rules(source: str) -> list[Rule]:
    """Read the engine's S-expressions; reject unfamiliar executable forms."""
    stack: list[list] = []
    result = []
    names = set()
    name = None
    for token in re.findall(r";[^\n]*|[()]|[^\s();]+", source):
        if token.startswith(";"):
            if match := re.fullmatch(r";\s*rule:\s*([a-z0-9][a-z0-9-]*)\s*", token):
                if stack or name or match[1] in names:
                    raise ValueError(f"misplaced or duplicate rule label: {token}")
                name = match[1]
            elif re.match(r";\s*rule:", token):
                raise ValueError(f"malformed rule label: {token}")
        elif token == "(":
            stack.append([])
        elif token == ")" and stack:
            form = tuple(stack.pop())
            if stack:
                stack[-1].append(form)
            elif name is None and (form[:1] == ("datatype",) or form == ("function", "Root", ("i64",), "E", ":no-merge")):
                continue
            elif form and form[0] == "rewrite" and name is not None:
                match form:
                    case ("rewrite", tuple(lhs), rhs):
                        guards = ()
                    case ("rewrite", tuple(lhs), rhs, ":when", tuple(guards)):
                        pass
                    case _:
                        raise ValueError(f"{name}: unsupported rewrite syntax: {form}")
                result.append(Rule(name, lhs, rhs, guards))
                names.add(name)
                name = None
            else:
                raise ValueError(f"unsupported or unlabelled top-level form: {form}")
        elif stack and token != ")":
            stack[-1].append(token)
        else:
            raise ValueError(f"unexpected token: {token}")
    if stack or name or not result:
        raise ValueError("unclosed, unlabelled, or empty rule registry")
    return result


BINARY = {
    "Add": operator.add,
    "Sub": operator.sub,
    "Mul": operator.mul,
    "And": operator.and_,
    "Or": operator.or_,
    "Xor": operator.xor,
    "Shl": operator.lshift,
    "Lshr": z3.LShR,
    "Ashr": operator.rshift,
    "Rotl": z3.RotateLeft,
    "Rotr": z3.RotateRight,
}
SHIFT = {"Shl", "Lshr", "Ashr", "Rotl", "Rotr"}
UNARY = {"Not": operator.invert, "Neg": operator.neg}
COMPARE = {
    "Eq": operator.eq,
    "Ne": operator.ne,
    "Ult": z3.ULT,
    "Ule": z3.ULE,
    "Slt": operator.lt,
    "Sle": operator.le,
}


@dataclass(frozen=True)
class Term:
    op: str
    width: z3.ArithRef
    args: tuple = ()
    payload: str | z3.ArithRef | None = None


class Model:
    """The typed match domain of a single rewrite, obtained from its syntax."""

    def __init__(self, rule: Rule):
        self.ints = {}
        self.widths = set()
        self.values = {}
        self.shift_inputs = set()
        self.constraints = []
        self.left = self.term(rule.lhs)
        self.guards = [self.guard(g) for g in rule.guards]
        self.match = z3.simplify(z3.And(*self.constraints, *self.guards))
        self.constraints.clear()
        self.right = self.term(rule.rhs, self.left.width, rhs=True)
        self.well_sorted = z3.simplify(z3.And(*self.constraints))

    def integer(self, expr, bind=False):
        if isinstance(expr, str) and re.fullmatch(r"-?\d+", expr):
            return z3.IntVal(int(expr))
        if isinstance(expr, str) and re.fullmatch(r"[a-z][a-z0-9_]*", expr):
            if expr not in self.ints:
                if not bind:
                    raise ValueError(f"unbound integer metavariable: {expr}")
                self.ints[expr] = z3.Int(f"integer:{expr}")
            return self.ints[expr]
        match expr:
            case ("+", a, b):
                return self.integer(a) + self.integer(b)
            case ("-", a, b):
                return self.integer(a) - self.integer(b)
            case _:
                raise ValueError(f"unsupported integer expression: {expr}")

    def guard(self, form):
        operators = {"=": operator.eq, "!=": operator.ne, "<": operator.lt, "<=": operator.le,
                     ">": operator.gt, ">=": operator.ge}
        match form:
            case (op, a, b) if op in operators:
                return operators[op](self.integer(a), self.integer(b))
            case _:
                raise ValueError(f"unsupported rewrite guard: {form}")

    def width(self, expr, rhs):
        w = self.integer(expr, not rhs)
        if not rhs and isinstance(expr, str) and expr in self.ints:
            self.widths.add(expr)
        self.constraints.extend((w >= 1, w <= MAX_WIDTH))
        return w

    def term(self, form, expected=None, *, rhs=False):
        def child(expr, w):
            return self.term(expr, w, rhs=rhs)

        match form:
            case str(name):
                if name not in self.values:
                    if rhs or expected is None:
                        raise ValueError(f"unbound value metavariable: {name}")
                    self.values[name] = expected
                t = Term("Var", self.values[name], payload=name)
            case ("K", bits, literal):
                w = self.width(bits, rhs)
                k = self.integer(literal, not rhs)
                self.constraints.extend((k >= 0, k <= MAX_LITERAL))
                # No exponentiation of symbolic widths: u16 K already fits at >=16.
                self.constraints.extend(z3.Implies(w == n, k < 2**n) for n in range(1, 16))
                t = Term("K", w, payload=k)
            case ("Ones", bits):
                t = Term("Ones", self.width(bits, rhs))
            case (op, bits, literal) if op in ("OnesLshr", "Pow2"):
                w = self.width(bits, rhs)
                k = self.integer(literal, not rhs)
                self.constraints.extend((k >= 0, k <= MAX_LITERAL if op == "OnesLshr" else k < w))
                t = Term(op, w, payload=k)
            case (op, bits, a, b) if op in BINARY or op in COMPARE:
                w = self.width(bits, rhs)
                if op in SHIFT and isinstance(b, str):
                    self.shift_inputs.add(b)
                result = z3.IntVal(1) if op in COMPARE else w
                t = Term(op, result, (child(a, w), child(b, w)))
            case (op, bits, a) if op in UNARY or op == "Sign":
                w = self.width(bits, rhs)
                result = z3.IntVal(1) if op == "Sign" else w
                t = Term(op, result, (child(a, w),))
            case (op, out, orig, a) if op in ("Zext", "Sext", "Low"):
                w, src = self.width(out, rhs), self.width(orig, rhs)
                self.constraints.append(w <= src if op == "Low" else w >= src)
                t = Term(op, w, (child(a, src),))
            case ("Slice", out, orig, low, a):
                w, src = self.width(out, rhs), self.width(orig, rhs)
                lo = self.integer(low, not rhs)
                self.constraints.extend((lo >= 0, lo + w <= src))
                t = Term("Slice", w, (child(a, src),), lo)
            case ("Select", bits, c, a, b):
                w = self.width(bits, rhs)
                t = Term("Select", w, (child(c, z3.IntVal(1)), child(a, w), child(b, w)))
            case _:
                raise ValueError(f"unsupported value expression: {form}")
        if expected is not None:
            self.constraints.append(t.width == expected)
        return t


def solver_for(*clauses):
    solver = z3.Solver()
    solver.set(timeout=2_000)
    solver.add(*clauses)
    return solver


def checked(solver):
    status = solver.check()
    if status == z3.unknown:
        raise ValueError(f"Z3 returned unknown: {solver.reason_unknown()}")
    return status


def ground(expression, replacements):
    return z3.simplify(z3.substitute(expression, *replacements))


def bitvector(term, replacements, amounts):
    """IR semantics over one concrete selection of width parameters."""
    w = ground(term.width, replacements).as_long()
    op = term.op
    if op == "Var":
        if term.payload in amounts:
            return z3.BitVecVal(amounts[term.payload], w)
        return z3.BitVec(f"value:{term.payload}", w)
    if op == "K":
        k = ground(term.payload, replacements)
        return z3.BitVecVal(k.as_long(), w) if z3.is_int_value(k) else z3.Int2BV(k, w)
    if op == "Ones":
        return z3.BitVecVal(-1, w)
    if op in ("OnesLshr", "Pow2"):
        k = ground(term.payload, replacements)
        amount = z3.BitVecVal(k.as_long(), w) if z3.is_int_value(k) else z3.Int2BV(k, w)
        if op == "Pow2":
            return z3.BitVecVal(1, w) << amount
        # A natural count need not fit in w bits. Test saturation before using
        # the truncated BV count, which is exact on the non-saturating branch.
        return z3.If(k >= w, z3.BitVecVal(0, w), z3.LShR(z3.BitVecVal(-1, w), amount))
    args = [bitvector(a, replacements, amounts) for a in term.args]
    if op in BINARY:
        return BINARY[op](*args)
    if op in UNARY:
        return UNARY[op](*args)
    if op in COMPARE:
        return z3.If(COMPARE[op](*args), z3.BitVecVal(1, 1), z3.BitVecVal(0, 1))
    a = args[0]
    match op:
        case "Zext":
            return z3.ZeroExt(w - a.size(), a)
        case "Sext":
            return z3.SignExt(w - a.size(), a)
        case "Low":
            return z3.Extract(w - 1, 0, a)
        case "Sign":
            return z3.Extract(a.size() - 1, a.size() - 1, a)
        case "Select":
            return z3.If(a != 0, args[1], args[2])
        case "Slice":
            lo = ground(term.payload, replacements)
            if z3.is_int_value(lo):
                start = lo.as_long()
                return z3.Extract(start + w - 1, start, a)
            return z3.Extract(w - 1, 0, z3.LShR(a, z3.Int2BV(lo, a.size())))
    raise ValueError(f"unsupported BV operation: {op}")


class NotInAlgebra(Exception):
    """An expression does not belong to one of the width-generic proof models."""


def integer_value(term):
    """Ring operations and complement commute with reduction mod 2**w."""
    match term.op:
        case "Var":
            return z3.Int(f"value:{term.payload}")
        case "K":
            return term.payload
        case "Ones":
            return z3.IntVal(-1)
        case "Add" | "Sub" | "Mul":
            return BINARY[term.op](*(integer_value(a) for a in term.args))
        case "Neg":
            return -integer_value(term.args[0])
        case "Not":
            return -1 - integer_value(term.args[0])
        case _:
            raise NotInAlgebra


class IndexedBits:
    """Per-bit semantics over a symbolic width and arbitrary input bit functions."""

    def __init__(self):
        self.inputs = {}
        self.counts = {}
        self.rotations = {}
        self.constraints = []
        self.quantifiers = itertools.count()

    def count(self, term):
        if term.op == "K":
            return term.payload
        if term.op == "Var":
            n = self.counts.setdefault(term.payload, z3.Int(f"unsigned:{term.payload}"))
            # Overapproximate unsigned counts; even if this variable is also used
            # as data, validity for all counts and bit patterns implies validity
            # for the correlated ones that occur in the IR.
            self.constraints.append(n >= 0)
            return n
        raise NotInAlgebra

    def rotation(self, count, width):
        key = (count, width)
        if key not in self.rotations:
            r = z3.Int(f"rotate:{len(self.rotations)}")
            # The true count modulo w satisfies these constraints. Sharing the
            # representative for repeated (count, w) is essential for inverses.
            self.constraints.extend((r >= 0, r < width, z3.Implies(count < width, r == count)))
            self.rotations[key] = r
        return self.rotations[key]

    def bit(self, term, i):
        op, w = term.op, term.width
        if op == "Var":
            if term.payload not in self.inputs:
                self.inputs[term.payload] = z3.Function(f"bits:{term.payload}", z3.IntSort(), z3.BoolSort())
            return self.inputs[term.payload](i)
        if op == "Ones":
            return z3.BoolVal(True)
        if op == "OnesLshr":
            return i + term.payload < w
        if op == "Pow2":
            return i == term.payload
        if op == "K":
            k = term.payload
            if z3.is_int_value(k):
                return z3.Or(*(i == j for j in range(16) if k.as_long() >> j & 1))
            return z3.Or(*(z3.And(i == j, k / 2**j % 2 == 1) for j in range(16)))
        a, *rest = term.args
        match op:
            case "Slice":
                return self.bit(a, i + term.payload)
            case "Not":
                return z3.Not(self.bit(a, i))
            case "And" | "Or" | "Xor":
                combine = {"And": z3.And, "Or": z3.Or, "Xor": z3.Xor}[op]
                return combine(self.bit(a, i), self.bit(rest[0], i))
            case "Low":
                return self.bit(a, i)
            case "Sign":
                return self.bit(a, a.width - 1)
            case "Zext":
                return z3.And(i < a.width, self.bit(a, i))
            case "Sext":
                return self.bit(a, z3.If(i < a.width, i, a.width - 1))
            case "Shl" | "Lshr" | "Ashr" | "Rotl" | "Rotr":
                n = self.count(rest[0])
                if op in ("Rotl", "Rotr"):
                    n = self.rotation(n, w)
                match op:
                    case "Shl":
                        return z3.And(i >= n, self.bit(a, i - n))
                    case "Lshr":
                        return z3.And(i + n < w, self.bit(a, i + n))
                    case "Ashr":
                        return self.bit(a, z3.If(i + n < w, i + n, w - 1))
                    case "Rotl":
                        return self.bit(a, z3.If(i >= n, i - n, i - n + w))
                    case "Rotr":
                        return self.bit(a, z3.If(i + n < w, i + n, i + n - w))
            case "Select":
                b, c = rest
                return z3.If(self.bit(a, z3.IntVal(0)), self.bit(b, i), self.bit(c, i))
            case "Eq" | "Ne" | "Ult" | "Ule" | "Slt" | "Sle":
                return self.compare(op, a, rest[0])
        raise NotInAlgebra

    def compare(self, op, a, b):
        # Equality is agreement at all indices. An unsigned comparison is
        # decided by the most-significant bit where its operands differ.
        j = z3.Int(f"comparison-index:{next(self.quantifiers)}")
        left, right = self.bit(a, j), self.bit(b, j)
        valid = z3.And(j >= 0, j < a.width)
        equal = z3.ForAll([j], z3.Implies(valid, left == right))
        if op in ("Eq", "Ne"):
            return equal if op == "Eq" else z3.Not(equal)
        i = z3.Int(f"comparison-index:{next(self.quantifiers)}")
        agrees_above = z3.ForAll([j], z3.Implies(z3.And(j > i, valid), left == right))
        unsigned = z3.Exists([i], z3.And(i >= 0, i < a.width, agrees_above,
                                        z3.Not(self.bit(a, i)), self.bit(b, i)))
        if op in ("Ule", "Sle"):
            unsigned = z3.Or(unsigned, equal)
        if op in ("Ult", "Ule"):
            return unsigned
        sign_a, sign_b = self.bit(a, a.width - 1), self.bit(b, b.width - 1)
        return z3.If(sign_a == sign_b, unsigned, sign_a)


class UnsignedValues:
    """Translate a subset of IR to unsigned integers with symbolic powers."""

    def __init__(self):
        self.powers = {z3.IntVal(0): z3.IntVal(1)}
        self.constraints = []

    def power(self, exponent):
        exponent = z3.simplify(exponent)
        if exponent not in self.powers:
            p = z3.Int(f"power:{len(self.powers)}")
            # Overapproximate 2**exponent by its doubling laws. Every actual
            # nonnegative exponent assignment embeds in this model, and no
            # multiplication of symbolic powers is needed for these laws.
            for other, q in self.powers.items():
                delta = exponent - other
                self.constraints.extend((
                    z3.Implies(delta == 0, p == q),
                    z3.Implies(delta == 1, p == 2 * q),
                    z3.Implies(delta == -1, q == 2 * p),
                    z3.Implies(delta > 0, p >= 2 * q),
                    z3.Implies(delta < 0, q >= 2 * p),
                ))
            self.powers[exponent] = p
        return self.powers[exponent]

    def value(self, term):
        op, w = term.op, term.width
        match op:
            case "Var":
                x = z3.Int(f"unsigned-value:{term.payload}")
                self.constraints.extend((x >= 0, x < self.power(w)))
                return x
            case "K":
                return term.payload
            case "Pow2":
                return self.power(term.payload)
            case "Add":
                total = sum(self.value(a) for a in term.args)
                modulus = self.power(w)
                # Both operands are in [0, modulus); there is at most one carry.
                return z3.If(total < modulus, total, total - modulus)
            case "Low":
                a, = term.args
                x = self.value(a)
                modulus, outer = self.power(w), self.power(a.width)
                # outer is divisible by modulus for actual powers. Expose the
                # exact remainders in the first and last blocks without asking
                # the solver to discover these with non-linear arithmetic.
                tail = outer - modulus
                return z3.If(x < modulus, x, z3.If(x >= tail, x - tail, x % modulus))
            case "Sext":
                a, = term.args
                x = self.value(a)
                source_modulus, sign = self.power(a.width), self.power(a.width - 1)
                return z3.If(x < sign, x, x + self.power(w) - source_modulus)
            case "Eq" | "Ne" | "Ult" | "Ule":
                a, b = map(self.value, term.args)
                compare = {"Eq": operator.eq, "Ne": operator.ne, "Ult": operator.lt, "Ule": operator.le}
                return z3.If(compare[op](a, b), 1, 0)
        raise NotInAlgebra


def parametric(model):
    # A BV equality is a zero test on the difference of its operands in the
    # same modulo ring, including when those operands wrap. Compare differences
    # as integer polynomials; equality (up to sign) carries over to every w.
    if model.left.op == model.right.op and model.left.op in ("Eq", "Ne"):
        try:
            a, b = [integer_value(t) for t in model.left.args]
            c, d = [integer_value(t) for t in model.right.args]
            query = solver_for(model.match, z3.Or(
                model.left.args[0].width != model.right.args[0].width,
                z3.And(a - b != c - d, a - b != d - c),
            ))
            if query.check() == z3.unsat:
                return "integer congruence modulo 2^w"
        except NotInAlgebra:
            pass
    try:
        left, right = integer_value(model.left), integer_value(model.right)
        query = solver_for(model.match, left != right)
        if query.check() == z3.unsat:
            return "integer identity modulo 2^w"
    except NotInAlgebra:
        pass
    bits = IndexedBits()
    i = z3.Int("result-bit-index")
    try:
        left, right = bits.bit(model.left, i), bits.bit(model.right, i)
    except NotInAlgebra:
        pass
    else:
        query = solver_for(model.match, i >= 0, i < model.left.width, *bits.constraints, left != right)
        if query.check() == z3.unsat:
            return "symbolic bit index and width"
    values = UnsignedValues()
    try:
        left, right = values.value(model.left), values.value(model.right)
    except NotInAlgebra:
        return None
    query = solver_for(model.match, *values.constraints, left != right)
    return "symbolic powers and unsigned values" if query.check() == z3.unsat else None


def check_instance(model, replacements, premise, algebra):
    # Expensive wide symbolic barrel shifts are already covered by the bit-index
    # proof. Cross-check actual bitvectors at endpoints and around saturation,
    # preserving all other operand bits as symbolic. Narrow counts stay symbolic.
    boundary = {}
    if algebra:
        for name in sorted(model.shift_inputs):
            w = ground(model.values[name], replacements).as_long()
            if w > 8:
                boundary[name] = (0, 1, w - 1, w, w + 1, 2**w - 1)
    for selected in itertools.product(*boundary.values()):
        amounts = dict(zip(boundary, selected, strict=True))
        left, right = (bitvector(term, replacements, amounts) for term in (model.left, model.right))
        disequality = z3.simplify(left != right)
        if not z3.is_false(disequality):
            solver = solver_for(premise, disequality)
            if checked(solver) == z3.sat:
                assignment = solver.model()
                widths = ", ".join(f"{var}={value}" for var, value in replacements)
                lhs, rhs = (assignment.eval(t, model_completion=True) for t in (left, right))
                raise Counterexample(f"{widths}, sampled counts={amounts}: {lhs} != {rhs}\n{assignment}")


def prove(rule: Rule) -> tuple[int, str]:
    model = Model(rule)
    feasible = solver_for(model.match)
    if checked(feasible) != z3.sat:
        raise Infeasible("no well-typed match satisfies the guard")
    witness = feasible.model()
    ill_sorted = solver_for(model.match, z3.Not(model.well_sorted))
    if checked(ill_sorted) != z3.unsat:
        raise ValueError(f"rewrite is not sort-preserving: {ill_sorted.model()}")

    dimensions = [model.ints[w] for w in sorted(model.widths)]
    instances = 0
    algebra = parametric(model)
    extra = [v for k, v in model.ints.items() if k not in model.widths]
    for vector in itertools.product(WIDTHS, repeat=len(dimensions)):
        replacements = list(zip(dimensions, map(z3.IntVal, vector), strict=True))
        premise = ground(model.match, replacements)
        if z3.is_false(premise):
            continue
        if not z3.is_true(premise):
            solver = solver_for(premise)
            if checked(solver) == z3.unsat:
                continue
            if algebra:
                # The symbolic proof already covers every literal matching the
                # guard; BV cross-checks exercise up to two feasible valuations.
                valuation = [(v, solver.model().eval(v, model_completion=True)) for v in extra]
                check_instance(model, replacements + valuation, z3.BoolVal(True), algebra)
                solver.add(z3.Or(*(v != n for v, n in valuation)))
                if checked(solver) == z3.sat:
                    valuation = [(v, solver.model().eval(v, model_completion=True)) for v in extra]
                    check_instance(model, replacements + valuation, z3.BoolVal(True), algebra)
                instances += 1
                continue
        check_instance(model, replacements, premise, algebra)
        instances += 1
    if not instances:
        # A guard can restrict widths to a set disjoint from the standard sample.
        replacements = [(v, witness.eval(v, model_completion=True)) for v in model.ints.values()]
        check_instance(model, replacements, z3.BoolVal(True), algebra)
        instances = 1
    if not algebra:
        raise ValueError("bounded BV checks passed but no width-parametric proof was established")
    return instances, algebra


def controls():
    wrong, infeasible, wrong_bias = rules("""
        ; rule: wrong
        (rewrite (Add w a (K w 1)) a)
        ; rule: infeasible
        (rewrite (Add w a (K w 1)) a :when ((< w 1)))
        ; rule: wrong-narrowing-bias
        (rewrite (Eq w (Sext w n (Low n w a)) a)
                 (Ult w (Add w a (Pow2 w n)) (Pow2 w n))
                 :when ((< n w)))
    """)
    for rule, expected in ((wrong, Counterexample), (infeasible, Infeasible), (wrong_bias, Counterexample)):
        try:
            prove(rule)
        except expected:
            continue
        raise ValueError(f"{rule.name} control was not rejected")


def main() -> int:
    try:
        controls()
        print("controls: counterexample and infeasible condition detected")
        for rule in rules(REGISTRY.read_text(encoding="utf-8")):
            try:
                cases, algebra = prove(rule)
            except ValueError as error:
                raise ValueError(f"{rule.name}: {error}") from error
            print(f"{rule.name}: {algebra}; {cases} concrete BV width tuple(s)")
    except (OSError, ValueError, z3.Z3Exception) as error:
        print(f"rule verification failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
