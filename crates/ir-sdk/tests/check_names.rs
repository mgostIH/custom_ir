//! Independent query budgets, return admission and replayed dependence witnesses.
use ir_sat::path::Limits;
use ir_sdk::check::{
    CheckKind::{self, *},
    CheckReport, IrOptions,
    Outcome::*,
    check_ir,
};
use serde_json::json;
struct Fixture(String);
impl Fixture {
    fn new(_name: &str, text: &str) -> Self {
        Self(text.to_owned())
    }
    fn run(
        &self,
        queries: &[(CheckKind, &str)],
        options: IrOptions,
    ) -> Result<CheckReport, String> {
        let queries = queries
            .iter()
            .map(|(kind, q)| kind.parse(None, q))
            .collect::<Result<Vec<_>, _>>()?;
        check_ir(&self.0, &queries, options).map_err(|e| e.to_string())
    }
    fn refused(&self, kind: CheckKind, query: &str, expected: &str) {
        let error = self
            .run(&[(kind, query)], Default::default())
            .err()
            .expect("refused");
        assert!(error.contains(expected), "{error}");
    }
}
const SQUARES: &str = "fn @squares(%x: bv8) -> bv8 {
  entry:
    %square: bv8 = mul %x, %x
    %low: bv8 = and %square, 3:bv8
    %two: bv1 = eq %low, 2:bv8
    br_if %two, impossible, possible
  impossible:
    ret 0:bv8
  possible:
    %big: bv1 = ult 200:bv8, %x
    br_if %big, large, small
  large:
    ret %x
  small:
    ret %low
}";

const PAIR: &str = "fn @pair(%a: bv8, %b: bv8, %w: bv16) -> bv8 {
  entry:
    %lt: bv1 = ult %a, %b
    br_if %lt, less, done
  less:
    %next: bv8 = add %a, 1:bv8
    ret %next
  done:
    %neg: bv1 = slt %a, 0:bv8
    br_if %neg, negative, other
  negative:
    ret %a
  other:
    ret %b
}";
#[test]
fn check_asserts_signed_comparisons_and_value_pairs() {
    let fixture = Fixture::new("pair", PAIR);
    let positive = [
        (Assert, "negative:%a s< 0"),
        (Assert, "bb3:%0 s<= -1"),
        (Assert, "negative:%a s>= -0x80"),
        (Assert, "negative:%a >=u 0x80"),
        (Assert, "less:%a <u %b"),
        (Assert, "less:%next <=u %1"),
        (Assert, "bb4:%0 >= %b"),
        (Assert, "negative:%a >u 127"),
    ];
    let report = fixture
        .run(&positive, Default::default())
        .expect("signed assertions");
    assert_eq!(report.outcome(), Holds);
    let rows = fixture
        .run(
            &[(Assert, "negative:%a s> -128"), (Assert, "less:%a s< %b")],
            Default::default(),
        )
        .expect("negative")
        .into_results();
    let records = serde_json::to_value(rows).expect("witness");
    assert_eq!(records[0]["witness"]["values"][0], "0x80");
    let values = &records[1]["witness"]["values"];
    let parse = |i: usize| {
        u8::from_str_radix(
            values[i].as_str().expect("hex").trim_start_matches("0x"),
            16,
        )
        .expect("value")
    };
    let (a, b) = (parse(0), parse(1));
    assert!(a < b && (a as i8) >= (b as i8));
    for (query, reason) in [
        ("less:%a == %w", "different widths: 8 and 16 bits"),
        (
            "negative:%a == %next",
            "%4 is not in scope at the terminator of bb3",
        ),
        (
            "negative:%next == 1",
            "%4 is not in scope at the terminator of bb3",
        ),
        (
            "negative:%a s< 128",
            "does not fit the 8-bit operand of s<: -128..=127",
        ),
        (
            "negative:%a < -1",
            "does not fit the 8-bit operand of <: 0..=255",
        ),
        ("negative:%a == -129", "does not fit"),
        ("negative:%a s<", "invalid assertion constant"),
        ("negative:%a => 1", "expected an operator"),
        ("negative:%a == %nothing", "unknown value \"%nothing\""),
        (
            "negative:%as<0",
            "hint: add a space before signed operators like '%v s< 0'",
        ),
    ] {
        fixture.refused(Assert, query, reason);
    }
}
#[test]
fn check_loop_bounds_are_outer_only() {
    let fixture = Fixture::new(
        "loop",
        "fn @scan(%skip: bv1) -> bv8 {
        entry:
            br_if %skip, early, start
        early:
            jump exit(2:bv8)
        start:
            jump header(0:bv8)
        header(%i: bv8):
            %more: bv1 = ult %i, 8:bv8
            br_if %more, next, done
        next:
            %new: bv8 = add %i, 1:bv8
            jump header(%new)
        done:
            jump exit(%i)
        exit(%ret: bv8):
            ret %ret
    }",
    );
    let report = fixture
        .run(&[(Bounds, "exit:%ret")], Default::default())
        .expect("bounds");
    let row = report.into_results().remove(0).into_record();
    assert_eq!(row["outer"]["unsigned"], serde_json::json!([2, 8]));
    assert_eq!(row["verdict"], "sound_outer_bounds");
    assert_eq!(row["evidence_kind"], "inductive_projection");
    assert_eq!(row["projection_exact"], false);
    assert_eq!(row["values"], serde_json::json!([]));
}
#[test]
fn check_uses_source_names_and_distinguishes_proved_refuted_or_unknown() {
    let fixture = Fixture::new("squares", SQUARES);
    let run = |q: &[(CheckKind, &str)]| fixture.run(q, Default::default()).expect("query");
    assert_eq!(
        run(&[
            (Reach, "bb3"),
            (Bounds, "bb4:%2"),
            (Assert, "bb4:%2<=1"),
            (Assert, "bb3:%0 > 200")
        ])
        .outcome(),
        Holds
    );
    assert_eq!(
        run(&[
            (Reach, "large"),
            (Bounds, "small:%low"),
            (Assert, "large:%x > 200"),
            (Assert, "bb4:%2<=1")
        ])
        .outcome(),
        Holds
    );
    let q = run(&[
        (Bounds, "bb4:%2"),
        (Assert, "small:%low == 0"),
        (Reach, "impossible"),
    ]);
    let rows = serde_json::to_value(q.results()).expect("records");
    assert_eq!(rows[0]["outer"]["unsigned"], json!([0, 1]));
    assert_eq!(rows[1]["witness"]["values"][0], "0x1");
    assert_eq!(rows[2]["verdict"], "unreachable");
    let limited = IrOptions {
        limits: Limits {
            max_calls: 1,
            max_ticks: 1,
            ..Default::default()
        },
        ..Default::default()
    };
    let q = fixture
        .run(&[(Reach, "bb1"), (Assert, "bb4:%2<=1")], limited)
        .expect("bounded");
    assert_eq!(q.outcome(), Unknown);
    let q = fixture
        .run(
            &[(Bounds, "bb4:%2")],
            IrOptions {
                limits: Limits {
                    max_calls: 1,
                    ..Default::default()
                },
                ..Default::default()
            },
        )
        .expect("partial bounds");
    assert!(q.results()[0].detail().contains("partial"));
    for (kind, arg, reason) in [
        (Reach, "bb9", "block 9 does not exist"),
        (Assert, "bb4:%2==256", "does not fit"),
        (Bounds, "bb4:%9", "not in scope"),
        (Reach, "4", "expected a block bbN"),
        (Reach, "nowhere", "expected a block bbN or a block label"),
        (Bounds, "small:%nothing", "unknown value"),
        (Assert, "small:low", "unknown register"),
    ] {
        fixture.refused(kind, arg, reason);
    }
    let ambiguous = Fixture::new(
        "labels",
        "fn @f(%x: bv1) -> bv8 {\n entry:\n br_if %x, bb2, other\n other:\n jump spare\n spare:\n ret 2:bv8\n bb2:\n ret 1:bv8\n}",
    );
    ambiguous.refused(Reach, "bb2", "ambiguous block");
    assert_eq!(
        ambiguous
            .run(&[(Reach, "bb3"), (Reach, "other")], Default::default())
            .expect("unambiguous")
            .outcome(),
        Holds
    );
    for label in ["bb9", "bb4294967296"] {
        let f = Fixture::new(
            "source label",
            &format!("fn @f() -> () {{\n {label}:\n ret\n}}"),
        );
        assert_eq!(
            f.run(&[(Reach, label)], Default::default())
                .expect("label")
                .outcome(),
            Holds
        );
    }
}
