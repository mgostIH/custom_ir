/* Client-side search index, TOC toggles, and sortable/filterable crate table.
 * Pure vanilla JS, zero network access. Works directly over file://.
 */
(function () {
  "use strict";

  var ARTICLES = [
    {
      title: "Main Page",
      url: "index.html",
      summary: "Overview of custom_ir and sibling sat_solver (32 crates, 330,674 src + 106,745 tests Rust lines), IR levels, and README planning links.",
      keywords: "home overview portal summary readme sat_solver custom_ir statistics"
    },
    {
      title: "Architecture & Safety Boundaries",
      url: "architecture.html",
      summary: "Workspace dependency DAG, #![forbid(unsafe_code)], 3 audited crates, query/adapter isolation, deterministic whole/ policy, and sat_solver pin.",
      keywords: "architecture dag unsafe policy audited ir-cranelift ir-linux-adapter ir-mgba-adapter nondeterminism check_workspace_policy sat_solver.rev"
    },
    {
      title: "The Four IR Levels (L0–L3)",
      url: "levels.html",
      summary: "L0 machine-faithful lifting, L1 canonical SSA + 140 egglog rules, L2 additive evidence, L3 contract-bound summaries, provenance, softfloat.",
      keywords: "l0 l1 l2 l3 ssa egglog canonicalize ir-core ir-eval ir-passes softfloat block parameters provenance"
    },
    {
      title: "Crate Encyclopedia (32 Crates)",
      url: "crates.html",
      summary: "Complete sortable and filterable inventory of all 25 custom_ir crates and 7 sat_solver crates with exact src/ and tests/ line counts.",
      keywords: "crates loc lines inventory ir-core ir-eval ir-passes ir-analysis ir-index ir-report ir-protocol ir-image ir-workbench ir-runtime ir-linux-adapter ir-mgba-adapter ir-gdb-adapter ir-sat ir-cranelift ir-lean ir-fuzz ir-cli arch-common arch-gba arch-mips arch-x86 gba-image gba-replay emerald-save sat-types sat-cdcl sat-cli sat-smt sat-ipasir sat-testkit sat-bench"
    },
    {
      title: "Loaders & ISA Lifters",
      url: "lifters.html",
      summary: "Verified ELF/PE/N64/GBA byte admission behind sealed views, ARMv4T/Thumb, VR4300 MIPS III O32, x86-64 subset, and differential Unicorn oracles.",
      keywords: "elf pe n64 gba arm thumb mips o32 vr4300 x86-64 arch-gba arch-mips arch-x86 ir-image gba-image dwarf unicorn"
    },
    {
      title: "L2 Analysis & Whole-Program Index",
      url: "analysis-index.html",
      summary: "Retypd SCC-condensed solver, value/frame/effect analysis, streaming Schema V34 index, QIDX v15 cache, SCC reuse, CapturedTarget (LinkedImport) & negative-vptr secondary RTTI.",
      keywords: "retypd analysis index schema v34 qidx v15 scc reuse capturedtarget linkedimport liveepoch secondary rtti pmd col geometrydash libextensions libcocos2d"
    },
    {
      title: "Pseudocode & Structured Reports",
      url: "pseudo.html",
      summary: "Shared PseudoPlan planner/renderer, accounting verification, pseudo-json v1 (op_detail & O(1) receipts_by_block), overlays, slices, dossiers.",
      keywords: "pseudo pseudoplan pseudo-json decompile ir-report overlay slice dossier op_detail receipts_by_block accounting"
    },
    {
      title: "Verification, Receipts & Lean 4",
      url: "verification-smt.html",
      summary: "Exact equivalence & inductive proofs, receipts v5, path check/compare/why, Lean 4 kernel & axiom audit, 5-oracle ir-fuzz, replay regression corpus.",
      keywords: "verify check compare why receipts v5 lean lean4 fuzz oracles drat miter inductive houdini decode_unique_choices cranelift"
    },
    {
      title: "sat_solver (Pure-Rust CDCL & SMT)",
      url: "sat-solver.html",
      summary: "Deep dive on sibling sat_solver (pinned 654294b6): Kissat-style CDCL, DRAT proofs, #![forbid(unsafe_code)] sat-smt (QF_AUFBV & QF_FP), Round 6 Z3 benchmarks.",
      keywords: "sat_solver sat-cdcl sat-smt sat-types sat-cli sat-ipasir sat-testkit sat-bench qf_aufbv qf_fp z3 drat kissat cadical ipasir shared borrow symfpu"
    },
    {
      title: "Runtime, Adapters & Trace Audit",
      url: "runtime-adapters.html",
      summary: "IRPB v7 wire protocol, 5-tier EvidenceLevel, ir-runtime EventJournal, Linux ptrace (VerifiedAtStop), reversible mGBA shim, pure-Rust GDB RSP with watchpoints, threads & attestation, trace-audit v2.",
      keywords: "runtime irpb v7 ptrace mgba gdb rsp attestation evidence_level code_generation watchpoints threads trace-audit trace-diff eventjournal checkpoints"
    },
    {
      title: "Formats & Wire Versions",
      url: "formats-versions.html",
      summary: "All 13 versioned formats from versions.toml (Schema V34, QIDX v15, Receipt v5 tags, Trace v2, IRPB v7, Overlay v2, Pseudo JSON v1, PatchSet v1) and cutover policy.",
      keywords: "versions.toml schema v34 qidx v15 receipt v5 trace v2 irpb v7 overlay v2 hypotheses assumptions workspace_build accepted_premises pseudo_json patch_set"
    },
    {
      title: "CLI, MCP Server & Showcase Demos",
      url: "cli-mcp-examples.html",
      summary: "All 28 custom-ir subcommands (incl. patch, search-image), 64 MCP tools with startup capability gates and loopback boundary, and 7 zero-copyright runnable demos in examples/.",
      keywords: "cli custom-ir mcp tools json-rpc loopback examples demos patch patch_create apply_revision search-image literals field-search table-entries overlay search 01_incremental_re 02_mba_verify 03_compositional_receipts 04_live_dynamic_loop 05_gdb_remote_loop 06_mcp_agent_loop"
    },
    {
      title: "Evidence, Benchmarks & Limitations",
      url: "evidence-history.html",
      summary: "Measured Round 62 (V32), Round 63 (V33), Round 64 (V34), Round 65–66 (frozen V34), Round 68 (frozen V34 + PatchSet v1), and Round 69 (frozen formats + live headless matrix) certification tables, sat-smt Z3 comparisons, Lean/fuzz/trace-audit results, and explicit non-claims.",
      keywords: "evidence certification benchmark round 62 round 63 round 64 round 65 round 66 round 68 patch_set profile report limitations non-claims emerald sm64 geometrydash libextensions libcocos2d sqlite3 fmod"
    },
    {
      title: "Public README Blueprint",
      url: "readme-blueprint.html",
      summary: "Proposed outline for a future public README.md: positioning, 30-second pitch, differentiators, verified quickstarts, honest limits, what stays in wiki.",
      keywords: "readme public open source blueprint pitch structure outline documentation"
    }
  ];

  function setupSearch() {
    var input = document.getElementById("wiki-search-input");
    var box = document.getElementById("wiki-search-results");
    if (!input || !box) return;

    function render(query) {
      var q = query.trim().toLowerCase();
      if (!q) {
        box.classList.remove("open");
        box.innerHTML = "";
        return;
      }
      var terms = q.split(/\s+/).filter(Boolean);
      var matches = [];
      for (var i = 0; i < ARTICLES.length; i++) {
        var a = ARTICLES[i];
        var hay = (a.title + " " + a.summary + " " + a.keywords).toLowerCase();
        var score = 0;
        var allHit = true;
        for (var j = 0; j < terms.length; j++) {
          var t = terms[j];
          if (hay.indexOf(t) === -1) {
            allHit = false;
            break;
          }
          if (a.title.toLowerCase().indexOf(t) !== -1) score += 10;
          else if (a.keywords.toLowerCase().indexOf(t) !== -1) score += 4;
          else score += 1;
        }
        if (allHit) matches.push({ article: a, score: score });
      }
      matches.sort(function (x, y) { return y.score - x.score; });

      box.innerHTML = "";
      if (matches.length === 0) {
        var empty = document.createElement("div");
        empty.className = "search-empty";
        empty.textContent = "No articles matching \"" + query.trim() + "\"";
        box.appendChild(empty);
      } else {
        for (var k = 0; k < matches.length; k++) {
          var item = matches[k].article;
          var link = document.createElement("a");
          link.className = "search-result-item";
          link.href = item.url;
          var title = document.createElement("div");
          title.className = "search-result-title";
          title.textContent = item.title;
          var snip = document.createElement("div");
          snip.className = "search-result-snippet";
          snip.textContent = item.summary;
          link.appendChild(title);
          link.appendChild(snip);
          box.appendChild(link);
        }
      }
      box.classList.add("open");
    }

    input.addEventListener("input", function () { render(input.value); });
    input.addEventListener("focus", function () { if (input.value.trim()) render(input.value); });

    document.addEventListener("keydown", function (ev) {
      if (ev.key === "/" && document.activeElement !== input &&
          document.activeElement.tagName !== "INPUT" &&
          document.activeElement.tagName !== "SELECT") {
        ev.preventDefault();
        input.focus();
      } else if (ev.key === "Escape") {
        box.classList.remove("open");
        input.blur();
      }
    });

    document.addEventListener("click", function (ev) {
      if (!box.contains(ev.target) && ev.target !== input) {
        box.classList.remove("open");
      }
    });
  }

  function setupToc() {
    var toggles = document.querySelectorAll(".toc-toggle");
    for (var i = 0; i < toggles.length; i++) {
      (function (btn) {
        btn.addEventListener("click", function () {
          var toc = btn.closest(".toc");
          if (!toc) return;
          var collapsed = toc.classList.toggle("collapsed");
          btn.textContent = collapsed ? "[show]" : "[hide]";
        });
      })(toggles[i]);
    }
  }

  function setupCrateTable() {
    var table = document.getElementById("crate-table");
    if (!table) return;
    var tbody = table.querySelector("tbody");
    var rows = Array.prototype.slice.call(tbody.querySelectorAll("tr"));
    var search = document.getElementById("crate-filter");
    var repoButtons = document.querySelectorAll("[data-repo-filter]");
    var activeRepo = "all";
    var sortState = { col: -1, asc: true };

    function applyFilter() {
      var q = search ? search.value.trim().toLowerCase() : "";
      var visible = 0;
      var srcSum = 0;
      var testSum = 0;
      for (var i = 0; i < rows.length; i++) {
        var r = rows[i];
        var repoOk = activeRepo === "all" || r.getAttribute("data-repo") === activeRepo;
        var textOk = !q || r.textContent.toLowerCase().indexOf(q) !== -1;
        var show = repoOk && textOk;
        r.style.display = show ? "" : "none";
        if (show) {
          visible += 1;
          srcSum += parseInt(r.getAttribute("data-src") || "0", 10);
          testSum += parseInt(r.getAttribute("data-tests") || "0", 10);
        }
      }
      var status = document.getElementById("crate-filter-status");
      if (status) {
        status.textContent = "Showing " + visible + " crates (" +
          srcSum.toLocaleString() + " src LOC, " +
          testSum.toLocaleString() + " tests/ LOC)";
      }
    }

    if (search) search.addEventListener("input", applyFilter);
    for (var b = 0; b < repoButtons.length; b++) {
      (function (btn) {
        btn.addEventListener("click", function () {
          activeRepo = btn.getAttribute("data-repo-filter");
          for (var j = 0; j < repoButtons.length; j++) {
            repoButtons[j].classList.remove("active");
          }
          btn.classList.add("active");
          applyFilter();
        });
      })(repoButtons[b]);
    }

    var headers = table.querySelectorAll("th.sortable");
    for (var h = 0; h < headers.length; h++) {
      (function (th, idx) {
        th.addEventListener("click", function () {
          var numeric = th.getAttribute("data-type") === "num";
          if (sortState.col === idx) sortState.asc = !sortState.asc;
          else { sortState.col = idx; sortState.asc = !numeric; }
          rows.sort(function (a, b) {
            var av = a.children[idx].getAttribute("data-sort") || a.children[idx].textContent.trim();
            var bv = b.children[idx].getAttribute("data-sort") || b.children[idx].textContent.trim();
            var cmp = numeric ? (parseFloat(av) - parseFloat(bv)) : av.localeCompare(bv);
            return sortState.asc ? cmp : -cmp;
          });
          for (var k = 0; k < rows.length; k++) tbody.appendChild(rows[k]);
        });
      })(headers[h], Array.prototype.indexOf.call(thRowChildren(headers[h]), headers[h]));
    }
    applyFilter();
  }

  function thRowChildren(th) {
    return th.parentElement ? th.parentElement.children : [];
  }

  document.addEventListener("DOMContentLoaded", function () {
    setupSearch();
    setupToc();
    setupCrateTable();
  });
})();
