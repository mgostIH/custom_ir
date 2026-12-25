/* Client-side search index, TOC toggles, and sortable/filterable crate table.
 * Pure vanilla JS, zero network access. Works directly over file://.
 */
(function () {
  "use strict";

  var ARTICLES = [
    {
      title: "Working with custom_ir",
      url: "index.html",
      summary: "Build the CLI, inspect a built-in Thumb function and choose a workflow.",
      keywords: "main page start overview custom_ir README alpha"
    },
    {
      title: "Architecture and safety boundaries",
      url: "architecture.html",
      summary: "Why querying an index needs no solver, where unsafe Rust is allowed and how the JIT handles wide values and memory.",
      keywords: "architecture safety check_workspace_policy ir-cranelift JIT SIMD multi-limb FastMemory FastRegion run_fast SSA limbs FP lowering softfloat callbacks LaneMap ByteSelect"
    },
    {
      title: "From machine code to a checked claim",
      url: "levels.html",
      summary: "How an instruction window becomes SSA and how analysis facts differ from a checked summary.",
      keywords: "L0 L1 L2 L3 IR provenance ir-core ir-eval ir-passes register promotion SSA egglog observation contract verified"
    },
    {
      title: "Crate catalog",
      url: "crates.html",
      summary: "Find a crate by name or role. Sort 25 custom_ir and seven sat_solver crates by source and test counts.",
      keywords: "loc lines inventory catalog ir-core ir-eval ir-passes ir-analysis ir-index ir-report ir-image ir-workbench ir-protocol ir-runtime ir-linux-adapter ir-mgba-adapter ir-gdb-adapter ir-sat ir-cranelift ir-lean ir-fuzz ir-cli gba-image gba-replay emerald-save arch-common arch-gba arch-mips arch-x86 sat-types sat-cdcl sat-smt sat-cli sat-ipasir sat-testkit sat-bench"
    },
    {
      title: "Image loaders and instruction support",
      url: "lifters.html",
      summary: "Choose a loader and entry. Read the rules for SSE, AVX, AVX2, FMA3, split YMM registers and MXCSR.",
      keywords: "elf64 pe32+ arm thumb mips o32 n64 gba vr4300 arch-x86 x86-64 VEX legacy ymm0h ymm15h xmm0 xmm15 FP NaN DAZ FTZ"
    },
    {
      title: "What an index can tell you",
      url: "analysis-index.html",
      summary: "Build and reuse V34 indexes, query a QIDX v15 cache and interpret indirect call evidence.",
      keywords: "ir-index ir-analysis retypd SCC --index-all --index-reusable --reuse-index --unmodeled --link --cache CapturedTarget LinkedImport LiveEpoch RTTI"
    },
    {
      title: "Pseudocode, slices and annotations",
      url: "pseudo.html",
      summary: "Read pseudo-json v1, accounting results, strict views, slices and display-only overlays.",
      keywords: "pseudo pseudoplan decompile ir-report overlay dossier op_detail receipt annotations accounting_verified --mem2reg --around-pc --slice-to --slice-from"
    },
    {
      title: "Checks, comparisons and Lean 4",
      url: "verification-smt.html",
      summary: "Compare final RAM, distinguish a replayed difference from a model and export a function to Lean 4.",
      keywords: "verify proof check compare challenge conditional equivalent --ram --init-reg --observe --axioms --assume-default-mxcsr export-lean export_lean --with-semantics with_semantics kernel decide lean4 receipts v5 ir-fuzz inductive replay"
    },
    {
      title: "How custom_ir uses sat_solver",
      url: "sat-solver.html",
      summary: "Check the solver pin and follow an in-process SAT or SMT query. Includes historical Round 6 timings.",
      keywords: "sat_solver sat_solver.rev sat-cdcl sat-smt sat-types sat-cli sat-ipasir sat-testkit sat-bench QF_AUFBV QF_FP z3 drat proof model 654294b6"
    },
    {
      title: "Runtime adapters and trace evidence",
      url: "runtime-adapters.html",
      summary: "Check IRPB v8 compatibility, executable-byte coverage and the limits of trace-audit v2.",
      keywords: "runtime ptrace mgba gdb rsp evidence_level code_generation mutation attestation trace-diff trace import diff-exec EventJournal checkpoints sessions verified_at_stop"
    },
    {
      title: "File formats and wire versions",
      url: "formats-versions.html",
      summary: "Match wire versions and distinguish a JSON patch set from an overlay or live code generation.",
      keywords: "versions.toml V34 qidx v15 receipt v5 trace v2 irpb v8 overlay v2 hypotheses assumptions workspace_build accepted_premises pseudo_json patch_set format_version revision_id"
    },
    {
      title: "Commands, MCP tools and nine demos",
      url: "cli-mcp-examples.html",
      summary: "Choose a command or MCP tool, start a JSON-RPC session and run all nine examples.",
      keywords: "custom-ir mcp stdio tools/list --allow-live-runtime permissions --writable-overlay patches demos inspect elf pe n64 read-bytes disasm search-image query diff scorecard audit why eval opt check compare verify proof challenge learn export-lean overlay patch workspace mcp runtime trace trace-audit trace-diff compare_functions proof_lemma proof_propose proof_compare export_lean index_stats trace_audit trace_diff audit find_symbols query_function query_index query_field_deps query_field_accesses query_layout query_touches open_breakdown index_scorecard query_call_sites read_image_bytes disasm_around_pc search_image eval_function eval_snapshot eval_call_sites decompile_pseudo export_ir slice_function specialize_function opt_ir eval_ir scaffold_machine learn_machine challenge_observation explain_why check_reach check_bounds check_assert check_depends_on check_sink annotate_symbol define_struct add_site_note overlay_apply_batch workspace_status workspace_undo workspace_reload workspace_refresh workspace_premise_accept workspace_premise_revoke assumption_add assumption_list runtime_plan_probes runtime_probe runtime_diff_exec runtime_diverge runtime_session_start runtime_session_inspect runtime_session_control runtime_session_close runtime_session_extract_observations patch_create patch_apply_inline patch_load patch_export patch_list patch_inspect patch_drop 01_incremental_re 02_mba_verify 03_compositional_receipts 04_live_dynamic_loop 05_gdb_remote_loop 06_mcp_agent_loop 07_patch_revision_loop 08_simd_equivalence 09_lean_export"
    },
    {
      title: "Certification results and limits",
      url: "evidence-history.html",
      summary: "Read R75–77 parity, trace and release results alongside older certification records.",
      keywords: "evidence benchmarks cert_round.py historical round 62 63 64 65 66 68 69 75 76 77 limitations emerald parity sha256"
    },
    {
      title: "Build and test a Linux alpha release",
      url: "readme-blueprint.html",
      summary: "Build and smoke-test the Linux x86-64 alpha archive, check provenance and protect cached baselines.",
      keywords: "prerequisites installation ci rustup build release_package.py release_smoke.py package smoke --baseline-cache manifest sha256sums mGBA QEMU Lean --lean-bin"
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
        status.textContent = "Showing " + visible + (visible === 1 ? " crate (" : " crates (") +
          srcSum.toLocaleString() + " source lines, " +
          testSum.toLocaleString() + " test lines)";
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
