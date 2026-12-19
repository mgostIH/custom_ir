#!/usr/bin/env python3
"""Summarize open indirect sites across V29 indexes and optional FlowCensus sidecars."""

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True


def query_by_loss(binary: Path, index: Path) -> dict:
    res = subprocess.run(
        [str(binary.resolve()), 'query', str(index), '--open-breakdown', '--by-loss', '--limit', '0', '--format', 'json'],
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(res.stdout)


def summarize_target(binary: Path, name: str, index: Path, census_path: Path | None) -> dict:
    data = query_by_loss(binary, index)
    by_blocker = Counter()
    by_budget = Counter()
    by_shape = Counter()
    by_receiver = Counter()
    by_owner = Counter()
    by_ret_rej = Counter()
    for g in data['groups']:
        c = g['count']
        by_blocker[g.get('blocker') or 'no_diagnostic'] += c
        if g.get('budget'):
            by_budget[g['budget']] += c
        by_shape[g['transfer_shape']] += c
        by_receiver[g['receiver_kind']] += c
        by_owner[g['owner_relation']] += c
        if g.get('return_rejection'):
            by_ret_rej[g['return_rejection']] += c
    entry = {
        'name': name,
        'open_sites': data['open_sites'],
        'by_blocker': dict(by_blocker.most_common()),
        'by_budget': dict(by_budget.most_common()),
        'by_shape': dict(by_shape.most_common()),
        'by_receiver': dict(by_receiver.most_common()),
        'by_owner': dict(by_owner.most_common()),
        'by_return_rejection': dict(by_ret_rej.most_common()),
    }
    if census_path and census_path.is_file():
        entry['flow_census'] = json.loads(census_path.read_text(encoding='utf-8'))
    return entry


def fmt_top(mapping: dict, limit: int = 6) -> str:
    if not mapping:
        return '—'
    items = sorted(mapping.items(), key=lambda kv: (-kv[1], kv[0]))[:limit]
    return ', '.join(f'`{k}`={v}' for k, v in items)


def render_markdown(results: list[dict]) -> str:
    lines = ['# Round 49 Open-Site Causal Census', '']
    lines.extend([
        '## Index-level `--open-breakdown --by-loss`',
        '',
        '| Corpus | Open | Top blockers | Budget caps | Shapes |',
        '| --- | ---: | --- | --- | --- |',
    ])
    for r in results:
        lines.append(
            f"| `{r['name']}` | {r['open_sites']} | {fmt_top(r['by_blocker'])} | "
            f"{fmt_top(r['by_budget'])} | {fmt_top(r['by_shape'])} |"
        )
    if any('flow_census' in r for r in results):
        lines.extend([
            '',
            '## Sidecar `FlowCensus` (query rejections, underlying structural blockers, dropped frontiers)',
            '',
            '| Corpus | Flow open | Corrob | Per-fn cap drops | Query rejections | Budget → structural | Structural blockers | Table/Cap |',
            '| --- | ---: | ---: | ---: | --- | --- | --- | --- |',
        ])
        for r in results:
            fc = r.get('flow_census')
            if not fc:
                continue
            tab_cap = {**fc.get('table_blocked', {}), **fc.get('capacity_limited', {})}
            lines.append(
                f"| `{r['name']}` | {fc['open_sites']} | {fc['flow_corroborated']} | "
                f"{fc['frontiers_dropped_per_fn_cap']} | {fmt_top(fc.get('query_rejected', {}))} | "
                f"{fmt_top(fc.get('budget_with_structural', {}))} | "
                f"{fmt_top(fc.get('structural_blocker', {}))} | {fmt_top(tab_cap)} |"
            )
    return '\n'.join(lines) + '\n'


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', type=Path, required=True)
    parser.add_argument('--target', action='append', required=True,
                        help='name=index_path[:census_json_path]')
    parser.add_argument('--json-out', type=Path)
    parser.add_argument('--md-out', type=Path)
    args = parser.parse_args()

    results = []
    for spec in args.target:
        name, rest = spec.split('=', 1)
        if ':' in rest:
            idx_s, cen_s = rest.split(':', 1)
            census_path = Path(cen_s)
        else:
            idx_s, census_path = rest, None
        results.append(summarize_target(args.binary, name, Path(idx_s), census_path))

    md = render_markdown(results)
    if args.json_out:
        args.json_out.write_text(json.dumps(results, indent=2) + '\n', encoding='utf-8')
    if args.md_out:
        args.md_out.write_text(md, encoding='utf-8')
    print(md)


if __name__ == '__main__':
    main()
