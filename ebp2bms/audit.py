"""Reproduce the sheet checks without using the matrices to construct answers."""

import argparse
import csv
from collections import Counter
from functools import lru_cache
from pathlib import Path
import subprocess

from tools.trio import expand
from tools.ytosk_eval import Ev
from . import SRO, decode, encode, format_matrix, parse_matrix, parse_term

ROOT = Path(__file__).resolve().parents[1]
FULL = ROOT / "tmp/fixed-sheet/to-psi-I.tsv"
PURE = ROOT / "tools/omega_alpha_rows.tsv"

# Local hypotheses for the audit only. Never applied to user input.
REPAIRS = {
    1188: ("psi_w_", "psi_W_"),
    2619: ("w=1", "w+1"),
    2657: ("W_w_2", "W_W_2"),
    3013: (")))*W", "))*W)"),
    3025: ("+si_", "+psi_"),
    3037: ("w2+!", "w2+1"),
}


def labels(path, pure):
    with path.open(encoding="utf-8") as source:
        for row in csv.DictReader(source, delimiter="\t"):
            r = int(row["row"])
            if pure:
                yield r, f'psi(W_({row["alpha"]}))', row["matrix"], "original"
                continue
            if not row["matrix"].startswith("(") and row["matrix"] != "Empty Matrix":
                continue
            s = row["label_norm"]
            kind = "original"
            if r in REPAIRS:
                before, after = REPAIRS[r]
                if before in s:
                    s = s.replace(before, after)
                    kind = "repair"
            if s in ("psi(0)=1", "psi(1)=w"):
                s = s.split("=")[0]
            if s == "psi(W_2+e(W+1))":
                # The right hand side of the equality in label_orig.
                s = "psi(W_2+psi_1(W_2))"
            yield r, s, row["matrix"], kind


def audit(path, pure, bms, output, only_differences):
    @lru_cache(maxsize=None)
    def standard(m):
        if not m:
            return True  # Empty matrix, by definition.
        res = subprocess.run([bms, "-s", format_matrix(m)], check=True,
                             capture_output=True, text=True, timeout=5)
        if res.stdout.strip() not in ("0", "1"):
            raise RuntimeError(res.stdout)
        return res.stdout.strip() == "1"

    counts = Counter()
    pairs = {}
    for r, s, reference, kind in labels(path, pure):
        counts["rows"] += 1
        trace = []
        try:
            m = encode(s, sheet=True, path=trace)
            if not standard(m):
                raise ValueError("bms -s が出力を非標準と判定")
            witness = SRO
            for n, size in trace:
                witness = tuple(expand(witness, n)[:size])
            if witness != m:
                raise ValueError("展開手順が一致しません")
            if m == SRO:
                if s != "psi(I)" or decode(m) != s:
                    raise ValueError("端点が一致しません")
                canonical = "psi(I)"
                counts["endpoint"] += 1
            else:
                term = parse_term(s, sheet=True)
                canonical = decode(m)
                if parse_term(canonical) != term or Ev(m).value() != term:
                    raise ValueError("往復または旧評価器との照合に失敗")
                if term in pairs and pairs[term] != m:
                    raise ValueError("同じ項に別の出力があります")
                pairs[term] = m
                counts["roundtrip_" + kind] += 1
            ref = parse_matrix(reference)
            if ref == m:
                reason = "same"
            elif not standard(ref):
                reason = "nonstandard"
            elif ref > SRO:
                reason = "above SRO"
            elif decode(ref) == canonical:
                raise ValueError("同じ項に異なる標準形行列が対応します")
            else:
                reason = "different value"
            counts[reason] += 1
            if output and (not only_differences or ref != m):
                output.writerow([r, s, kind, reason, reference, format_matrix(m), canonical])
        except Exception as exc:
            raise RuntimeError(f"{r} 行 {s}") from exc
    matrices = [pairs[t] for t in sorted(pairs)]
    if any(x >= y for x, y in zip(matrices, matrices[1:])):
        raise ValueError("異なる項の出力が狭義単調ではありません")
    print(path.name, dict(counts), "distinct_terms", len(pairs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", type=Path, nargs="?", const=FULL, help="全行の TSV")
    parser.add_argument("--bms", type=Path, default=ROOT / "bms")
    report = parser.add_mutually_exclusive_group()
    report.add_argument("--differences", type=Path, help="不一致一覧の出力先（新規 TSV）")
    report.add_argument("--table", type=Path, help="全結果の出力先（新規 TSV）")
    args = parser.parse_args()
    target = args.differences or args.table
    if target:
        with target.open("x", newline="", encoding="utf-8") as out:
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(["row", "label", "kind", "reason", "sheet", "computed", "term"])
            audit(args.full or PURE, not args.full, args.bms.resolve(), writer, bool(args.differences))
    else:
        audit(args.full or PURE, not args.full, args.bms.resolve(), None, False)


if __name__ == "__main__":
    main()
