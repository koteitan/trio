"""Emit a standalone Lean proof of a concrete Ytosk.Val correspondence."""

import argparse

from .inverse import from_term
from .notation import parse_term


def _lean_term(term):
    if not term:
        return ".nil"
    return "(.cons " + " ".join(map(_lean_term, term)) + ")"


def proof(expression, *, max_columns=None):
    """Emit only term constructors and natural numbers from the parsed input."""
    term = parse_term(expression)
    path = []
    matrix = from_term(term, path=path, max_columns=max_columns)
    return f"""import Inverse

open Ytosk.Inverse Googology.Notation.ExBuchholz.Term

def inputTerm : exbOT.State :=
  ⟨{_lean_term(term)}, by decide +kernel, by decide +kernel⟩

theorem conversion : Represents inputTerm {list(matrix)} :=
  certified {path} (by decide +kernel)

#print axioms conversion
"""


def main():
    parser = argparse.ArgumentParser(description="変換結果を検査する Lean の証明を出力します")
    parser.add_argument("expression", help="SRO 未満の可算標準項")
    parser.add_argument("--max-columns", type=int, help="出力行列の列数の上限")
    args = parser.parse_args()
    try:
        print(proof(args.expression, max_columns=args.max_columns), end="")
    except (ArithmeticError, ValueError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
