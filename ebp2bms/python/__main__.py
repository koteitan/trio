"""Command line for python3 -m ebp2bms."""

import argparse
import sys

from . import decode, encode, format_matrix, parse_matrix


def main():
    parser = argparse.ArgumentParser(description="拡張 Buchholz の項とトリオ数列を相互変換します")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--alpha", action="store_true", help="入力 a に対し psi(W_a) を変換")
    mode.add_argument("--reverse", "-r", action="store_true", help="標準形行列から項へ変換")
    parser.add_argument("--sheet", action="store_true", help="表の psi_W_(u+1) を psi_u と読む")
    parser.add_argument("--max-columns", type=int, help="出力の列数の上限")
    parser.add_argument("--trace", action="store_true", help="SRO からの展開手順を標準エラーに出力")
    parser.add_argument("expression", help="式または行列")
    args = parser.parse_args()
    if args.reverse and (args.sheet or args.trace or args.max_columns is not None):
        parser.error("--sheet, --trace, --max-columns は式からの変換専用です")
    if args.max_columns is not None and args.max_columns < 0:
        parser.error("列数は 0 以上です")
    try:
        if args.reverse:
            print(decode(parse_matrix(args.expression)))
        else:
            path = [] if args.trace else None
            matrix = encode(args.expression, alpha=args.alpha, sheet=args.sheet,
                            max_columns=args.max_columns, path=path)
            if args.trace:
                for n, size in path:
                    print(f"expand({n}).take({size})", file=sys.stderr)
            print(format_matrix(matrix))
    except (ValueError, ArithmeticError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
