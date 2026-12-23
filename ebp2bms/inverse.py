"""Invert the Ytosk valuation by reading prefixes of BM4 expansions."""

from functools import lru_cache
from pathlib import Path
import sys

from tools import trio

# ytosk_eval2 imports ytosk_eval by filename.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
try:
    from ytosk_eval import tstr
    from ytosk_eval2 import Ev2
finally:
    sys.path.pop(0)

from .notation import is_ot, parse_term

SRO = ((0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (2, 0, 0))


def _value(matrix):
    value = Ev2(matrix).value()
    if value is None:
        raise ArithmeticError("SRO 未満の標準形で評価が循環しました")
    return value


_cached_value = lru_cache(maxsize=16384)(_value)


def _evaluate(matrix):
    # Share small prefixes across a batch without retaining large matrices.
    return _cached_value(matrix) if len(matrix) <= 64 else _value(matrix)


def _locate(target, key, max_columns, path):
    """Search by term order, or by matrix order for the standard-form test.

    'upper' is the last rejected prefix. All extensions still under
    consideration are bounded by the increasing chain upper[n]. Read that
    chain lazily. Rejecting another column replaces the entire upper bound.
    """
    if not target:
        if path is not None:
            path.append((1, 0))
        return ()
    upper = SRO
    copies = 1
    stream = tuple(trio.expand(upper, copies))
    size = 0
    while True:
        if max_columns is not None and size >= max_columns:
            raise OverflowError(f"行列が指定の {max_columns} 列を超えます")
        if size == len(stream):
            copies *= 2
            stream = tuple(trio.expand(upper, copies))
        candidate = stream[:size + 1]
        value = key(candidate)
        if value < target:
            size += 1
            continue
        if path is not None:
            path.append((copies, len(candidate)))
        if value == target:
            return candidate
        # A final zero is a successor. There is no term between P and P+1.
        if candidate[-1] == (0, 0, 0):
            raise ValueError("標準形の間に入る入力です")
        upper = candidate
        copies = 2
        stream = tuple(trio.expand(upper, copies))
        if len(stream) <= size or stream[size] >= candidate[-1]:
            raise ArithmeticError("BM4 の展開で候補列が減少しません")


def from_term(term, *, max_columns=None, path=None):
    """Map a countable isOT tuple to a matrix. Optionally record (n, take) steps."""
    if not is_ot(term):
        raise ValueError("拡張 Buchholz の標準形ではありません")
    if term and term[0]:
        raise ValueError("非可算の項です。外側の psi または --alpha を確認してください")
    return _locate(term, _evaluate, max_columns, path)


def to_term(matrix):
    """Reject nonstandard inputs before reading their valuation."""
    m = tuple(tuple(c) for c in matrix)
    if any(len(c) != 3 or any(type(x) is not int or x < 0 for x in c) for c in m):
        raise ValueError("列には 3 個の自然数が必要です")
    if m >= SRO:
        raise ValueError("項として評価できる範囲は psi(I) 未満です")
    try:
        _locate(m, lambda p: p, len(m), None)
    except (OverflowError, ValueError) as exc:
        raise ValueError("BM4 の標準形ではありません") from exc
    term = _evaluate(m)
    if not is_ot(term):
        raise ArithmeticError("評価結果が拡張 Buchholz の標準形ではありません")
    return term


def encode(expression, *, alpha=False, sheet=False, max_columns=None, path=None):
    """Convert an expression, or the subscript of psi(W_alpha) with alpha=True."""
    compact = "".join(expression.split())
    if (alpha and compact in ("I", "Lambda")) or (
            not alpha and compact in ("psi(I)", "psi_0(I)", "p(I)", "SRO",
                                      "psi(W_Lambda)", "psi_0(W_Lambda)")):
        if max_columns is not None and max_columns < len(SRO):
            raise OverflowError(f"行列が指定の {max_columns} 列を超えます")
        return SRO
    term = parse_term(expression, sheet=sheet)
    if alpha:
        term = ((), (term, (), ()), ())
    return from_term(term, max_columns=max_columns, path=path)


def decode(matrix):
    """Print a re-readable term. psi(I) is an explicit boundary symbol."""
    m = tuple(tuple(c) for c in matrix)
    return "psi(I)" if m == SRO else tstr(to_term(m))
