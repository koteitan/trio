"""Text notation and ordinal arithmetic on Ytosk's () / (index, argument, tail)."""

import re

from tools.ytosk_eval import ONE, Z, add, last, omega, sp, split, sub

W = (ONE, Z, Z)
EPSILON = (Z, W, Z)
SMALL_W = omega(ONE)


def _components(level, term):
    while term:
        index, arg, term = term
        if index >= level:
            yield arg
            yield from _components(level, index)
            yield from _components(level, arg)


def _well_formed(term):
    while term != Z:
        if not isinstance(term, tuple) or len(term) != 3:
            return False
        a, b, term = term
        if not _well_formed(a) or not _well_formed(b):
            return False
    return True


def _standard(term):
    while term:
        index, arg, tail = term
        if not _standard(index) or not _standard(arg):
            return False
        if tail and tail[:2] > term[:2]:
            return False
        if any(g >= arg for g in _components(index, arg)):
            return False
        term = tail
    return True


def is_ot(term):
    """Ytosk/lean/Ytosk/OT.lean, including components in subscripts."""
    return _well_formed(term) and _standard(term)


def _degree(term):
    """Exponent of the leading omega power. Inverse of Term.omega on principals."""
    if term < EPSILON:
        return term[1]
    s, b, _ = term
    high, low = split(b, (add(s, ONE), Z, Z))
    return add((s, high, Z), low)


def _mul(x, y):
    if not x:
        return Z
    result = Z
    degree = _degree(x)
    while y:
        e = _degree(y)
        result = add(result, omega(add(degree, e)) if e else x)
        y = y[2]
    return result


def _pred(x):
    if not x:
        raise ValueError("0 は後続順序数ではありません")
    a, b, c = x
    if c:
        return (a, b, _pred(c))
    if x != ONE:
        raise ValueError("後続順序数の添字が必要です")
    return Z


def _power(x, y):
    if not y or x == ONE:
        return ONE
    if not x:
        return Z
    if x == SMALL_W:
        return omega(y)
    limit, finite = split(y, SMALL_W)
    if x >= SMALL_W:
        result = omega(_mul(_degree(x), limit))
    else:
        # For 1 < n < omega, n^(omega*q) = omega^q.
        quotient = Z
        while limit:
            e = _degree(limit)
            quotient = add(quotient, omega(_pred(e) if e < SMALL_W else e))
            limit = limit[2]
        result = omega(quotient)
    while finite:
        result = _mul(result, x)
        finite = finite[2]
    return result


_TOKEN = re.compile(r"psi|phi|Omega|[pwWez]|G0|[0-9]+|[+*^_(),{}]")


class _Parser:
    def __init__(self, text, sheet):
        text = "".join(text.split())
        tokens = _TOKEN.findall(text)
        if not text or "".join(tokens) != text:
            raise ValueError(f"式を読めません {text!r}")
        self.tokens = iter(tokens)
        self.token = next(self.tokens)
        self.sheet = sheet

    def take(self, expected=None):
        t = self.token
        if t is None or (expected is not None and t != expected):
            raise ValueError(f"{expected or '項'} が必要です。入力は {t!r} です")
        self.token = next(self.tokens, None)
        return t

    def atom(self):
        t = self.take()
        if t.isdigit():
            n = Z
            for _ in range(int(t)):
                n = (Z, Z, n)
            return n
        if t in ("(", "{"):
            value = self.expr()
            self.take(")" if t == "(" else "}")
            return value
        if t == "w":
            return SMALL_W
        if t in ("W", "Omega", "psi", "p"):
            indexed = self.token == "_"
            if indexed:
                self.take("_")
                index = self.atom()
            if t in ("W", "Omega"):
                return (index if indexed else ONE, Z, Z)
            self.take("(")
            arg = self.expr()
            if not indexed and self.token == ",":
                self.take(",")
                index, arg = arg, self.expr()
            elif not indexed:
                index = Z
            elif self.sheet and index and not index[1] and not index[2] and index[0]:
                # The sheet uses psi_{Omega_(u+1)} for the collapse at level u.
                level = index[0]
                index = _pred(level) if last(level) == ONE else level
            self.take(")")
            return sp(index, Z, arg)
        if t == "G0":
            return sp(Z, Z, _power(W, W))
        if t == "phi":
            self.take("(")
            index = self.expr()
            self.take(",")
            self.take("0")
            self.take(")")
            if not index or index >= W:
                raise ValueError("phi(a,0) は 0 < a < W の範囲です")
            return sp(Z, Z, _power(W, index))
        if t in ("e", "z"):
            index = self.atom()
            if index >= W:
                raise ValueError("e と z の添字は W 未満です")
            base = W if t == "e" else _mul(W, W)
            # Above the first fixed point of this Veblen function, keep
            # the high part of the argument and count from that fixed point.
            if index:
                high, _ = split(index[1], _mul(base, W))
                if high:
                    rest = sub(index, (Z, high, Z))
                    return sp(Z, Z, add(high, _mul(base, rest)))
            return sp(Z, Z, _mul(base, add(ONE, index)))
        raise ValueError(f"項が必要です。入力は {t!r} です")

    def power(self):
        x = self.atom()
        if self.token == "^":
            self.take("^")
            x = _power(x, self.power())
        return x

    def product(self):
        x = self.power()
        while self.token == "*" or (self.token and self.token.isdigit()):
            if self.token == "*":
                self.take("*")
            x = _mul(x, self.power())
        return x

    def expr(self):
        x = self.product()
        while self.token == "+":
            self.take("+")
            x = add(x, self.product())
        return x


def parse_term(text, *, sheet=False):
    parser = _Parser(text, sheet)
    term = parser.expr()
    if parser.token is not None:
        raise ValueError(f"余分な入力です {parser.token!r}")
    if not is_ot(term):
        raise ValueError("正規化後の項が拡張 Buchholz の標準形ではありません")
    return term


_COLUMN = re.compile(r"\(([0-9]+(?:,[0-9]+){0,2})\)")


def parse_matrix(text):
    text = "".join(text.split())
    if text in ("[]", "EmptyMatrix"):
        return ()
    if not text or _COLUMN.sub("", text):
        raise ValueError("行列は (0,0,0)(1,1,1) の形式で指定してください")
    result = []
    for group in _COLUMN.findall(text):
        col = tuple(map(int, group.split(",")))
        result.append(col + (0,) * (3 - len(col)))
    return tuple(result)


def format_matrix(matrix):
    return "".join("(%d,%d,%d)" % tuple(c) for c in matrix) or "[]"
