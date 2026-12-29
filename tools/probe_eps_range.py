# -*- coding: utf-8 -*-
"""Construct M(alpha) for psi_0(Omega_alpha) directly from CNF units.

Omega_v and the high part of psi_v(X) are fixed points of x -> w^x.
Each summand gives one additive unit. Each summand of its exponent
after removing the initial 1 gives a digit and an embedded argument.

When a leaf requests an index, use the nearest smaller row-1 address.
Write the remaining summands as markers and replay the intervening
columns under a fresh anchor when continuation would change the leaf.
This uses only local indices from the forward evaluator. Prefix-search
inversion is reserved for the regression tests in test_probe_eps_range.

Agreement on finite test sets is not a proof of this direct construction.
The CLI mirrors build_omega_alpha.py:

  python3 probe_eps_range.py 'psi_0(W)^psi_0(W)'  print psi_0(W_alpha)
  python3 probe_eps_range.py 'W_2+W*w' 2          also print the expansion
  python3 probe_eps_range.py                      validation mode

Validation has three independent parts: agreement with the sheet, the sheet's row order
(the builder's own ordinal comparison has to increase along it), and yaBMS's standard-form
check on every matrix written.
"""
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trio import expand, is_ancestor
import ytosk_eval as terms
from ytosk_eval2 import Ev2

class Unsupported(Exception):
    """A shape the builder does not write yet (an infinite Omega subscript in a place where
    the surrounding chain does not already spell it out)."""

# ---- Ord = tuple((exp, coeff), ...) in decreasing order; exp is an Ord or an atom ----
ZERO = ()

def is_atom(x):
    return bool(x) and isinstance(x[0], str)

def nat(n):
    return ((ZERO, n),) if n else ZERO

ONE = nat(1)
def Om(v): return ('W', v)                     # Omega_v
def Psi(v, X): return ('psi', v, X)            # psi_v(X)

OM_EXP = Om(ONE)
OM = ((OM_EXP, 1),)                            # Omega_1
E_EXP = Psi(ZERO, OM)
E = ((E_EXP, 1),)                              # eps_0 = psi_0(Omega_1)

def ato(x):
    """The Ord an exponent denotes. w^atom = atom, so an atom is its own w-power."""
    return ((x, 1),) if is_atom(x) else x

def is_card_psi(a):
    """psi written with a cardinal index, psi_{Omega_u}(X). The sheet puts such a collapse
    just BELOW Omega_u, where an ordinal index (psi_u) puts it just above."""
    v = a[1]
    return (a[0] == 'psi' and len(v) == 1 and v[0][1] == 1
            and is_atom(v[0][0]) and v[0][0][0] == 'W')

def cmp_atom(a, b):
    la, lb = lvl(a) or ZERO, lvl(b) or ZERO     # the level each atom sits at
    c = cmp_ord(la, lb)
    if c: return c                              # a different level decides on its own
    ka = -1 if a[0] == 'psi' and is_card_psi(a) else (0 if a[0] == 'W' else 1)
    kb = -1 if b[0] == 'psi' and is_card_psi(b) else (0 if b[0] == 'W' else 1)
    if ka != kb: return -1 if ka < kb else 1     # below Omega_u < Omega_u < above it
    if a[0] == 'W': return 0
    return cmp_ord(a[2], b[2])

def cmp_exp(a, b):
    if is_atom(a) and is_atom(b): return cmp_atom(a, b)
    return cmp_ord(ato(a), ato(b))

def cmp_ord(a, b):
    for (ea, ca), (eb, cb) in zip(a, b):
        c = cmp_exp(ea, eb)
        if c: return c
        if ca != cb: return -1 if ca < cb else 1
    return (len(a) > len(b)) - (len(a) < len(b))

def add(a, b):
    if not b: return a
    lead = b[0][0]
    keep = [t for t in a if cmp_exp(t[0], lead) > 0]
    same = [t for t in a if cmp_exp(t[0], lead) == 0]
    if same:
        return tuple(keep) + ((lead, same[0][1] + b[0][1]),) + b[1:]
    return tuple(keep) + b

def wpow(x):
    return ((_exponent(x), 1),)

def _exponent(x):
    """Store a fixed point as an atom, also after absorption in a product."""
    if len(x) == 1 and x[0][1] == 1 and is_atom(x[0][0]):
        return x[0][0]
    return x

def mul(a, b):
    if not a or not b: return ZERO
    e1 = a[0][0]
    out = ZERO
    for e, c in b:
        if e == ZERO:
            out = add(out, ((e1, a[0][1] * c),) + a[1:])
        else:
            out = add(out, ((add_exp(e1, e), c),))
    return out

def add_exp(x, y):
    return _exponent(add(ato(x), ato(y)))

def power(a, b):
    if b == ZERO: return ONE
    if a == ZERO: return ZERO
    if a == ONE: return ONE
    if b == ONE: return a
    # Separate the finite tail before taking the limit power. For a
    # finite base n > 1, n^(omega*q) = omega^q.
    k = b[-1][1] if b[-1][0] == ZERO else 0
    limit = b[:-1] if k else b
    if a[0][0] == ZERO:
        q = tuple((pred_beta(ato(e)) if fin(ato(e)) is not None else e, c)
                  for e, c in limit)
        return ((q, a[0][1] ** k),)
    result = wpow(mul(ato(a[0][0]), limit))
    for _ in range(k):
        result = mul(result, a)
    return result

def _cnf_psi(index, arg):
    """Only the high part of a collapse is a fixed point of omega-power."""
    v = _true_level(Psi(index, arg)) or ZERO
    i = 0
    while i < len(arg):
        level = _true_level(arg[i][0])
        if not level or cmp_ord(level, v) <= 0:
            break
        i += 1
    high, low = arg[:i], arg[i:]
    if high:
        # Keep the input index, including the sheet's cardinal convention.
        base = ato(Psi(index, high))
    else:
        base = ato(Om(v)) if v else ZERO
    return wpow(add(base, low))

# ---- Parser: w, digits, W[_sub], psi[_sub]( ), + * ^ ( ) ----
TOK = re.compile(r'psi|w|W|\d+|[+*^()_]')

def canon(t):
    """Rewrite the input sugar into the canonical psi form: p( / p_ -> psi( / psi_ ."""
    return re.sub(r'(?<![A-Za-z])p(?=[_(])', 'psi', t)

def parse(s):
    s = canon(s.replace(' ', ''))
    toks = TOK.findall(s)
    if ''.join(toks) != s: return None
    pos = 0
    def peek(): return toks[pos] if pos < len(toks) else None
    def eat():
        nonlocal pos; t = toks[pos]; pos += 1; return t
    def sub():
        """A subscript binds tight: W_w*2 is (Omega_w)*2, W_W_w is Omega_{Omega_w}."""
        assert eat() == '_'
        return atom()
    def atom():
        t = eat()
        if t == '(':
            e = expr(); assert eat() == ')'; return e
        if t == 'w': return wpow(ONE)
        if t == 'W':
            v = sub() if peek() == '_' else ONE
            return ato(Om(v)) if v else ONE  # Omega_0 = psi_0(0)
        if t == 'psi':
            v = sub() if peek() == '_' else ZERO
            assert eat() == '('
            x = expr(); assert eat() == ')'
            return _cnf_psi(v, x)
        return nat(int(t))
    def pw():
        b = atom()
        if peek() == '^': eat(); return power(b, pw())
        return b
    def term():
        f = pw()
        while peek() == '*' or (peek() and re.fullmatch(r'\d+', peek())):
            if peek() == '*': eat()
            f = mul(f, pw())
        return f
    def expr():
        e = term()
        while peek() == '+':
            eat(); e = add(e, term())
        return e
    try:
        e = expr()
        return e if pos == len(toks) else None
    except Exception:
        return None

# ---- The builder ----
def units(a):
    return [e for e, c in a for _ in range(c)]

def pred_beta(beta):
    """The beta' with 1 + beta' = beta."""
    if beta == ZERO: return ZERO
    if beta[0][0] == ZERO:
        k = beta[0][1]
        return nat(k - 1)
    return beta

def lvl(x):
    """The Omega level of x as an Ord (Omega_v <= x < Omega_{v+1}), None when x is
    countable. The leading exponent decides it, since a CNF is decreasing."""
    if is_atom(x):
        if x[0] == 'W': return x[1]
        v = x[1]                                   # psi_v(X) sits in [Omega_v, Omega_{v+1})
        if v == ZERO: return None
        if len(v) == 1 and v[0][1] == 1 and is_atom(v[0][0]) and v[0][0][0] == 'W':
            return v[0][0][1]                      # psi_{Omega_u} names the cardinal, so u
        return v
    if x == ZERO: return None
    return lvl(x[0][0])

def fin(v):
    """v as a natural number, or None when it is infinite."""
    if v == ZERO: return 0
    return v[0][1] if len(v) == 1 and v[0][0] == ZERO else None

def lead_atom(d):
    """The atom at the head of d: follow the leading exponent down to an atom (None if 0)."""
    while d and not is_atom(d):
        d = d[0][0]
    return d or None

def lsub(a, b):
    """-w^a + b, the c with w^a + c = b (b >= w^a)."""
    c = cmp_exp(b[0][0], a)
    if c > 0: return b
    assert c == 0
    return (((b[0][0], b[0][1] - 1),) if b[0][1] > 1 else ()) + b[1:]

def strip(delta):
    """The ordinal the children of delta's column spell out: the argument of the collapse
    the column stands for, in the normal form the sheet writes.

    The column already names delta's head atom a (followed down the leading exponents), so
    the children carry what is left:
      a = psi_v(X) -> X + (-a + delta)   (the uncollapse: X takes the place of the collapse;
                      psi_v(X)*c + rest gives X + psi_v(X)*(c-1) + rest, and a head buried in
                      an exponent, as in psi_1(W_2)^w, gives W_2 + psi_1(W_2)^w)
      a = Omega_v  -> -a + delta          (the level is cancelled)
      no atom      -> delta itself        (delta is below eps_0)
    """
    d = ato(delta)
    if d == ZERO: return ZERO
    a = lead_atom(d)
    if a is not None and a[0] == 'psi': return add(a[2], lsub(a, d))
    if a is not None and a[0] == 'W': return lsub(a, d)
    return d

def lower(x):
    """The normal-form argument of each collapse, lowered to the term the matrix writes.

    In the argument X of psi_v, the leading part H of summands above level v+1 is the
    uncollapsed argument of a following psi_{v+1}(H). Its summands at an infinite level stay
    (their column is a z1 marker, not a level-(v+1) column); if a finite level is left, the
    matrix writes the column psi_{v+1}(H) for it:
      psi_0(W_2 + psi_1(W_2)*w) is D_0 D_1(D_2 0 + 1),
      psi_0(W_w*2 + W_2) writes W_w*2 + psi_1(W_w*2 + W_2).
    The storey (rule 6 inside a collapse argument): once the columns of H write a leaf
    Omega_{v+1} under a limit marker (W_w*W is (1,1,1)(2,1,0)), anything above level v+1
    written after it would read that leaf as the marker's level (W_w*W + W_w as
    (1,1,1)(2,1,0)(1,1,1) is psi_0(W_w^2)). So H is cut after that leaf, H = B + ..., and
    the matrix writes B + psi_{v+1}(H) (see _storey_base):
      psi_0(W_w*W + W_w) writes W_w*W + psi_1(W_w*W + W_w),
      psi_0(W_w*W_3) writes W_w*W + psi_1(W_w*W_2 + psi_2(W_w*W_3)).
    """
    return tuple((_lower_exp(e), c) for e, c in x)

def _lower_exp(e, storey=True):
    if not is_atom(e): return lower(e)
    if e[0] == 'W': return ('W', lower(e[1]))
    # A finite sheet subscript Omega_(v+1) names exactly psi_v.
    # Lower both forms on the same finite ladder.
    index = _pred_level(lvl(e)) if is_card_psi(e) and fin(lvl(e)) else e[1]
    v = lower(index); X = lower(e[2]); v1 = add(v, ONE)
    i = 0
    while i < len(X):
        l = lvl(ato(X[i][0]))
        if l is None or cmp_ord(l, v1) <= 0: break
        i += 1
    H, R = X[:i], X[i:]
    j = 0                                   # H = (infinite levels) + (finite levels)
    while j < len(H) and fin(lvl(ato(H[j][0]))) is None: j += 1
    Bp = _storey_base(H, v1) if storey else None
    B, p = Bp if Bp else (None, None)
    if B is not None and cmp_ord(H, B) > 0:
        # the first summand ends in the leaf Omega_{v+1} (W_w*W = w^(W_w + W)); anything
        # above level v+1 after it would read that leaf as the level of W_w (the upgrade,
        # W_w*W + W_w would be psi_0(W_w^2)), so the rest goes under psi_{v+1}
        # the next storey up repeats this at level v+2 (W_w*W_3 -> W_w*W + psi_1(W_w*W_2 +
        # psi_2(W_w*W_3))); it stops since p is at a finite level
        X = add(B, add(ato(_lower_exp(('psi', v1, H))), R))
    elif j < len(H):                        # a finite level is left to lower
        X = add(H[:j], add(ato(_lower_exp(('psi', v1, H))), R))
    a = ('psi', v, X)
    vt = _pred_level(lvl(a)) if is_card_psi(a) else v   # the level the collapse stands at
    X = _lower_succ(X, add(vt, ONE))
    if storey:
        X = _limit_storey(X, vt)
        X = _suffix_storey(X, vt)
    return ('psi', v, X)

def _suffix_storey(X, vt):
    """The storey at the level t whose marker pair ends a spelling: M(W_(w^2)) =
    ...(3,1,0)(1,1,1)(2,1,1) ends in M(w^2)'s pair, so a summand above level w^2 after
    W_(W_(w^2)) would carry on from it. X = X[:k+1] + psi_W_(t+1)(H) + R, H the summands
    above level t: W_(W_(w^2)) + W_W writes W_(W_(w^2)) + psi_W_(w^2+1)(W_(W_(w^2)) + W_W)."""
    for k, (g, _) in enumerate(X):
        if not is_atom(g) or g[0] != 'W' or fin(g[1]) is not None: continue
        sub = g[1]                               # W_(W_b): t = b; otherwise the level
        if len(sub) == 1 and sub[0][1] == 1 and is_atom(sub[0][0]) and sub[0][0][0] == 'W':
            t = sub[0][0][1]
        else:
            t = lvl(ato(sub)) if sub else None
        if t is None: continue
        mt = M(t)
        if len(mt) < 3 or mt[-1][2] != 1 or mt[-2][2] != 1 or mt[-1][1] != mt[-2][1]:
            continue                             # (M(t) ends in a marker pair)
        mg = M(g[1])
        if [tuple(c) for c in mg[-(len(mt) - 1):]] != [tuple(c) for c in mt[1:]]:
            continue
        if vt is not None and cmp_ord(add(vt, ONE), t) > 0: continue
        i = k + 1
        while i < len(X):
            L = _true_level(X[i][0])
            if L is None or cmp_ord(L, t) <= 0: break
            i += 1
        if i == k + 1: return X
        H, R = X[:i], X[i:]
        P = ('psi', ato(Om(add(t, ONE))), H)
        return add(X[:k + 1], add(ato(_lower_exp(P, False)), R))
    return X

def _limit_storey(X, vt):
    """The storey at the limit level w: a summand w^(a*c + p) whose level a is spelt with
    its children hanging at depth 1 (W_(w^2) = (1,1,1)(2,1,1)) and p >= W_w writes the leaf
    of W_w there, level with the marker. What follows above level w would read it as the
    marker's level, so X = B + psi_W_(w+1)(H) + R with B cut at W_w, H the summands above
    level w: W_(w^2)*W_w + W_(w^2) writes W_(w^2)*W_w + psi_W_(w+1)(W_(w^2)*W_w + W_(w^2))."""
    w = ((ONE, 1),)                             # the ordinal w
    if cmp_ord(add(vt or ZERO, ONE), w) > 0: return X    # only below level w
    Ww = Om(w)
    i = 0
    while i < len(X):
        L = _true_level(X[i][0])
        if L is None or cmp_ord(L, w) <= 0: break
        i += 1
    H, R = X[:i], X[i:]
    for k, (g, _) in enumerate(H):
        if is_atom(g): continue
        t = _cut_w(ato(g))
        if t is None: continue
        B = H[:k] + ((t, 1),)
        if cmp_ord(H, B) > 0:
            P = ('psi', ato(Om(add(w, ONE))), H)
            return add(B, add(ato(_lower_exp(P, False)), R))
        return X
    return X

def _true_level(t):
    """The level an exponent's column stands at: psi_{Omega_{u+1}}(X) is at level u."""
    a = lead_atom(ato(t))
    l = lvl(ato(t))
    if a is not None and is_card_psi(a) and a == ato(t)[0][0]:
        return _pred_level(l)
    return l

def _lower_succ(X, top):
    """The finite lowering at a limit level: a summand headed by psi_{Omega_{t+1}} (the
    collapse at level t) takes the summands right before it whose level L > t is spelt
    through M(t) (M(L) starts with M(t)) into its argument, as psi_1 takes those at levels
    2, 3, ...:
      W_(w+1) + psi_W_(w+1)(W_(w+1))*w writes psi_W_(w+1)(W_(w+1) + 1),
      W_(w2) + psi_W_(w+1)(W_(w2))*w writes psi_W_(w+1)(W_(w2) + 1).
    Only above the level top = v+1 of the collapse itself (the finite rule's H)."""
    for b in range(1, len(X)):
        t = _true_level(X[b][0])
        la = lead_atom(ato(X[b][0]))
        if (t is None or fin(t) is not None or la is None or not is_card_psi(la)
                or la != ato(X[b][0])[0][0]):
            continue
        mt = M(t)
        a = b
        while a > 0:
            L = _true_level(X[a - 1][0])
            if L is None or cmp_ord(L, t) <= 0 or cmp_ord(L, top) <= 0: break
            mL = M(L)
            if mL[:len(mt)] != mt: break
            i = max(j for j in range(len(mL)) if mL[j] == mt[-1])
            if i + 1 >= len(mL) or mL[i + 1][2] != 0: break
            a -= 1                               # its last column of level t has a rung
        if a < b:
            P = ('psi', ato(Om(add(t, ONE))), X[:b])
            if cmp_exp(P, X[b][0]) < 0:           # only when X[b] absorbs it: at level t
                return add(X[:a], X[b:])         # psi_t(H) is not spelt like H itself
    return X

def _storey_base(H, v1):
    """The base B of the storey in the argument H (the summands above level v+1), with the
    part p the truncation dropped, or None.

    B is H cut right after the first leaf Omega_{v+1} its columns would write under a limit
    marker: for the first summand w^e whose exponent has a cut T(e), B = H[:k] + w^T(e).
    The summands that are themselves atoms (W_w*2 + W_2) have no exponent to cut; they go
    to the finite rule. Examples: W_w*W, W_w*W_2 -> W_w*W; W_w^2*W; W_w^W + W_w -> W_w^W."""
    for k, (g, _) in enumerate(H):
        if is_atom(g):
            if g[0] == 'W' and fin(v1) is not None and _ends_in_leaf(M(g[1]), fin(v1), True):
                # W_W: M(W) ends in the leaf of Omega_1 under a marker, (3,1,0)
                return H[:k] + ((g, 1),), ZERO
            continue
        t = _cut(g, v1)
        if t is not None:
            return H[:k] + ((t[0], 1),), t[1]
    return None

def _cut_w(e):
    """T(e) for the storey at level w: e cut right after the leaf of a level u >= w written
    at depth 1, level with the marker its level column hangs from (W_(w^2) + W_(w+1) ->
    W_(w^2) + W_w; inside a term w^f first, as in _cut). None when there is none."""
    w = ((ONE, 1),)
    for k, (g, c) in enumerate(e):
        if g == ZERO: return None
        if not is_atom(g):
            t = _cut_w(g)
            if t is not None:
                return e[:k] + ((t, 1),)
        if g[0] != 'W' or fin(g[1]) is not None or cmp_ord(g[1], w) <= 0:
            continue
        p = e[k + 1:]
        run = M(g[1])[1:]
        m = _attach(run)
        ay = run[m][1] if m is not None else run[-1][1]
        L = lvl(p) if p else None
        if ay != 1 or L is None or cmp_ord(L, w) < 0:
            return None
        # the largest u <= L with its leaf at depth 1 (W_(w^3)*W_(w^2): u = w^2 itself;
        # W_(w^2)*W_(w+1): u = w)
        Lf = L[:-1] if L and L[-1][0] == ZERO else L
        u = next((c_ for c_ in (L, Lf, w) if c_ and cmp_ord(c_, w) >= 0 and leaf_y(c_) == 1),
                 None)
        if u is None: return None
        return e[:k] + ((g, c), (Om(u), 1))
    return None

def _ends_in_leaf(m, y, deeper=False):
    """Does the matrix m end in a z0 leaf at depth y (or deeper) under a marker at the
    same depth?"""
    if len(m) < 2 or m[-1][2] != 0 or m[-1][1] < y or (m[-1][1] != y and not deeper):
        return False
    if m[-1][1] != y:                            # deeper: only in the psi_1 storey of M
        tp, _ = _forest(m)                       # (M(W_2) = ...(1,1,0)(2,2,1)(3,2,1)(4,2,0))
        if m[max(i for i in range(1, len(m)) if tp[i] == 0)] != (1, 1, 0):
            return False
    y = m[-1][1]
    par, _ = _forest(m)
    p = par[len(m) - 1]
    return p is not None and m[p][2] == 1 and m[p][1] == y

def _cut(e, v1):
    """T(e): the exponent e cut right after its first leaf Omega_{v+1} under a limit
    marker. In the order the columns are written: inside a term w^f first (T(f), and what
    follows is dropped), then after a term g at an infinite level whose rest p is at a
    finite level >= v+1 (g + Omega_{v+1}: W_w + W_2 -> W_w + W, W_w*2 + W). A rest at the
    marker's own level (W_w*w + W_w) is the leaf of that level, not Omega_{v+1}, and cuts
    nothing. Returns (T(e), p) or None."""
    for k, (g, c) in enumerate(e):
        if g == ZERO: return None
        if not is_atom(g):
            t = _cut(g, v1)
            if t is not None:
                return e[:k] + ((t[0], 1),), t[1]
        if fin(lvl(g) or ZERO) is not None: continue
        p = e[k + 1:]
        if (g[0] == 'W' and fin(v1) is not None and c == 1 and p
                and _ends_in_leaf(M(g[1]), fin(v1))):
            return e[:k + 1], p                 # W_W*w: W_W itself ends in that leaf
        if p and lvl(p) is not None and fin(lvl(p)) is None:
            continue                            # p is another limit term: look inside it
        lp = fin(lvl(p) or ZERO) if p else None
        if lp is not None and cmp_ord(nat(lp), v1) >= 0:
            return e[:k] + ((g, c), (Om(v1), 1)), p
        return None
    return None

def write_level(v, x, d, arg=False, *ladders, own=None, own_dx=0, own_dy=None,
                sib=None, anc_leaf=None, gap=False):
    """The columns that name the level Omega_v at x, for a column at chain depth d.

    A unit's leaf (arg=False) only names the level, and one column does that: the row-1
    entry of M(v)'s last column. What that loses -- Omega_w and Omega_1 both leave a leaf
    at y=1 -- the suffix in append_suffix puts back.

    In the argument of a collapse (arg=True) the level is spelt out instead, by M(v)
    itself. What the context already provides is measured against its ladder matrix --
    the plain staircase M(d), the matrix so far, M(u) inside psi_{Omega_u} -- as the deepest
    level column inside a longest common prefix; only M(v) past that column is written. The
    levels the context spends on something else push the copy that much deeper, so every
    entry whose row-1 value tracks the unit level is raised by the difference; the ones
    naming an absolute level (Omega leaves, psi nodes) keep theirs.
    """
    base = M(v)
    if not arg:
        # A unit's leaf only has to name the level, and one column does that: the row-1
        # entry of M(v)'s last column, with z=0 (the level itself, not its spelling).
        return [(FinLeaf if fin(v) is not None else Leaf)((x, base[-1][1], 0))]
    par, _ = _forest(base)
    lev = idx = 0                                # the last level column the context covers
    for lad in (M(nat(d)),) + ladders:           # the plain staircase, plus what is around
        n = 0
        while n < len(lad) and n < len(base) and lad[n] == base[n]: n += 1
        for i in range(1, n):                    # the chain only reaches depth d
            if _is_level(base, par, i) and base[i][1] <= d and i > idx:
                lev, idx = base[i][1], i
    best = None                                  # (cand, dx, dy) from the ladders of our own
    if sib is not None and sib[0] is not None and len(sib[0]) > 2 and len(base) > 2:
        sl, sdx, sdy = sib
        sp, _ = _forest(sl)
        j0 = max([i for i in range(1, len(sl)) if sp[i] == 0] or [1])
        m, r = sl[j0], sl[j0 + 1] if j0 + 1 < len(sl) else None
        if (m == base[1] and m[2] == 1 and r is not None and r[2] == 0
                and r[0] == m[0] + 1 and r[1] == m[1] and base[2][2] == 1
                and base[2][1] == base[1][1] and all(c[0] > base[1][0] for c in base[2:])):
            # the siblings' last unit opens with the marker of level w and its rung:
            # the rest of M(v) goes one storey deeper under that rung (W_(W_w*w) +
            # W_(w^2) writes ...(1,1,1)(2,1,0)...(3,2,1)(4,2,1))
            out = []
            for i, c in enumerate(base[1:]):
                rel = _relative(base, par, 1 + i)
                cc = (c[0] + 2 + sdx, c[1] + (1 + sdy if rel else 0), c[2])
                out.append(FinLeaf(cc) if not rel and c[2] == 0 and c[1] > 0 else cc)
            return out
    if (own is not None and own_dy is not None and len(own) == len(base) + 1 >= 3
            and [tuple(c) for c in own[:len(base)]] == [tuple(c) for c in base]
            and base[-1][2] == 1 and own[len(base)][2] == 1
            and own[len(base)][1] == base[-1][1] and own[len(base)][0] == base[-1][0] + 1):
        # M(v) is a proper head of the ancestors' spelling (W_w inside the argument of
        # psi_W_(w^2+1), whose column spells (1,1,1)(2,1,1)): v's leaf hangs from that
        # head's last marker, and v's suffix is left pending
        m = base[-1]
        sf = suffix(v)
        return [Leaf((m[0] + 1 + own_dx, m[1] + own_dy, 0))] + \
            [Suf((c[0] + own_dx, c[1] + own_dy, c[2])) for c in sf]
    if own is not None and len(own) == 1 and own_dy is not None and len(base) > 2:
        # right under a collapse column that M(v) itself restarts with at the top (the
        # storey of M(W_2) is (1,1,0)(2,2,1)(3,2,1)(4,2,0)): only that part is written
        tops = [i for i in range(2, len(base)) if par[i] == 0 and base[i] == (1, 1, 0)]
        if tops and own_dy >= 1:                 # (inside psi_k, lifted by k - 1)
            out = []
            for i in range(tops[-1] + 1, len(base)):
                c = base[i]
                rel = _relative(base, par, i)
                cc = (c[0] + own_dx - 1, c[1] + (own_dy - 1 if rel else 0), c[2])
                out.append(FinLeaf(cc) if not rel and c[2] == 0 and c[1] > 0 else cc)
            return out
    cands = [(own, own_dx, own_dy, False, None)] if own is not None else []
    if sib is not None and sib[0] is not None and len(sib[0]) > 1:
        # the siblings: all they wrote, or only their last unit (the root's last child)
        sp, _ = _forest(sib[0])
        j0 = max([i for i in range(1, len(sib[0])) if sp[i] == 0] or [1])
        cands.append(sib + (True, list(range(len(sib[0])))))
        if j0 > 1:
            cands.append(sib + (True, [0] + list(range(j0, len(sib[0])))))
    for lad_, dx_, dy_, is_sib, ch in cands:
        flat = lad_
        if is_sib:
            lad_ = [flat[i] for i in ch]
        n = 0
        root = False
        while (n < len(lad_) and n < len(base) and lad_[n] == base[n]
               and not (is_sib and (isinstance(lad_[n], SameLeaf) or
                                    (isinstance(lad_[n], Leaf)
                                     and not isinstance(lad_[n], FinLeaf))))):
            n += 1                               # (a leaf is no rung)
        if not is_sib:                           # the ancestors: M(v) goes on after them
            cand = n - 1 if n == len(lad_) else -1   # (psi_{Omega_{w+1}}: after M(w))
        elif (n == len(base) and base[-1][2] == 0 and base[-1][1] > 0
              and _relative(base, par, len(base) - 1)):
            cand = n - 2                         # a sibling spelt all of M(v): its leaf again
        else:                                    # or the deepest level column they share
            cs = [i for i in range(1, n) if _is_level(base, par, i)]
            cand = max(cs) if cs else -1
            if cand < 0 and idx == 0 and len(lad_) > 1 and lad_[1][2] == 1:
                cand, root = 0, True             # only the root: W_(w^2) + W_(w+1)
        if (cand > idx or root) and (best is None or cand > best[0]):
            best = (cand, dx_, dy_,
                    flat[ch[cand]:] if is_sib else None)   # from the shared column on
    own = None
    seg = []
    if best is not None:
        idx, own_dx, own_dy, slad = best
        lev, own = base[idx][1], True
        if slad is not None and len(slad) > 1 and slad[1][2] == 1:
            # what the siblings wrote past the shared level column starts with a marker
            # (W_(w2): (3,2,1)): a column deeper than it takes a storey first, a copy of
            # that part moved to the column's own place
            seg = slad[1:]
    tail = base[idx + 1:]
    if not tail:                                 # the chain already spells v out
        return [(x, base[-1][1], 0)]
    if anc_leaf is not None and anc_leaf[0] is not None and len(anc_leaf[0]) > 1:
        a_own, p = anc_leaf[0], anc_leaf[1]
        apath = anc_leaf[2] if len(anc_leaf) > 2 else None
        n = 0
        while n < len(a_own) and n < len(base) and a_own[n] == base[n]: n += 1
        rest = base[n - 1:] if n and base[n - 1][2] == 1 else base[n:]
        if (best is None and p[2] == 0 and rest and rest[0][2] == 1):
            # under a leaf p the ancestors do not spell all of M(v): what is left, from
            # the last marker they share, sits one deeper than p (W_(w2), W_(w^2) under
            # the leaf of W_(w+1))
            sx, sy = p[0] + 1 - rest[0][0], p[1] + 1 - rest[0][1]
            r0 = len(base) - len(rest)
            k = _suflen(base, v)                 # its upgrade suffix stays where it is
            if k and len(rest) > k and all(c[0] > rest[0][0] for c in rest[1:len(rest) - k]):
                rest = rest[:len(rest) - k]
            else:
                k = 0
            out = []
            for i, c in enumerate(rest):
                rel = _relative(base, par, r0 + i)
                cc = (c[0] + sx, c[1] + (sy if rel else 0), c[2])
                out.append(FinLeaf(cc) if not rel and c[2] == 0 and c[1] > 0 else cc)
            ox, oy = (own_dx, own_dy or 0) if own is not None else (0, 0)
            return out + [Suf((c[0] + ox, c[1] + oy, c[2])) for c in base[len(base) - k:len(base)]] if k else out
        if (p[2] == 1 and n == len(a_own) and n < len(base) and base[n][2] == 1
                and base[n][1] == a_own[-1][1]
                and all(c[0] > base[n - 1][0] for c in base[n:])):
            # under a marker p (the column of psi_W_(w+1)) a marker at its own depth would
            # read as p's level: a rung first, then the rest one storey deeper
            # (psi_W_(w+1)(W_(w^2)) writes (1,1,1)(2,1,0)(3,2,1)(4,2,1)); an absolute
            # level in it keeps its depth (psi_W_(w+1)(W_W): ...(6,1,0))
            rest = base[n - 1:]
            sx, sy = p[0] + 2 - rest[0][0], p[1] + 1 - rest[0][1]
            rung = [] if sib is not None else [(p[0] + 1, p[1], 0)]   # a sibling laid it
            out = []
            for i, c in enumerate(rest):
                rel = _relative(base, par, n - 1 + i)
                cc = (c[0] + sx, c[1] + (sy if rel else 0), c[2])
                out.append(FinLeaf(cc) if not rel and c[2] == 0 and c[1] > 0 else cc)
            return rung + out
        if (apath is not None and len(apath) >= 2 and p[2] == 1 and n == len(a_own)
                and len(a_own) >= 3 and a_own[-2][2] == 1 and a_own[-2][1] == a_own[-1][1]
                and a_own[-1][0] == a_own[-2][0] + 1 and n < len(base)
                and base[n][0] == a_own[-1][0] + 1
                and all(c[0] > a_own[-2][0] for c in base[n:len(base) - _suflen(base, v)])):
            # under a marker pair (the column of psi_W_(w^2+1) is (1,1,1)(2,1,1)) M(v)
            # would go on as the pair's own level (W_W): a rung under the pair's first
            # marker, then M(v) from that marker one storey deeper
            # (psi_W_(w^2+1)(W_W) writes (1,1,1)(2,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0))
            m = apath[-2]
            k = _suflen(base, v)                 # its upgrade suffix stays where it is
            rest = base[n - 2:len(base) - k]
            sx, sy = m[0] + 2 - rest[0][0], m[1] + 1 - rest[0][1]
            rung = [] if sib is not None else [(m[0] + 1, m[1], 0)]
            out = []
            for i, c in enumerate(rest):
                rel = _relative(base, par, n - 2 + i)
                cc = (c[0] + sx, c[1] + (sy if rel else 0), c[2])
                out.append(FinLeaf(cc) if not rel and c[2] == 0 and c[1] > 0 else cc)
            ox, oy = (own_dx, own_dy or 0) if own is not None else (0, 0)
            return rung + out + [Suf((c[0] + ox, c[1] + oy, c[2])) for c in base[len(base) - k:]]
    bump = d - lev if own is None or own_dy is None else own_dy
    dx = own_dx if own is not None else x - tail[0][0]
    out = []
    seg0 = seg                                   # every storey copies the original part
    upg = len(suffix(v)) if base[-1][2] == 1 else 0
    before_suffix = len(base) - upg - 1 if upg else None   # a leaf the suffix upgrades
    if before_suffix is not None and (base[before_suffix][1] != base[-upg][1] or not gap):
        before_suffix = None                     # (only one level with the suffix; gap path only)
    up = 0                                       # the unit is written this many storeys up
    for i, c in enumerate(tail):
        if (seg and i == 0 and idx > 0 and tuple(c) == tuple(seg[0])
                and seg[-1][2] == 0 and seg[-1][1] == seg[0][1]
                and not any(t[0] == seg[-1][0] and t[1] == seg[-1][1] for t in tail)):
            # it would start on the siblings' marker, whose part ends in a leaf level with
            # it that this unit does not continue (the upgrade reading): a leaf there, and
            # the unit one storey up (W_(w^2)*W_(w+1) + W_(w2) inside psi_W_(w+1))
            out.append((c[0] + dx, c[1] + bump, 0))
            up = 1
        c = (c[0] + up, c[1] + up, c[2])
        rel = _relative(base, par, idx + 1 + i) or idx + 1 + i == before_suffix
        cc = (c[0] + dx, c[1] + (bump if rel or up else 0), c[2])
        if not rel and c[2] == 0 and c[1] > 0:
            pp = next((q for q in reversed(out) if q[0] == cc[0] - 1), None)
            if pp is None or pp[1] != cc[1]:     # an absolute level inside the spelling,
                cc = FinLeaf(cc)                 # not level with the marker above it
        if seg and c[1] > seg[0][1]:             # W_(w2) + W_(w+2): (3,2,0)(4,3,1)(4,3,0)
            # a leaf shallower than the marker moves with it (the leaf of W_w under
            # W_(w2)); one at its depth or deeper names its level and stays (W_(w+1))
            sx, sy = c[0] - seg0[0][0], c[1] - seg0[0][1]
            my = seg0[0][1]
            seg = [a.__class__((a[0] + sx, a[1] if isinstance(a, FinLeaf) or a[1] >= my
                                else a[1] + sy, a[2])) if isinstance(a, Leaf)
                   else _mv(a, sx, sy) for a in seg0]
            cp = [_sh(a, dx, bump) for a in seg]
            if (cc[2] == 0 and len(cp) > 1 and cp[1][2] == 1 and cp[0][2] == 1
                    and cp[1][0] == cp[0][0] + 1 and cp[1][1] == cp[0][1]
                    and any(isinstance(a, Leaf) and not isinstance(a, FinLeaf)
                            and a[0] == seg0[1][0] and a[1] < seg0[0][1] for a in seg0[2:])):
                # the copy opens with a marker pair (a spelt W_W): the leaf hangs from its
                # first marker, where the copy's own leaf was (W_W*W_w + W_(w+2))
                cc = cc.__class__((cp[1][0], cc[1], cc[2]))
                cp = [a for a in cp if not (isinstance(a, Leaf) and not isinstance(a, FinLeaf)
                                            and a[0] == cc[0])]
            out += cp
        out.append(cc)
    return out

def _leaf_tail(gamma, arg, plvl):
    """The level named by the last column block(gamma, .., arg) writes when that column is a
    leaf, else None. Inside a collapse argument a level is spelt out, except one at the
    collapse's own level, which is a leaf there too (psi_W_(w+1)(W_(w+1))*W_w ends in the
    leaf of W_w under the column of level w)."""
    e = gamma[-1][0]
    eo = ato(e)
    rest = strip(e)
    la = lead_atom(eo)
    v = lvl(e)
    if la is not None and is_card_psi(la) and la == eo[0][0]:
        v = _pred_level(v)
    if rest != ZERO:
        return _leaf_tail(rest, la is not None and la[0] == 'psi', v)
    if not arg or (plvl is not None and v is not None and cmp_ord(v, plvl) == 0):
        return v
    return None

def _deepened(seg):
    """Does the marker seg starts with have a descendant in seg at its depth or deeper?"""
    for a in seg[1:]:
        if a[0] <= seg[0][0]: return False
        if a[1] >= seg[0][1] and a[2] == 1: return True
    return False

def _capped_leaf(v, leaf, path, spell=None):
    """An exponent leaf under a marker only reaches the marker's depth; each step further
    is a storey, a lifted copy of the chain from the deepest level column it shares with
    M(v) (W_(w2)*W_(w+2): (3,2,1) then (4,2,0)(3,2,0)(4,3,1)(5,3,0))."""
    m = path[-1]
    ph = (leaf[0], m[1], 0)                      # the leaf at the marker's depth
    chain = list(spell if spell is not None else path) + [ph]
    own, x0, y0 = _normal(chain)
    base = M(v)
    par, _ = _forest(base)
    n = 0
    while n < len(own) and n < len(base) and own[n] == base[n]: n += 1
    cs = [i for i in range(1, n) if _is_level(base, par, i)]
    if not cs: return [leaf]
    seg = chain[max(cs):]
    out = [ph]
    for _ in range(leaf[1] - m[1]):
        seg = [c.__class__((c[0] + 1, c[1] if isinstance(c, FinLeaf) else c[1] + 1, c[2]))
               for c in seg]
        out += seg
    return out

def _attach(run):
    """Where the children of a spelt level hang, as an index into run, or None for its last
    column. A level ending in a marker c under a marker m at the same depth (W_(w^2):
    (1,1,1)(2,1,1)), with only shallower columns after it, is continued by siblings of c:
    W_(w^2)*w writes (1,1,1)(2,1,1)(2,0,0), W_W*w ...(2,2,1)(3,2,1)(4,1,0)(3,0,0)."""
    if len(run) < 2: return None
    par, _ = _forest(run)
    for j in range(len(run) - 1, 0, -1):
        m = par[j]
        c = run[j]
        if m is not None and c[2] == 1 and run[m][2] == 1 and run[m][1] == c[1]:
            # A lower column shields its whole subtree, even when one
            # of its descendants subsequently returns to this height.
            hidden = set()
            for k in range(j + 1, len(run)):
                if run[k][1] < c[1] or par[k] in hidden:
                    hidden.add(k)
                else:
                    return None
            return m
    return None

def _anc(lad, run):
    """The ancestors the children of a run hang from: the chain of lad above run's first
    column (a sibling's ladder the run was written against), then the whole run."""
    out = []
    need = run[0][0] - 1
    for c in reversed(lad):
        if c[0] == need: out.insert(0, c); need -= 1
    return out + list(run)

class Leaf(tuple):
    """A column that names an absolute level (an exponent leaf): a storey copies it
    without raising its row-1 entry."""

_LAST_PEND = [[]]

class Suf(tuple):
    """An upgrade suffix column a spelling leaves pending (the next unit may absorb it)."""

class SameLeaf(tuple):
    """A leaf naming the level of the column above it (W_w^2 = (1,1,1)(2,1,0)): it moves
    with a storey like the spelling, but is no rung of a ladder."""

class FinLeaf(Leaf):
    """A leaf naming a finite level (W, W_2): a storey copies it as it is."""

def _sh(c, dx, dy):
    """c moved by (dx, dy), keeping what kind of column it is."""
    return c.__class__((c[0] + dx, c[1] + dy, c[2]))

def _mv(c, dx, dy):
    """c moved by dx, and by dy unless it is a Leaf."""
    return c.__class__((c[0] + dx, c[1], c[2])) if isinstance(c, Leaf) else (c[0] + dx, c[1] + dy, c[2])

def _suflen(base, v):
    """The length of the upgrade suffix M(v) = base ends in (the z1 columns after its last
    z0 column, at the top level), or 0."""
    sf = suffix(v)
    if not sf or len(base) <= len(sf) + 1: return 0
    if [tuple(c) for c in base[-len(sf):]] != [tuple(c) for c in sf]: return 0
    return len(sf) if sf[0][0] == 1 else 0

def _normal(lad):
    """The ladder lad moved so that its first column (the collapse) is (0,0,0): (own, dx)."""
    if not lad: return None, 0, None
    x0, y0 = lad[0][0], lad[0][1]
    return [_sh(c, -x0, -y0) for c in lad], x0, y0

def _own(v, run):
    """(M(v), dx) when the column run is M(v) itself moved by dx (a spelt level), else ()."""
    if v is None: return ()
    m = M(v)
    if len(m) < 2 or len(run) != len(m) - 1: return ()
    dx = run[0][0] - m[1][0]
    dy = run[0][1] - m[1][1]                     # a lifted copy (inside psi_1) moves y too
    if run != [(c[0] + dx, c[1] + dy, c[2]) for c in m[1:]]: return ()
    return (m, dx)

def _pred_level(u):
    """u' for a successor level u = u' + 1, else u."""
    if u and u[-1][0] == ZERO:
        return u[:-1] + (((ZERO, u[-1][1] - 1),) if u[-1][1] > 1 else ())
    return u

def block(gamma, x, d=0, arg=False, ctx=None, plvl=None, py=None, top=True, path=(),
          pleaf=False, spell=None):
    """Copy the ordinal gamma into columns: one column per summand w^delta of gamma, and
    the children of that column spell out strip(delta).

    d is the level the surrounding chain of z0 ancestors already reaches, and arg says the
    columns are the argument of a collapse (the uncollapse). A countable summand is the
    single psi_0 node (x,0,0); an uncountable one names its level through write_level.

    With a context, append the embedded collapse directly to the current
    columns. Without one, use the separate rules for general sheet labels.
    """
    cols = ctx if ctx is not None else []
    pend = []                                    # an upgrade suffix waiting for the next unit
    prev = None                                  # the last unit written here: (e, run)
    prev_suf = []                                # its trailing upgrade suffix, if any
    for e, c in gamma:
        eo = ato(e)
        h = eo[0][0] if eo else None
        la = lead_atom(eo)
        sub_arg = la is not None and la[0] == 'psi'
        for _ in range(c):
            start = len(cols)
            lad = list(path)                     # the ladder the run was written against
            v = lvl(e)
            if ctx is None and la is not None and is_card_psi(la) and la == eo[0][0]:
                v = _pred_level(v) or None       # psi_{Omega_1} is countable
            if v is None:
                run = [(x, 0, 0)]
            elif not arg and plvl is not None and cmp_ord(v, plvl) == 0:
                run = [SameLeaf((x, py, 0))]     # the same level as the column above it
            elif (ctx is None and arg and pleaf and plvl is not None and path[-1][2] == 0
                  and fin(plvl) is None and cmp_ord(v, add(plvl, ONE)) == 0):
                # one level above a leaf at a limit level: that leaf is the rung, so only
                # the next leaf is left (psi_W_(w+1)(W_(w+1))^2 writes (2,1,0)(3,2,0))
                run = [(x, py + 1, 0)]
            else:
                if ctx is not None:
                    run = write_level(v, x, d, arg, cols)
                else:
                    # the ancestors from the enclosing collapse down are a ladder of their
                    # own; a repeated unit shares the previous one up to its leaf
                    # (W_(w+1)*2 writes (1,1,1)(2,1,0)(3,2,0)(3,2,0))
                    own, odx, ody = _normal(list(path))
                    # the siblings already written here are a ladder too: all of it
                    sib = _normal(list(path) + cols[:start]) if arg and start > 0 else None
                    al = (own, path[-1], list(path)) if path else None
                    run = write_level(v, x, d, arg, own=own, own_dx=odx, own_dy=ody,
                                      sib=sib, anc_leaf=al, gap=True)
                    if (sib is not None and pend and run[0][0] <= pend[0][0]
                            and not (run[:len(pend)] == pend)):
                        # the suffix waiting here stays, so it is part of the ladder too
                        sib = _normal(list(path) + cols[:start] + pend)
                        run = write_level(v, x, d, arg, own=own, own_dx=odx, own_dy=ody,
                                          sib=sib, anc_leaf=al, gap=True)
                    if sib is not None: lad = prev[1]
            if (ctx is None and not arg and len(run) == 1 and isinstance(run[0], Leaf)
                    and not isinstance(run[0], FinLeaf) and path and path[0][1] > 0):
                # a limit level's leaf sits as deep as the collapse it is written in lifts
                # it (the leaf of W_w inside psi_1 is at depth 2)
                run = [Leaf((run[0][0], run[0][1] + path[0][1], 0))]
            if (ctx is None and not arg and len(run) == 1 and isinstance(run[0], Leaf)
                    and path and path[-1][2] == 1 and run[0][1] > path[-1][1]
                    and v is not None and fin(v) is None):
                run = _capped_leaf(v, run[0], path, spell)
            rsuf = []
            while run and isinstance(run[-1], Suf):
                rsuf.insert(0, tuple(run.pop()))
            cols += run
            # the children of a collapse are its argument, written one level up
            if ctx is not None:
                sub = strip(e)
                nx, nd = run[-1][0] + 1, run[-1][1]
                block(sub, nx, nd, sub_arg, ctx, v, run[-1][1])
            else:
                sub = strip(e)
                coll = la is not None and la[0] == 'psi' and not is_card_psi(la)
                k = None if coll else _attach(run)
                cp = [run[-1]] if coll else _anc(lad, run)
                hx, hy = cp[-1][0] + 1, cp[-1][1]
                if k is not None:                # hang from the marker pair's parent
                    hx, hy = run[k][0] + 1, run[k][1]
                    if not sub_arg:              # (an argument keeps the whole spelling
                        cp = cp[:len(cp) - len(run) + k + 1]    # as its ladder)
                full = [run[-1]] if coll else _anc(lad, run)
                cols += block(sub, hx, hy, sub_arg, None, v, hy, False, cp, len(run) == 1,
                              full)
                kid_pend = _LAST_PEND[0]
                prev = (v if arg else None, lad + run)
                # a leaf that ends the children and names a limit level (W_w^2 writes
                # (1,1,1)(2,1,0) + suffix (1,1,1)) takes its upgrade suffix; the next unit
                # absorbs it when it starts with the same columns and has children of its
                # own (W_w^2 + W_w*w, W_w^2*2), not when it is the bare marker (W_w^2 + W_w);
                # a unit hanging deeper than the suffix (under a shared ladder) absorbs it
                unit = cols[start:]
                if (pend and arg and unit[0][0] <= pend[0][0]
                        and not (unit[:len(pend)] == pend and len(unit) > len(pend))):
                    cols[start:start] = pend
                pend = []
                if (arg and prev_suf and cols[start - len(prev_suf):start] == prev_suf
                        and unit[:len(prev_suf)] == prev_suf and len(unit) > len(prev_suf)):
                    # the previous unit's spelling ended in its level's upgrade suffix
                    # (M(W_w) = ...(3,1,0)(1,1,1)); this unit absorbs it as well
                    del cols[start - len(prev_suf):start]
                    start -= len(prev_suf)
                # the part of the spelling from its last restart at the first column's x
                # (M(W_w)'s suffix (1,1,1), M(W_2)'s storey (1,1,0)(2,2,1)(3,2,1)(4,2,0))
                sf = suffix(v) if (arg and v is not None and len(run) > 1) else []
                prev_suf = run[-len(sf):] if sf and len(run) > len(sf) and \
                    [(c[1], c[2]) for c in run[-len(sf):]] == [(c[1], c[2]) for c in sf] else []
                rs = [j for j in range(1, len(run)) if run[j][0] == run[0][0]] \
                    if (arg and v is not None and len(run) > 1) else []
                if not prev_suf and rs:
                    prev_suf = run[rs[-1]:]
                tl = _leaf_tail(sub, sub_arg, v) if sub != ZERO else None
                if tl is not None and cols[-1][2] == 0:
                    pend = append_suffix(cols, tl)[len(cols):]
                if rsuf and not pend:
                    pend = rsuf                  # a spelling's own suffix, still pending
                elif sub != ZERO and not pend and kid_pend:
                    pend = kid_pend              # (one left pending inside the children)
    _LAST_PEND[0] = pend if (ctx is None and not top) else []
    return cols + pend if top else cols         # an inner suffix waits for the unit above

def suffix(v):
    """The trailing z1 columns of M(v) (the part after its last z0 column).

    A limit level is named by the same leaf as the level with the same last row-1 entry
    (Omega_w and Omega_1 both leave a leaf at y=1), and this suffix is what tells them
    apart. It only shows up when the leaf ends the matrix -- the upgrade effect: anything
    written after the leaf absorbs it.
    """
    cols = M(v)
    i = max(j for j in range(len(cols)) if cols[j][2] == 0)
    return cols[i + 1:]

def append_suffix(cols, v, storeys=0, tail_sub=None):
    """Append the upgrade suffix for level v, copied from where v is already spelt.

    The suffix repeats the marker run that names v, so it lands on the run already in the
    matrix. Each storey lifts that run one level, so the most lifted copy present is the
    one to repeat; M(v)'s own columns are the fallback."""
    if cols[-1][2] != 0: return cols          # only a leaf takes an upgrade suffix
    suf = suffix(v)
    if not suf:
        # an uncountable level leaves no marker of its own; its upgrade repeats the last
        # sub-unit of the storey that named it
        return cols + tail_sub if (tail_sub and lvl(v) is not None) else cols
    n = len(suf)
    dx = [c[0] - suf[0][0] for c in suf]
    runs = []                                    # maximal runs of markers
    i = 0
    while i < len(cols):
        if cols[i][2] == 1:
            j = i
            while (j + 1 < len(cols) and cols[j + 1][2] == 1
                   and cols[j + 1][0] == cols[j][0] + 1): j += 1
            runs.append(i); i = j + 1
        else:
            i += 1
    lift0 = max(cols[-1][1] - leaf_y(v), 0)      # the lift the leaf just written sits at
    for k in [lift0] + [j for j in range(storeys, -1, -1) if j != lift0]:
        pat = [(c[1] + k, c[2]) for c in suf]
        for i in reversed(runs):                 # a run's own head spells the level
            seg = cols[i:i + n]
            if (len(seg) == n and [(c[1], c[2]) for c in seg] == pat
                    and [c[0] - seg[0][0] for c in seg] == dx):
                return cols + seg
    return cols + suf

def leaf_y(v):
    """The row-1 entry a leaf naming level v carries."""
    return M(v)[-1][1]

def _index_term(v):
    """Read a CNF index as a term for comparison with a row-1 ancestor."""
    if is_atom(v):
        if v[0] == 'W':
            return (_index_term(v[1]), terms.Z, terms.Z)
        index = _pred_level(lvl(v)) if is_card_psi(v) else v[1]
        return terms.sp(_index_term(index), terms.Z, _index_term(v[2]))
    value = terms.Z
    for e, count in v:
        power = terms.omega(_index_term(e))
        for _ in range(count):
            value = terms.add(value, power)
    return value

class _Units:
    """Construct the additive units, including units nested in an upgrade.

    A position that has moved into a new storey can be copied again while
    spelling a nested subscript. Keep the new location of the old leaf so
    that each return from recursion resumes at the current copy.

    'more' is the exclusive upper bound on anchor positions affected
    by the continuation. Zero ends the branch, infinity means an
    ordinary continuation, and a collapse can impose a finite bound.
    """
    CONTINUE = float('inf')

    def __init__(self):
        self.cols = []
        self.moved = {}
        self.next_index = {}

    def _rung(self, x, target):
        """Deepest z0 ancestor with a smaller index, and the units still to add."""
        value = _index_term(target)
        n = len(self.cols)
        ev = Ev2(self.cols + [(x, 1, 0)])
        i = ev.par(0, n)
        while i is not None:
            if self.cols[i][2] == 0:
                try:
                    prefix = ev.v(i)
                except terms.Cycle:
                    # This candidate depends on the unfinished digit itself.
                    pass
                else:
                    if prefix < value:
                        # Ordinal left subtraction drops the common leading
                        # summands. A smaller residual prefix is absorbed.
                        rest = units(target)
                        k = 0
                        while (prefix and k < len(rest)
                               and terms.head(prefix) == _index_term(((rest[k], 1),))):
                            k += 1
                            prefix = prefix[2]
                        return i, rest[k:]
            i = ev.par(0, i)
        raise Unsupported("no lower rung for the subscript")

    def _implicit(self, target):
        """Will an ordinary continuation already name the requested level?

        A dummy sibling triggers the ancestor case of the upgrade rule.
        Only the current leaf's index is read, never the root's output.
        """
        n = len(self.cols) - 1
        ev = Ev2(self.cols + [(self.cols[n][0], 0, 0)])
        try:
            return ev.v(n) == _index_term(target)
        except terms.Cycle:
            return False

    def _replay(self, i, n, step):
        """Copy [i,n) under a new anchor, leaving n for the caller to fill."""
        length = n - i
        while n in self.moved:
            n = self.moved[n]
        i = n - length
        start = len(self.cols)
        for j in range(i, n):
            x, y, z = self.cols[j]
            # Absolute references outside this row-1 subtree keep their y.
            rise = int(is_ancestor(self.cols, 1, i, j))
            self.cols.append((x + step, y + rise, z))
            # Preserve the first link if a later, longer copy includes
            # this position and its copy. Follow the links in time order.
            self.moved.setdefault(j, start + (j - i))
        self.moved[n] = len(self.cols)
        return start, self.cols[n][0] + step

    def _level(self, x, target, more):
        """Write a leaf, then its upgrade and any copies needed to continue."""
        i, rest = self._rung(x, target)
        active = i < more
        if more in self.next_index:
            base, following = self.next_index[more]
            active = i < base or (i <= more and following > _index_term(target))
        dx = dy = 0
        for k, exponent in enumerate(rest):
            final = k == len(rest) - 1
            px, py, _ = self.cols[i]
            n = len(self.cols)
            self.cols.append((x, py + 1, 0))
            if final and active and self._implicit(target):
                break
            # A successor needs no explicit marker. For an infinite
            # summand the marker is a complete unit, including its digits.
            step = 1
            if exponent:
                step = 2
                sx, sy = self._body(ato(exponent), px + 1, py + 1,
                                    more if final else self.CONTINUE)
                dx += sx
                dy += sy
            if final and not active:
                break
            i, x = self._replay(i, n, step)
            dx += step
            dy += 1
            if final:
                # Keep this level. For a nonfinal replay the next iteration
                # instead advances one rung from the copied anchor.
                self.cols.append((x, self.cols[i][1], 0))
        return dx, dy

    @staticmethod
    def _residual(v, t):
        """Left difference d with v+d=t, given v < t."""
        for e in units(v):
            if cmp_exp(t[0][0], e) > 0:
                break  # The leading summand absorbs the rest of v.
            t = lsub(e, t)
        return t

    @staticmethod
    def _cardinal_products(arg):
        """Products Omega_t * omega^Y with a countable exponent Y."""
        return all(lead_atom(e) and lead_atom(e)[0] == 'W' and not lvl(strip(e))
                   for e, _ in arg)

    def _with_child(self, i):
        """Read a collapse anchor with an ordinary child already present."""
        x, y, _ = self.cols[i]
        return Ev2(self.cols + [(x + 1, y + 1, 0)])

    def _copy_siblings(self, i, prior, step):
        """Lift the preceding siblings into a shared subscript prefix."""
        prefix = self.cols[i:i + 1 + prior]
        par = _forest(prefix)[0]
        ev = Ev2(self.cols)
        for p in range(i + 1, i + 1 + prior):
            x, y, z = self.cols[p]
            # An ordinary leaf under a digit that points straight back
            # to i keeps its index. An upgraded one carries its marker.
            relative = (_relative(prefix, par, p - i)
                        or ev.upg(p) is not None or y > self.cols[i][1] + 1)
            rise = int(relative and is_ancestor(self.cols, 1, i, p))
            self.cols.append((x + step, y + rise, z))

    def _resume_path(self, origin, i, target, path):
        """Return to the latest copy whose index precedes the next target."""
        ev = self._with_child(i)
        while i > origin and (self.cols[i][2] or ev.v(i) >= target):
            i = ev.par(0, i)
        prefix = ev.v(i)
        while prefix and terms.head(prefix) == terms.head(target):
            prefix, target = prefix[2], target[2]
        length = 0
        while target:
            length += 1
            target = target[2]
        return i, path[-length:]

    def _trailing_marker(self, i, e):
        """Can a nonempty argument reuse the preceding upgrade marker?"""
        ev = Ev2(self.cols)
        if not ev.children[i]:
            return False
        j = ev.children[i][-1]
        if j not in ev.upgs or not ev.topped(j):
            return False
        target = terms.add(ev.v(i), _index_term(((e, 1),)))
        return ev.v(j) == target

    def _paths(self, i, paths, tails, more):
        """Share nonterminal units and attach each tail to its final root."""
        base = i
        targets = []
        if len(paths) > 1:
            prefix = self._with_child(i).v(i)
            for path in paths:
                target = prefix
                for exponent in path:
                    target = terms.add(target, _index_term(((exponent, 1),)))
                targets.append(target)
        pos = 0
        while pos < len(paths):
            # A copy lifted for an earlier sibling may be too high for
            # this one. Recompute its address from the original anchor.
            if base != i:
                i, paths[pos] = self._resume_path(base, i, targets[pos], paths[pos])
            e = paths[pos][0]
            end = pos + 1
            descend = len(paths[pos]) > 1
            if descend:
                while end < len(paths):
                    level, rest = (self._resume_path(base, i, targets[end], paths[end])
                                   if base != i else (i, paths[end]))
                    if level != i or len(rest) == 1 or rest[0] != e:
                        break
                    paths[end] = rest
                    end += 1
            origin = i
            follows = more
            if end < len(paths):
                # Only a strictly higher next index requires a replay
                # at this anchor or an earlier copy of it. Ancestors
                # before the entire group always see continuation.
                self.next_index[i] = (base, targets[end])
                follows = i
            x, y, _ = self.cols[i]
            start = len(self.cols)
            prior = start - i - 1
            if e and not (tails[pos] and not descend and self._trailing_marker(i, e)):
                bound = self.CONTINUE if descend or tails[pos] else follows
                self._body(ato(e), x + 1, y + 1, bound)
                while self.moved.get(i, -1) >= start:
                    i = self.moved[i]
                x, y, _ = self.cols[i]
            if not e or descend:
                step = 2 if e else 1
                j = len(self.cols)
                self.cols.append((x + step, y + 1, 0))
            if descend:
                self._copy_siblings(i, prior, step)
                self._paths(j, [p[1:] for p in paths[pos:end]], tails[pos:end], follows)
            elif tails[pos]:
                self._block(tails[pos], x + 2, follows)
            if descend or tails[pos]:
                while self.moved.get(i, -1) >= start:
                    i = self.moved[i]
            pos = end
            if pos < len(paths):
                del self.next_index[origin]
                if i != origin:
                    # The bound is exclusive. Follow the last included
                    # column if the preceding group moved it.
                    while more - 1 in self.moved:
                        more = self.moved[more - 1] + 1

    def _argument(self, v, arg, x, y, more):
        """Write the children of a collapse column (x,y,0) at level v.

        For Omega_t with t > v, use the residual subscript d with v+d=t.
        The collapse column already serves as the first anchor. Nested
        cardinals then use the same upgrade and replay as outer units.
        """
        t = lvl(arg)
        if t and cmp_ord(v, t) < 0:
            if (self._cardinal_products(arg) and cmp_ord(v, lvl(arg[-1][0])) < 0
                    and sum(c for _, c in arg) > 1):
                exponents = units(arg)
                paths = [units(self._residual(v, lvl(e))) for e in exponents]
                tails = [strip(e) for e in exponents]
                i = len(self.cols) - 1
                return self._paths(i, paths, tails, min(i, more))
            if len(arg) == 1 and arg[0][1] == 1 and lead_atom(arg) == Om(t):
                residual = self._residual(v, t)
                # Omega_t * omega^tail has its argument under the last
                # unit's root, even when that root is followed by digits.
                tail = strip(arg[0][0])
                # An outer continuation cannot change markers anchored
                # within this collapse. A child of the last root can.
                bound = min(more, len(self.cols) - 1)
                root = self._units(residual, x, y, True, self.CONTINUE if tail else bound)
                if tail:
                    self._block(tail, root + 1, bound)
                return
        block(arg, x + 1, y, True, self.cols)
        if not more:
            self._close_argument(arg, True, v)

    def _block(self, gamma, x, more):
        dx = dy = 0
        summands = units(gamma)
        for i, e in enumerate(summands):
            v = lvl(e)
            atom = lead_atom(e)
            if atom and is_card_psi(atom):
                v = _pred_level(v)
            follows = self.CONTINUE if i + 1 < len(summands) else more
            if not v:
                if is_atom(e) and e[0] == 'psi':
                    arg = e[2]
                    if self._cardinal_products(arg) or (len(arg) == 1 and arg[0][1] == 1
                                                and lead_atom(arg)[0] == 'W'):
                        # A countable collapse starts its own level-zero
                        # ladder. Resume below the last root, not its digit.
                        self.cols.append((x, 0, 0))
                        self._argument(ZERO, arg, x, 0, 0)
                    else:
                        self.cols.extend(block(lower(((e, 1),)), x))
                else:
                    block(((e, 1),), x, ctx=self.cols)
                    if not follows:
                        self._close_argument(((e, 1),), False, None)
                continue
            rest = strip(e)
            sx, sy = self._level(x, v, self.CONTINUE if rest else follows)
            x += sx
            dx += sx
            dy += sy
            if rest:
                if atom[0] == 'psi':
                    # Replaying the collapse column itself (or a later
                    # anchor) moves its digits, not its outer siblings.
                    # Only replays including the preceding column shift
                    # the caller's coordinates.
                    prev = len(self.cols) - 2
                    self._argument(v, rest, x, self.cols[-1][1], follows)
                    current = prev
                    while current in self.moved:
                        current = self.moved[current]
                    sx = self.cols[current][0] - self.cols[prev][0]
                    sy = self.cols[current][1] - self.cols[prev][1]
                else:
                    sx, sy = self._block(rest, x + 1, follows)
                x += sx
                dx += sx
                dy += sy
        return dx, dy

    def _close_argument(self, gamma, arg, level):
        """An embedded collapse can end in a limit leaf of its own."""
        v = _leaf_tail(gamma, arg, level)
        if v:
            self.cols = append_suffix(self.cols, v)

    def _body(self, beta, x, y, more):
        dx = dy = 0
        self.cols.append((x, y, 1))
        digits = units(pred_beta(beta))
        for i, e in enumerate(digits):
            self.cols.append((x + dx + 1, y + dy, 1))
            follows = self.CONTINUE if i + 1 < len(digits) else more
            sx, sy = self._block(ato(e), x + dx + 2, follows)
            dx += sx
            dy += sy
        return dx, dy

    def _units(self, alpha, x, y, anchored, more):
        """Return the final root's depth, accounting for inserted storeys."""
        summands = units(alpha)
        for i, e in enumerate(summands):
            if not anchored:
                self.cols.append((x + 1, y, 0))
            x += 1 if anchored else 2
            y += 1
            if e:
                follows = self.CONTINUE if i + 1 < len(summands) else more
                sx, sy = self._body(ato(e), x, y, follows)
                x += sx
                y += sy
            else:
                self.cols.append((x, y, 0))
            anchored = not e
        return x

    def build(self, alpha):
        self._units(alpha, -1, 0, False, 0)
        return self.cols


def M_psi_level(u, X):
    """M of a collapse with sheet subscript Omega_u."""
    return M(_cnf_psi(ato(Om(u)) if u else ONE, X))


def M(alpha):
    """alpha -> the standard form of psi_0(Omega_alpha).

    Use direct insertion for a single cardinal. For arithmetic, the
    upgrade and replay rules build the base while placing the first unit.
    """
    v = lvl(alpha)
    if v is not None and alpha == ato(Om(v)):
        return M_Omega(v)
    return _Units().build(alpha)

def Many(t):
    """M(alpha) for the string t; None when it does not parse."""
    a = parse(t)
    if a in (None, ZERO): return None
    return M(a)

# ---- alpha = Omega_v: a second storey built out of B ----
BASE_B = [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0)]   # = M(Omega_1)

def lift(cols, k=1):
    return [(c[0] + k, c[1] + k, c[2]) for c in cols]

def _forest(cols):
    par = [None] * len(cols); kids = [[] for _ in cols]
    for i in range(len(cols)):
        for j in range(i - 1, -1, -1):
            if cols[j][0] < cols[i][0]:
                par[i] = j; kids[j].append(i); break
    return par, kids

def _is_level(cols, par, i):
    """Is this a level column (an anchor or a +1 marker)? Omega leaves and psi_0 nodes
    are excluded."""
    if cols[i][2] != 0 or cols[i][1] < 1: return False
    # A digit's *entire* argument is an OT embedding. A z0 column inside
    # that subtree can have another positive z0 column as its parent.
    p = par[i]
    while p is not None:
        gp = par[p]
        if gp is not None and cols[p][2] == 1 and cols[gp][2] == 1:
            return False
        p = gp
    return True

def _relative(cols, par, i):
    """Does this column's row-1 entry track the unit level (so that embedding the matrix
    one level deeper raises it), rather than name an absolute level?"""
    return cols[i][2] == 1 or _is_level(cols, par, i)

def M_Omega(v):
    """M(Omega_v): insert B's tail below every level column of M(v) and drop a trailing
    level column."""
    if not v:
        return M(ONE)
    cols = M(v)
    par, kids = _forest(cols)
    lev = {i for i in range(len(cols)) if _is_level(cols, par, i)}
    drop = len(cols) - 1 if (len(cols) - 1) in lev else None
    out = []
    def dfs(i, d):
        if i == drop: return
        out.append((d, cols[i][1], cols[i][2]))
        if i in lev or i == 0:                       # the root anchor also takes a B
            y0 = cols[i][1]
            for k, (dy, z) in enumerate(((1, 1), (1, 1), (1, 0))):
                out.append((d + 1 + k, y0 + dy, z))
        for c in kids[i]: dfs(c, d + 1)
    dfs(0, 0)
    return out

def M_Omega_fin(v):
    """The closed form for finite v (agrees with M_Omega): B ++ L(B) ++ ... ++ L^{v-1}(B)."""
    if v == 0:
        return M(ONE)
    out = []
    for k in range(v): out += lift(BASE_B, k)
    return out

# ---- Validation ----
def mat(s):
    cs = [tuple(int(v) for v in x.split(',')) for x in re.findall(r'\((\d+(?:,\d+)*)\)', s)]
    return [c + (0,) * (3 - len(c)) for c in cs]

def rows():
    tsv = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'omega_alpha_rows.tsv')
    with open(tsv, encoding='utf-8') as source:
        for line in source:
            p = line.rstrip('\n').split('\t')
            if p[0] != 'row': yield p

def group(alpha):
    return ('Omega_v arithmetic' if 'W_' in alpha else
            'Omega_1 arithmetic' if 'W' in alpha else 'alpha < Omega_1')

BMS = os.environ.get('BMS', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'bms'))

def run_standard(built):
    """Second opinion from yaBMS: every matrix the builder writes has to be a standard
    form. Skipped when the bms binary is not built."""
    import subprocess
    if not os.path.exists(BMS): return
    ok = ng = 0; bad = []; nonstandard = []
    for row, alpha, agrees, cols in built:
        m = ''.join('(%d,%d,%d)' % c for c in cols)
        v = subprocess.run([BMS, '-s', m], capture_output=True, text=True).stdout.strip()
        if v == '1': ok += 1
        else:
            ng += 1
            if not agrees and len(bad) < 6: bad.append((row, alpha))
    print('yaBMS standard check: %d standard / %d not (of the built matrices)' % (ok, ng))
    for r, a in bad:
        print(' non-standard row %s a=%s' % (r, a))
    for p in rows():
        v = subprocess.run([BMS, '-s', p[3]], capture_output=True, text=True).stdout.strip()
        if v == '0': nonstandard.append(p[0])
    print('yaBMS non-standard sheet matrices: %d' % len(nonstandard))

def run_check():
    from collections import Counter
    ok = Counter(); ng = Counter(); skip = Counter(); uns = Counter()
    bad = []; built = []
    for p in rows():
        g = group(p[1])
        try:
            a = parse(p[1])
        except RecursionError:
            a = None
        if a in (None, ZERO): skip[g] += 1; continue
        try:
            got = M(a)
        except (Unsupported, RecursionError):
            uns[g] += 1; continue
        built.append((p[0], p[1], got == mat(p[3]), got))
        if got == mat(p[3]): ok[g] += 1
        else:
            ng[g] += 1
            if len(bad) < 8: bad.append((p[0], p[1], mat(p[3]), got))
    for g in ('alpha < Omega_1', 'Omega_1 arithmetic', 'Omega_v arithmetic'):
        print('%-20s %4d match / %3d mismatch / %3d unsupported / %3d unparsed'
              % (g, ok[g], ng[g], uns[g], skip[g]))
    print('%-20s %4d match / %3d mismatch / %3d unsupported / %3d unparsed'
          % ('total', sum(ok.values()), sum(ng.values()), sum(uns.values()),
             sum(skip.values())))
    for r, t, w, g in bad:
        print(' row %s a=%s' % (r, t))
        print('   sheet:', ''.join('(%d,%d,%d)' % c for c in w))
        print('   built:', ''.join('(%d,%d,%d)' % c for c in g))
    for v in range(1, 7):                       # finite v agrees with the closed form
        assert M_Omega(nat(v)) == M_Omega_fin(v), v
    run_order(built)
    run_standard(built)
    return sum(ng.values())

def run_order(built):
    """The sheet lists its rows in increasing order, so the rows the builder reproduces
    have to come out increasing under its own ordinal comparison."""
    good = [(int(r), a, parse(a)) for r, a, agrees, _ in built if agrees]
    bad = [(x, y) for x, y in zip(good, good[1:]) if cmp_ord(x[2], y[2]) >= 0]
    print('sheet row order: %d matching rows, %d order violations' % (len(good), len(bad)))
    for x, y in bad[:4]:
        print(' row %d %s >= row %d %s' % (x[0], x[1], y[0], y[1]))

USAGE = """\
usage: python3 probe_eps_range.py [alpha] [n]

  alpha  the notation of build_omega_alpha.py (w / digits / + * ^ / parentheses) plus the
         atoms W_v = Omega_v and psi_v(X). Example: 'psi_0(W)^psi_0(W)+w^2', 'W_2+W*w'
         Sugar: p( and p_v( may be written for psi( and psi_v( .
  n      optional; also print the expansion psi_0(W_alpha)[n].
  (none) validation mode (check against the sheet).
"""

if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] in ('-h', '--help'):
        print(USAGE)
    elif len(sys.argv) > 1:
        cols = Many(sys.argv[1])
        if cols is None:
            print('parse error; run --help for the accepted notation.'); sys.exit(1)
        head = 'psi_0(W_{%s})' % sys.argv[1]
        print('%s = %s' % (head, ''.join('(%d,%d,%d)' % c for c in cols)))
        if len(sys.argv) > 2:
            n = int(sys.argv[2])
            print('%s[%d] = %s' % (head, n, ''.join('(%d,%d,%d)' % tuple(c)
                                                    for c in expand(cols, n))))
    else:
        run_check()
