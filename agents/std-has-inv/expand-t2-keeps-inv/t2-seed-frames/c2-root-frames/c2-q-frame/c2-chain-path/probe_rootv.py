"""c2-chain-path (2026-12-11): the root step of case C2 against RootHiSame.  For every C2 matrix (as probe_c2res.c2,
below SRO) with an earlier counted child of r: d = the last earlier counted child, c0 = the last counted child.  Counted:
whether c0 is topped, whether the premise of RootHiSame holds (CL(c0) nonempty, the last summand of arg(c0) a single
term >= Omega_{v(c0)+1}), v(d) against v(c0), and where the last child of the last bump child of d upgrades to
(c0 / between d and c0 / after c0 / no upgrade / no such child).  In case C1 (c1-arg-chain) v(d) > v(c0) comes from the
last child of the bump child of d upgrading to the next child of r.
usage: nice -n 15 python3 probe_rootv.py file.json [...]"""
import sys, os, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools']:
    sys.path.insert(0, p)
from probe_inv3_prefix import Ctx, Z, lt
from probe_inv2 import SRO
SROT = [tuple(c) for c in SRO]


def mstr(M): return ''.join('(%d,%d,%d)' % t for t in M)


def high(t, s):
    om = (app(s, (Z, Z, Z)), Z, Z)
    return not lt((t[0], t[1], Z), om)


def app(a, y): return y if not a else (a[0], a[1], app(a[2], y))


def lastsum(t):
    while t[2]: t = t[2]
    return t


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SROT: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt, ex
    cl = C.CL(r)
    if not cl or cl[-1] == q or C.upg(x - 1) is None or len(cl) < 2: return cnt, ex
    d, c0 = cl[-2], cl[-1]
    top = bool(c0 in C.e.upgs and C.e.topped(c0))
    y = C.o(c0)[1]
    prem = bool(C.CL(c0)) and y != Z and high(lastsum(y), C.v(c0))
    vd, vc = C.v(d), C.v(c0)
    rel = 'eq' if vd == vc else ('gt' if lt(vc, vd) else 'lt')
    bj = [j for j in C.ch(d) if M[j] == C.e.bump(d)]
    if not bj or not C.ch(bj[-1]): where = 'no such child'
    else:
        k = C.ch(bj[-1])[-1]; u = C.upg(k)
        where = 'no upgrade' if u is None else ('c0' if u == c0 else ('between d and c0' if d < u < c0 else ('after c0' if u > c0 else 'before d')))
    key = 'c0 topped %s; premise %s; v(d) %s v(c0); last child of the last bump child of d upgrades to %s' % (top, prem, rel, where)
    cnt[key] += 1
    if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), 'r', r, 'd', d, 'c0', c0, 'q', q)
    return cnt, ex


if __name__ == '__main__':
    mats = []
    for f in sys.argv[1:]:
        mats += json.load(open(f))
    print('matrices', len(mats), flush=True)
    tot = collections.Counter(); exs = {}
    for M in mats:
        c, e = measure(M)
        tot.update(c)
        for k, v in e.items():
            if k not in exs or v[0] < exs[k][0]: exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k in sorted(exs): print('EX', k, exs[k])
