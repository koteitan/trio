"""t2-below, case sv: is the index offset m = j - k of SVFs the same for every k, and is X1 itself fs X m? (2026-11-16)
usage: CAP=6000 nice -n 15 python3 probe_svm.py SET.pkl ...      (one process)
For each sv step: m_k = (least j with X_k = fs X j) - k for k = 0..4 (k = 0 is X1 itself).
  const : m_1 = ... = m_4;   base : X1 = fs X m_1 (the case k = 0);   v(x-1) : v_T(x-1) = V + natural, v_M(x-1) = V + omega
"""
import sys, os, json, collections, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/codex')
import inv3v3_inputs_audit_20261101 as B
A = B.A
import ytosk_eval as Y
from probe_inv3_prefix import Z, ONE, succ, fs
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_fields import case_of, mstr
from probe_svfs import natT
from probe_fdsh import sh
OM = (Z, ONE, Z)
def main():
    CAP = int(os.environ.get('CAP', '0'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    sets = [f for f in sets if f.split('/')[-1] in sys.argv[1:]]
    cnt = collections.Counter(); ex = {}
    for f in sets:
        data = A.load(f)
        if CAP and len(data) > CAP:
            random.seed(11); data = random.sample(list(data), CAP)
        for raw in data:
            M = [tuple(c) for c in raw]
            if len(M) < 2 or not M < B.SRO: continue
            x = len(M) - 1
            if M[x][2] != 1: continue
            C = A.ctx(M)
            if not C.ok: continue
            r = C.e.par(2, x); q = C.e.par(0, x)
            if r is None or q is None or case_of(C, M, x, r, q) != 'sv': continue
            CT = A.ctx(M[:x]); V = C.v(r)
            X, Xk = C.o(r)[1], CT.o(r)[1]
            ms = []
            for k in range(0, 5):
                if k: Xk = sh(V, succ(V), Xk)
                js = [j for j in range(0, k + 41) if fs(X, natT(j)) == Xk]
                ms.append(js[0] - k if js else None)
            def note(key, ok):
                cnt[key + (' yes' if ok else ' NO')] += 1
                if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), ms)
            note('const', None not in ms[1:] and len(set(ms[1:])) == 1)
            note('base', ms[0] is not None and ms[0] == ms[1])
            vT, vM = CT.v(x - 1), C.v(x - 1)
            note('v_M(x-1) = V + omega', vM == Y.add(V, OM))
            nat = [m for m in range(1, 12) if vT == Y.add(V, natT(m))]
            note('v_T(x-1) = V + m_1', bool(nat) and nat[0] == ms[1])
        print('# done', f, flush=True)
    for k, v in sorted(cnt.items()): print(v, k)
    for k, v in sorted(ex.items()): print('EX', k, v)
main()
