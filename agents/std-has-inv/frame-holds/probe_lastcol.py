"""frame-holds: the fields on N = S ++ [x], S a standard matrix and x ANY column that keeps the structural fields.

The fields of HFrameV3 speak of the last column. For each seed matrix M of a set and S = M or S = M without its
last column, every column x such that S ++ [x] is below SRO and has the structural fields (SInv, SInvX) is tried;
the non-standard N = S ++ [x] are classified as in probe_struct.py (CARRY_OK / GOOD3 carry_bad / good3_bad) and
the fields are measured on them (probe_fields.measure).

usage: nice -n 15 python3 probe_lastcol.py OUT.json CAP MAXLEN NPROC SETFILE...
"""
import sys, os, json, collections, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import probe_struct as PS
import audit as A
import probe_inv3_prefix as P
import probe_fields as F

SRO = PS.SRO

def exts(S):
    out = []
    last = S[-1]
    m1 = max(c[1] for c in S) + 1
    for e0 in range(0, last[0] + 2):
        for e1 in range(0, m1 + 1):
            for e2 in (0, 1):
                N = S + [(e0, e1, e2)]
                if N < SRO and PS.struct_ok(N): out.append(N)
    return out

def work(batch):
    cnt = collections.Counter(); ex = {}
    for M in batch:
        M = [tuple(c) for c in M]
        for S in (M, M[:-1]):
            if len(S) < 2: continue
            for N in exts(S):
                cnt['ext'] += 1
                if P.std(N): cnt['ext standard'] += 1; continue
                c, e = PS.classify(N)
                for k, v in c.items():
                    if k != 'struct_ok': cnt[k] += v
                for k, v in e.items():
                    if k not in ex or v[0] < ex[k][0]: ex[k] = v
    return cnt, ex

if __name__ == '__main__':
    from multiprocessing import Pool
    out = sys.argv[1]; cap = int(sys.argv[2]); maxlen = int(sys.argv[3]); npr = int(sys.argv[4])
    res = {}
    if os.path.exists(out): res = json.load(open(out))
    for f in sys.argv[5:]:
        key = '%s@%d,len<=%d' % (os.path.basename(f), cap, maxlen)
        if key in res: continue
        t0 = time.time()
        mats = [m for m in A.load(f) if 3 <= len(m) <= maxlen]
        random.seed(11)
        if cap and len(mats) > cap: mats = random.sample(mats, cap)
        cnt = collections.Counter(); ex = {}
        with Pool(npr) as pool:
            for c, e in pool.imap_unordered(work, (mats[i:i + 20] for i in range(0, len(mats), 20))):
                cnt.update(c)
                for k, v in e.items():
                    if k not in ex or v[0] < ex[k][0]: ex[k] = v
        res[key] = {'set': f, 'seeds': len(mats), 'sec': round(time.time() - t0), 'cnt': dict(sorted(cnt.items())), 'ex': ex}
        json.dump(res, open(out, 'w'), indent=1)
        print(key, 'seeds', len(mats), 'sec', round(time.time() - t0), flush=True)
        for k, v in sorted(cnt.items()): print('   ', v, k)
        for k, v in sorted(ex.items()): print('   EX', k, v)
