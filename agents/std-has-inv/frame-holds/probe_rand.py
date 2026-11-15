"""frame-holds: the frame fields on random structurally valid matrices below SRO (standard or not).

A random walk: start from (0,0,0), repeatedly append a column chosen uniformly among the columns that keep the
structural fields (probe_struct.extensions), up to MAXLEN columns. Every matrix of the walk from length MINLEN on
is classified as in probe_struct.py (standard or not; CARRY_OK / GOOD3 carry_bad / good3_bad) and measured.

usage: nice -n 15 python3 probe_rand.py OUT.json WALKS MINLEN MAXLEN NPROC SEED
"""
import sys, os, json, collections, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import probe_struct as PS

def walk(args):
    seed, minlen, maxlen = args
    rnd = random.Random(seed)
    cnt = collections.Counter(); ex = {}
    M = [(0, 0, 0)]
    while len(M) < maxlen:
        E = PS.extensions(M)
        if not E: break
        # prefer deeper columns: weight by row 0 of the new column
        w = [1 + 2 * N[-1][0] + (3 if N[-1][1] else 0) for N in E]
        M = rnd.choices(E, weights=w)[0]
        if len(M) >= minlen:
            c, e = PS.classify(M)
            cnt.update(c)
            cnt['len %d' % len(M)] += 1
            for k, v in e.items():
                if k not in ex or v[0] < ex[k][0]: ex[k] = v
    return cnt, ex

if __name__ == '__main__':
    from multiprocessing import Pool
    out = sys.argv[1]; walks = int(sys.argv[2]); minlen = int(sys.argv[3]); maxlen = int(sys.argv[4])
    npr = int(sys.argv[5]); seed = int(sys.argv[6])
    t0 = time.time(); cnt = collections.Counter(); ex = {}
    with Pool(npr) as pool:
        for c, e in pool.imap_unordered(walk, [(seed * 1000003 + i, minlen, maxlen) for i in range(walks)], chunksize=5):
            cnt.update(c)
            for k, v in e.items():
                if k not in ex or v[0] < ex[k][0]: ex[k] = v
    res = {'walks': walks, 'minlen': minlen, 'maxlen': maxlen, 'seed': seed, 'sec': round(time.time() - t0),
           'cnt': dict(sorted(cnt.items())), 'ex': ex}
    json.dump(res, open(out, 'w'), indent=1)
    print('walks', walks, 'sec', res['sec'])
    for k, v in sorted(cnt.items()): print('   ', v, k)
    for k, v in sorted(ex.items()): print('   EX', k, v)
