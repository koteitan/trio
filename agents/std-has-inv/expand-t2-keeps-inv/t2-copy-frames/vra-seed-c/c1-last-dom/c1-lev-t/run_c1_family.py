"""c1-lev-t (2026-11-20): run ../probe_c1.py's measure (C1Lit, C1LevT field levNT, n = 2, 3) over a whole family pkl.
usage: nice -n 15 python3 run_c1_family.py FAMILY.pkl NPROC"""
import sys, pickle, collections, json
sys.path.insert(0, '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t2-keeps-inv/t2-copy-frames/vra-seed-c/c1-last-dom')
import probe_c1
from multiprocessing import Pool
def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = probe_c1.measure(M); tot.update(c)
        for k, v in e.items():
            if k not in exs or len(v['matrix']) < len(exs[k]['matrix']): exs[k] = v
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2])) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 500] for i in range(0, len(data), 500)]):
            tot.update(c)
            for k, v in e.items():
                if k not in best or len(v['matrix']) < len(best[k]['matrix']): best[k] = v
    print('matrices', len(data))
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
    for k, v in sorted(best.items()): print('EX', k, json.dumps(v, default=str)[:600])
    print('exit=0')
