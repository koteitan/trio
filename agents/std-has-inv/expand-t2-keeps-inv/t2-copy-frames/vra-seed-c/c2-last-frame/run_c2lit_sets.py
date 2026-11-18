"""Run probe_c2lit.measure on the sets of agents/.../v-dom/common.py (SETS), except the big ones (BIG), CAP matrices
of type t = 2 per set (random, seed 11).  usage: CAP=2000 nice -n 15 python3 run_c2lit_sets.py [NPROC]"""
import os, sys, json, random, collections, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'v-dom'))
import probe_c2lit as P
from common import SETS, BIG, load
from multiprocessing import Pool
if __name__ == '__main__':
    cap = int(os.environ.get('CAP', '2000')); tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 2) as pool:
        for f in SETS:
            name = f.split('/')[-1].replace('.pkl', '')
            if name in BIG: continue
            data = [m for m in load(f) if len(m) > 1 and m[-1][2] != 0]
            if cap and len(data) > cap:
                random.seed(11); data = random.sample(list(data), cap)
            for c, e in pool.imap_unordered(P.measure, data, chunksize=50):
                tot.update(c)
                for k, v in e.items(): P.keep(best, k, v)
            print(name, len(data), tot['C2 matrices'], flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(best.items()): print('EX', k, v)
