"""Check the example instances quoted in the README (class, values)."""
from common import *
import subprocess
def std(M): return subprocess.run([os.path.expanduser('~/code/yaBMS/c/bms'), '-s', mstr(M)], capture_output=True, text=True).stdout.strip()
def parse(s): return [tuple(int(a) for a in c.split(',')) for c in s.strip('()').split(')(')]
EXS = [('(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)', (0, 1, 4)),
       ('(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(1,1,1)(2,1,1)(3,0,0)', (0, 4, 7)),
       ('(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(1,1,1)(2,1,1)(3,0,0)(1,0,0)', (0, 4, 7)),
       ('(0,0,0)(1,1,1)(2,1,1)(3,0,0)(2,1,0)(1,1,1)(2,1,1)(3,0,0)', (0, 1, 5))]
for s, (p, u, w) in EXS:
    M = parse(s); C = Ctx(M)
    inst = (p, u, w) in list(pairs3(C, M))
    infl = C.upg(w - 1) == w and C.e.topped(u)
    cl = 'inflation' if infl else ('R2' if C.upg(w - 1) == w else 'R1')
    print(s, (p, u, w), 'std', std(M), 'U3 instance', inst, 'class', cl,
          'v(w)', ts(C.v(w)), 'v(u)', ts(C.v(u)), 'v(w)<=v(u)', le(C.v(w), C.v(u)), 'equal', C.v(w) == C.v(u))
