"""Print the changed calls in (r, q) of a C2 frame (N = M[2] against M) with the values."""
import sys
from c2lib import *
M = parse(sys.argv[1]); fr = c2frame(M); C = fr['C']; r, q, c0 = fr['r'], fr['q'], fr['c0']
print({k: v for k, v in fr.items() if k != 'C'})
N = [tuple(c) for c in trio.expand([list(c) for c in M], 2)]; CN = Ctx(N)
for i in range(r, q + 1):
    ch = []
    if CN.o(i) != C.o(i): ch.append('o: %s -> %s' % (Y.tstr(C.o(i)), Y.tstr(CN.o(i))))
    if CN.v(i) != C.v(i): ch.append('v: %s -> %s' % (Y.tstr(C.v(i)), Y.tstr(CN.v(i))))
    print(i, M[i], 'par0', C.e.par(0, i), 'upg', C.upg(i), 'CL', C.CL(i), '|', ' ; '.join(ch))
