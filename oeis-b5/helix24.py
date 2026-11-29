# Which of the 24 orderings of the start tetrahedron gives the helix that asymptotically maximizes x, then y?
from fractions import Fraction as F
from itertools import permutations
def sub(a,b): return [x-y for x,y in zip(a,b)]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]
def refl(p,a,b,c):
    n=cross(sub(b,a),sub(c,a)); t=F(2)*dot(sub(p,a),n)/dot(n,n); return [x-t*y for x,y in zip(p,n)]
P=[[-1,-1,-1],[-1,1,1],[1,-1,1],[1,1,-1]]
res=[]
for perm in permutations(range(4)):
    v=[[F(c) for c in P[i]] for i in perm]
    for n in range(4,61): v.append(refl(v[n-4],v[n-3],v[n-2],v[n-1]))
    res.append(((v[60][0],v[60][1]),perm))
res.sort(reverse=True)
print("best (x,y) at n=60:", [ (float(a),float(b)) for (a,b),_ in res[:3]])
print("best ordering:",res[0][1], "data ordering is (0,1,2,3)")
print("unique best:", res[0][0]!=res[1][0])
