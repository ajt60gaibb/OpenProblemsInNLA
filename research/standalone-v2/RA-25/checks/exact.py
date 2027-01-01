# Nima Sahraneshinsamani
import sympy as s
import itertools as it
from random import Random
r=Random(25)
for n in [4,6,8]:
 # interleaved rows (even), columns (odd), path, extra chords and collisions
 pairs=[(i,j) for i in range(n) for j in range(i+1,n) if (j-i)%2]
 E=[p for p in pairs if p[1]-p[0]==1 or (p[1]-p[0]==3 and p[0]%3==1)]
 outside=[p for p in pairs if p not in E];t=5
 g=[s.Matrix([r.randrange(-4,5) for _ in range(t)]) for i in range(n)]
 def reverse(g):
  F=[s.zeros(len(E),t) for i in g]
  for i in reversed(range(n)):
   J=[j for a,j in E if a==i]
   if not J:continue
   G=s.Matrix.hstack(*[g[j] for j in J])
   Y=s.Matrix.hstack(*[s.eye(len(E))[:,E.index((i,j))]-F[j]*g[i] for j in J])
   F[i]=Y*(G.T*G).inv()*G.T
   assert F[i]*G==Y
  return s.Matrix.hstack(*[F[i]*g[j]+F[j]*g[i] for i,j in pairs])
 M=reverse(g)
 assert M[:,[pairs.index(e) for e in E]]==s.eye(len(E))
 for i,j in outside:
  v=s.zeros(len(E),1)
  def path(a,b,x):
   J=[d for c,d in E if c==a]
   if not J:return
   G=s.Matrix.hstack(*[g[d] for d in J]);h=(G.T*G).inv()*G.T*g[b]*x
   for d,y in zip(J,h):
    v[E.index((a,d))]+=y
    path(d,a,-y)
  path(i,j,1);path(j,i,1)
  assert M[:,pairs.index((i,j))]==v
 signs=[(-1)**(j//2) for j in range(n)]
 def flip(edges):return s.diag(*[signs[i]*signs[j] for i,j in edges])
 assert reverse([a*b for a,b in zip(g,signs)])==flip(E)*M*flip(pairs)
 H=s.Matrix([[sum(u[i]*u[j] for i,j in [p]) for p in outside] for u in it.product([-1,1],repeat=n)])
 assert H.T*H==2**n*s.eye(len(outside))
 print(n,E,'off',len(outside),'path signs exact recovery parity OK')
for d in [1,2,4,8,16]:
 t=64*d*d+16
 k=t-d+1
 assert 105/((k-2)*(k-4)*(k-6)*(k-8))<=4096/t**4
 assert 8*d*d<=t/2
