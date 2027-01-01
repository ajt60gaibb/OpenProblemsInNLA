# Nima Sahraneshinsamani
import sympy as s
from random import Random
r=Random(47)
def mat(a,b):return s.Matrix(a,b,lambda i,j:r.randrange(-4,5))
for sizes in [(1,1),(2,1,2),(2,2,2,2),(1,3,1,2,3)]:
 n=sum(sizes); I=s.eye(n)
 labels=sum(([j]*a for j,a in enumerate(sizes)),[])
 def upper(M):return s.Matrix(n,n,lambda i,j:M[i,j] if labels[i]<labels[j] else 0)
 for dup in [False,True]:
  Q=mat(n+2,n)
  if dup:Q[:,n-1]=Q[:,0]
  G=Q.T*Q;U=upper(G);D=G-I-U-U.T
  R=upper(mat(n,n))+s.diag(*[mat(a,a) for a in sizes])
  E=mat(n+2,n);X=Q*R-E;H=upper(mat(n,n)).T
  B=I+U.T+H
  assert B+B.T==I+G-D+H+H.T
  K=upper(B*R-Q.T*X)
  assert U*R==upper((H-D)*R+Q.T*E)-K
  assert upper(U*R)==U*R
  print(sizes,dup,'identity OK')
for m in [2,3,8,15]:
 v=mat(m,1);H=s.eye(m)-2*v*v.T/v.dot(v)
 assert H.T*H==s.eye(m)
# polynomial slack for e <= 10^-6, n<=N, p=10^5 N^3
for N in [3,5,10,100,10000]:
 p=10**5*N**3; u=s.Rational(1,10**6*p*N**3);e=p*u
 assert 800*N*N*u<e/2 and 4*e*N<1
 assert 2*e*N+2*e*N*(2*N+1)<s.Rational(1,4)
 assert 300*e*N**3<s.Rational(1,2)
print('constants OK')
