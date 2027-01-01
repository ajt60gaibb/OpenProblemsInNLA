# Nima Sahraneshinsamani
import sympy as s
x=s.Symbol('x')
for k in [2,3,5]:
 for d in [1,2,3,5]:
  for pts in [list(range(k)), [0,0]+list(range(1,k-1)),[0,1,2,3,100,101]]:
   z=[1+s.Rational(i,101) for i in pts]
   if len(set(z))<k:
    roots=sorted(set(z)); roots+=[roots[0]]*(k-1-len(roots))
    S=s.prod(1-x/r for r in roots)
    H=s.series(1/S,x,0,d).removeO()
    p=s.cancel((1-H*S)/x**d)
    assert s.degree(p,x)<=k-2 and all(p.subs(x,r)==r**-d for r in z)
    continue
   M=s.Matrix([[r**j for j in range(k-1)] for r in z]); b=s.Matrix([r**-d for r in z])
   coeff=(M.T*M).inv()*M.T*b
   v=b-M*coeff
   assert M.T*v==s.zeros(k-1,1)
   nz=[t for t in v if t]
   changes=sum(int(bool(t*u<0)) for t,u in zip(nz,nz[1:]))
   assert changes>=k-1
   print(k,d,len(set(z)),changes,'delta',float(v.norm()/s.sqrt(len(z))))
# independent rational columns with complete loss
for k in [2,4,7]:
 Q=s.Matrix.hstack(*[s.Matrix([3,4*(-1)**i])/5 for i in range(k)])
 R=(Q.T*Q-s.eye(k)).applyfunc(s.expand)
 R=s.Matrix(k,k,lambda i,j:R[i,j] if i<j else 0)
 S=(s.eye(k)+R).inv(); W=s.eye(k)-S; V=Q*S
 assert V.T*V+W.T*W==s.eye(k) and W**k==s.zeros(k)
 print('isometry',k,'rank',Q.rank())
