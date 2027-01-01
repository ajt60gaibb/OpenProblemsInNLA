# Nima Sahraneshinsamani
import sympy as s
x,y=s.symbols('x y')
for k in (2,3,5,7):
 roots=[1+s.Rational(i,k) for i in range(k)]
 base=s.prod(1-x/r for r in roots)
 f=P=lower=err=0
 for a,t,p in [(2,0,1),(3,s.Rational(1,5),2),(1,1000,4)]:
  c=1+t
  rt=[(r+t)/c for r in roots]
  S=s.prod(1-y/r for r in rt)
  scale=1/base.subs(x,-t)
  Sx=S.subs(y,(x+t)/c)
  assert s.cancel(Sx-scale*base)==0
  H=s.invert(s.Poly(S,y),s.Poly(y**p,y)).as_expr()
  Hx=H.subs(y,(x+t)/c)
  f+=a/(x+t)**p
  P+=a*s.cancel((1-Hx*Sx)/(x+t)**p)
  err+=scale*a*Hx/(x+t)**p
  lower+=scale*a*c**(-s.Integer(p))*s.binomial(k+p-1,p-1)/2**p
 assert s.degree(P,x)<=k-1 and s.cancel(f-P-base*err)==0
 assert all(err.subs(x,r)>=lower for r in roots+[2])
 print(k,'exact common root interpolation and endpoint bound OK')
