#!/usr/bin/env python3
"""Exact arithmetic supporting specific displayed calculations in details.md."""
import sympy as S
x,g,d,u,z=S.symbols('x g d u z')
print('SymPy',S.__version__,'exact rational arithmetic; no randomness')
print('H0 polynomial at 11/20:',S.factor(((x-1)*(x**3-2*x**2-x+1)).subs(x,S.Rational(11,20))))
print('H1 polynomial at 13/50:',S.factor((x**4-3*x**3+4*x-1).subs(x,S.Rational(13,50))))
print('mixed negative test quadratic discriminant:',3875**2-4*1250*3300)
F=250-967*g+655*g**2+710*g**3-250*g**5
q=S.Rational(9,20)
print('mixed F tangent:',S.expand(F.subs(g,q)+S.diff(F,g).subs(g,q)*(g-q)))
print('last negative quadratic discriminant:',15332**2-4*20543*3806)
print('sqrt3 rational comparison:',S.Rational(26,15)**2-3)
print('sqrt21 rational comparison:',S.Rational(55,12)**2-21)
print('three-type cubic at 9/4:',(x**3-2*x**2-x+1).subs(x,S.Rational(9,4)))
print('vertex coefficient gap:',S.factor(S.Rational(2,3)/(1+2*x/3)-(S.Rational(5,8)-x/4)))
print('exceptional r function at 11/8:',S.factor(((2+3*x)/(1+x-x*x)-1/(x-1)).subs(x,S.Rational(11,8))))
print('exceptional numerator at 11/8:',(26*x*x-12*x-33).subs(x,S.Rational(11,8)))
print('moment contradiction at 17/20:',S.factor((1/(1-x)-S.Rational(6,5)-2*(S.Rational(43,20)*x+S.Rational(6,5)*x*x)).subs(x,S.Rational(17,20))))
print('k2 A lower:',S.Rational(1,4)+S.Rational(1,4)*(S.Rational(25,9)+4*S.Rational(16,25)))
print('k3 A lower:',S.Rational(1,4)+S.Rational(9,16)*(S.Rational(81,25)+4*S.Rational(4,9)))
print('k3 final lambda bound:',(1+S.Rational(7,30)*S.Rational(5,3))*(1-S.Rational(23,30)**2))

def identity(name,expr):
    result=S.factor(expr)
    assert result==0,(name,result)
    print('exact identity:',name,'residual:',result)

a,b,v,T,w1,w2=S.symbols('a b v T w1 w2')
A=a+b;B=a*b
N=lambda w:u+v+(u*a+v*b-u*v)*w-u*v*A*w*w-u*v*B*w**3
bracket=a*a*u+b*b*v-u*v*(A+A*A*(w1+w2)+A*B*(w1+w2)**2+B*B*w1*w2*(w1+w2))
identity('general H cross difference',N(w2)*(A+B*w1)-N(w1)*(A+B*w2)-(w2-w1)*bracket)
be,p,n,L,G=S.symbols('beta p n L G')
c=4-be
chi=lambda y:be*y*y+(be*p-n)*y-p*(n-p)
disc=4*n*n/c-be*c*(p-n/c)**2
identity('chi sum of squares',2*(chi(L)+chi(-1))-be*((L+1)**2+(L-1+p-n/be)**2)+disc/be)
et,r,m=S.symbols('eta r m')
e=S.symbols('e')
gval=(1-e)/(1+e*(m-1)*(1-e))
identity('missing-loop reciprocal',1/((1+e*r)*gval)-1-e/(1+e*r)*(m-r+e/(1-e)))
identity('small-component sharpening',(T-b)*(b+S.Symbol('q'))+(b-S.Symbol('q'))*(b+2*S.Symbol('q')-T)-2*S.Symbol('q')*(T-S.Symbol('q')))
print('rho z0 surplus:',S.Rational(11,20)**2-S.Rational(9,1024)-S.Rational(29,100))
print('rho z1 surplus:',S.Rational(13,50)**2-S.Rational(9,1024)-S.Rational(29,500))
for zz in [0,1]:
    H=S.Matrix([[1,1,0,1],[1,1,0,0],[0,0,1,zz],[1,0,zz,0]])
    K=x*S.eye(4)+H
    cofactor=S.factor((S.ones(1,4)*K.adjugate()*S.ones(4,1))[0])
    print('mixed compression summed cofactor z=',zz,':',cofactor)
    identity(f'mixed H determinant reduction z={zz}',(x*S.eye(4)-H).det()-(x*x*(x-1)*(x-2)-(x-1)**2-zz*zz*x*(x-2)))
print('All expanded-review arithmetic checks completed.')
