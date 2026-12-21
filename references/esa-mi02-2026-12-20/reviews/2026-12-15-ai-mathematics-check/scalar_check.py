"""Exact algebra behind Lemma 4 and numerical checks of every scalar bound."""
import json
from pathlib import Path

import mpmath as mp
import sympy as s

OUT=Path(__file__).resolve().parent
mp.mp.dps=90
x,rho,u,b=s.symbols('x rho u b',positive=True)
d=x*x/(1+x)
a=d
# These factorizations are exact; the report supplies their sign hypotheses.
identities={
    'radical_square':s.factor(d*(d+4)-(x*(x+2)/(1+x))**2),
    'derivative_matching':s.factor((1+d+x*(x+2)/(1+x))/(1-2*d)-(1+x)/(1-x)),
    'phi_primitive_derivative':s.factor(s.diff(-x-s.Rational(3,2)*s.log(1-x)-s.Rational(1,2)*s.log(1+x),x)
                                          -(1+x)/(1-x)*s.diff(d,x)),
    'one_minus_2a':s.factor(1-2*a),
    'chord_bound_at_bmax':s.factor((1+x/(1+x))/2*(1/(1-2*a)+1/(1-2*x/(1+x)))-(1+x)/(1-x)),
    'v_le_2sqrtb_squared_difference':s.factor(4*b-b*(b+4)/(1+b)**2),
    'v_squared_identity':s.factor(b*(b+4)/(1+b)**2-(1-(1-2*b)/(1+b)**2)),
    'v_squared_derivative':s.factor(s.diff(b*(b+4)/(1+b)**2,b)),
    'lowrho_sqrt_bound':s.factor((1+u)**2-4*u),
    'highrho_rhs_at_threshold':s.factor(rho+(1-rho*rho)/(2+rho)/(1-1/(2+rho))-1),
    'highrho_v_bound':s.factor((b*(b+4)/(1+b)**2).subs(b,rho*rho/(2+2*rho))/rho**2),
    'highrho_polynomial':s.factor((rho*rho+2*rho+2)**2-(rho*rho+8*rho+8)),
    'polynomial_at_2over3':s.factor((rho**4+4*rho**3+7*rho**2-4).subs(rho,s.Rational(2,3))),
    'polynomial_derivative':s.factor(s.diff(rho**4+4*rho**3+7*rho**2-4,rho)),
    'v_bound_rearrangement':s.factor((rho*(1+rho)*(1-x)/(rho-x)-1)
                                     -(rho+(1-rho*rho)*(x/rho)/(1-x/rho))),
    'omega_minus_2x_derivative':s.factor(s.diff(s.log((1+x)/(1-x))-2*x,x)),
}
print('EXACT SYMBOLIC IDENTITIES / FACTORIZATIONS')
for k,v in identities.items():print(k,'=',v)


def f(z):return z/(1+z)
def dd(z):return z*z/(1+z)
def pp(v):return (1+v+mp.sqrt(v*(v+4)))/(1-2*v)
def phi(v):
    z=(v+mp.sqrt(v*(v+4)))/2
    return -z-mp.mpf(3)/2*mp.log1p(-z)-mp.mpf(1)/2*mp.log1p(z)
def om(z):return mp.log1p(z)-mp.log1p(-z)
def be(z):return z*(1+z)/2
stats={}
def rec(name,violation,case):
    violation=mp.mpf(violation)
    if name not in stats:stats[name]={'count':0,'max_signed_violation':mp.ninf,'case':None}
    stats[name]['count']+=1
    if violation>stats[name]['max_signed_violation']:
        stats[name]['max_signed_violation']=violation
        stats[name]['case']=[str(z) for z in case]

grid=[mp.mpf(0),mp.mpf('1e-40'),mp.mpf('1e-12'),mp.mpf('0.01'),mp.mpf('.25'),
      mp.mpf('.5'),mp.mpf(2)/3,mp.mpf('.8'),mp.mpf('.99'),1-mp.mpf('1e-12'),1-mp.mpf('1e-40')]
for rr in grid:
    for xx in grid:
        F=phi(rr*f(xx))-phi(dd(xx))
        rec('F_plus',F-be(rr)*(om(rr)-om(xx)),[rr,xx])
        rec('F_minus',F-be(rr)*om(xx),[rr,xx])
        for ss in grid:
            integrand=f(xx)*pp(ss*f(xx))
            target=ss/(1-ss)
            rec('oriented_integrand',(integrand-target if ss>=xx else target-integrand)/max(1,abs(integrand),abs(target)),[rr,xx,ss])
        if 0<xx<rr:
            aa,bb=dd(xx),rr*f(xx)
            vv=mp.sqrt(bb*(bb+4))/(1+bb)
            chord=(bb-aa)*(1+bb)*(1+vv)/2*(1/(1-2*aa)+1/(1-2*bb))
            simplified=xx*(rr-xx)/(1-xx)*(1+vv)
            rec('integral_to_numerator_chord',F-chord,[rr,xx])
            rec('chord_simplification',chord-simplified,[rr,xx])
            rec('v_bound',vv-(rr+(1-rr*rr)*(xx/rr)/(1-xx/rr)),[rr,xx])
            rec('rearranged_v_bound',(rr-xx)*(1+vv)-rr*(1+rr)*(1-xx),[rr,xx])
            rec('final_scalar_chain',simplified-xx*rr*(1+rr),[rr,xx])
        rec('omega_ge_2x',2*xx-om(xx),[rr,xx])
        rec('phi_derivative_match',abs(pp(dd(xx))-(1+xx)/(1-xx))/max(1,(1+xx)/(1-xx)),[rr,xx])
for rr in grid[1:]:
    for uu in grid[1:]:
        if uu>=1:continue
        bb=rr*rr*uu/(1+rr*uu)
        vv=mp.sqrt(bb*(bb+4))/(1+bb)
        rec('v_bound_u_parameter',vv-rr-(1-rr*rr)*uu/(1-uu),[rr,uu])
        if rr<=mp.mpf(2)/3:
            rec('lowrho_v_to_2sqrtb',vv-2*mp.sqrt(bb),[rr,uu])
            rec('lowrho_2sqrtb_to_2rho_sqrtu',2*mp.sqrt(bb)-2*rr*mp.sqrt(uu),[rr,uu])
            if uu<=mp.mpf(1)/4:
                rec('lowrho_smallu',2*rr*mp.sqrt(uu)-rr,[rr,uu])
            else:
                rec('lowrho_sqrt_to_1plusu',2*mp.sqrt(uu)-1-uu,[rr,uu])
                rec('lowrho_rho_1minusu',rr*(1-uu)-mp.mpf(1)/2,[rr,uu])
                rec('lowrho_half_le_1minusrho2',mp.mpf(1)/2-(1-rr*rr),[rr,uu])
        else:
            if uu>=1/(2+rr):
                rec('highrho_largeu_rhs_ge_1',1-rr-(1-rr*rr)*uu/(1-uu),[rr,uu])
                rec('highrho_v_le_1',vv-1,[rr,uu])
            else:
                rec('highrho_smallu_b',bb-rr*rr/(2+2*rr),[rr,uu])
                rational=(rr*rr+8*rr+8)/(rr*rr+2*rr+2)**2
                rec('highrho_v_squared',vv*vv/(rr*rr)-rational,[rr,uu])
                rec('highrho_polynomial_positive',rational-1,[rr,uu])

# Check the positive generalized-power series against independent quadrature.
for vv in [mp.mpf('1e-30'),mp.mpf('.01'),mp.mpf('.2'),mp.mpf('.4'),mp.mpf('.49')]:
    total=mp.mpf(0)
    partial=mp.mpf(0)
    for m in range(4000):
        partial+=mp.binomial(mp.mpf('.5'),m)/8**m
        rec('series_positive_partial_sum',-partial,[vv,m])
        rational=(vv if m==0 else 3*2**(m-1)*vv**(m+1)/(m+1))
        total+=rational+2*2**m*partial*vv**(mp.mpf(m)+mp.mpf('1.5'))/(mp.mpf(m)+mp.mpf('1.5'))
    quad=mp.quad(lambda z:2*vv*z*pp(vv*z*z),[0,1])
    rec('series_vs_phi',abs(total-phi(vv)),[vv])
    rec('quadrature_vs_phi',abs(quad-phi(vv)),[vv])
output={'precision_digits':mp.mp.dps,'symbolic':{k:str(v) for k,v in identities.items()},
        'grid':[str(z) for z in grid],
        'checks':{k:{**v,'max_signed_violation':str(v['max_signed_violation'])} for k,v in stats.items()},
        'status':'Exact algebra plus written sign analysis; numerical values are supporting evidence.'}
(OUT/'scalar-results.json').write_text(json.dumps(output,indent=2)+'\n')
print('\nHIGH-PRECISION SCALAR CHECKS')
for k,v in stats.items():print(k,v['count'],mp.nstr(v['max_signed_violation'],12),'case',v['case'])
