from certify import *
p=s.Symbol('p')
def f(i,j):
    return braid(p,p,i,j)
r=(1+a)/3
d=p/20
A=a-Q(6,7)*(a+2*a*a)*d
B=a+(1-2*a)*d-Q(2,7)*(a+2*a*a)*d
dd=(1-2*a)/1000
E0=s.cancel((f(a,a)-f(A,B)-d*(1-p)**2*(4*a**2+4*a-1)**2/2)/p**2)
E1=s.cancel((f(a,r)-f(a,r-dd))/dd)
E2=s.cancel((f(0,b)-f(b/10,b))/b)
def bern(F,v,n,u,i):
    return sum(s.binomial(i,j)/s.binomial(n,j)*F.coeff(v,j)*u**j for j in range(i+1))

def show(t):
    return str(t).replace('**','^')
def cert(E,v,m,n,g,h,minval):
    assert s.degree(E,v)<=m and s.degree(E,p)<=n
    terms=[]
    low=None
    for k in range(n+1):
        for i in range(m+1):
            r=bern(bern(E,p,n,h,k).expand(),v,m,g,i)
            low=min(low,r) if low else r
            assert r>minval
            weight=(r-minval)*s.binomial(n,k)*s.binomial(m,i)
            terms.append(f'{weight}*({show(v/g)})^{i}*({show(1-v/g)})^{m-i}*({show(p/h)})^{k}*({show(1-p/h)})^{n-k}')
    print('degree',m,n,'minimum',low)
    return str(minval)+'+\n      '+'+\n      '.join(terms)
def save(name,source):
    data='''import Families
set_option autoImplicit false
set_option maxHeartbeats 36000000
namespace LimitPath
noncomputable section
variable {a b p : ℝ}
'''+source+'''
end
end LimitPath
'''
    path=root/(name+'.lean')
    if '--write' in sys.argv: path.write_text(data,encoding='utf8')
    else: assert path.read_text(encoding='utf8')==data

def prove(t):
    return f'''  apply sub_pos.mp
  have z : 0<({t}) :=by positivity
  convert z using 1
  unfold braidC symS symT symU lineS lineU pairSum charge part gain
  ring
'''
dg=cert(E0,a,6,3,Q(1,2),1,Q(1,100))
save('Diagonal',f'''
theorem diagonal_loss (ha : 0≤a) (ht : a≤1/2) (hp : 0<p) (hq : p≤1) :
    braidC p p (a-6/7*(a+2*a^2)*(p/20)) (a+(1-2*a)*(p/20)-2/7*(a+2*a^2)*(p/20)) < braidC p p a a := by
  have w : 0≤1-2*a:=by linarith
  have t : 0≤1-p:=by linarith
{prove('p/20*(1-p)^2*(4*a^2+4*a-1)^2/2+p^2*('+dg+')')}
#print axioms diagonal_loss''')
sp=cert(E1,a,3,2,Q(1,2),Q(1,2),Q(1,1000))
ep=cert(E2,b,2,2,Q(1,3),Q(1,2),Q(1,25))
save('Faces',f'''
theorem spacing_loss (ha : 0≤a) (ht : a<1/2) (hp : 0<p) (hq : p≤1/2) :
    braidC p p a ((1+a)/3-(1-2*a)/1000) < braidC p p a ((1+a)/3) := by
  have w : 0<1-2*a:=by linarith
  have t : 0≤1-2*p:=by linarith
{prove('(1-2*a)/1000*('+sp+')')}
theorem endpoint_loss (hb : 0<b) (ht : 3*b≤1) (hp : 0<p) (hq : p≤1/2) :
    braidC p p (b/10) b < braidC p p 0 b := by
  have w : 0≤1-3*b:=by linarith
  have t : 0≤1-2*p:=by linarith
{prove('b*('+ep+')')}
#print axioms spacing_loss
#print axioms endpoint_loss''')
