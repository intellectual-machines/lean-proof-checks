# Numerical checks for "A uniform influence bound for hypergraph properties" (openai/math family 186)
import itertools, math, random, numpy as np
from fractions import Fraction
rng=random.Random(1); nrng=np.random.default_rng(1)
# (a) one-coordinate 2->4 inequality: E(a+rho*b*chi)^4 <= (a^2+b^2)^2, rho=sigma/4
worst=0
for _ in range(200000):
    p=rng.random()*0.998+0.001; s=math.sqrt(p*(1-p)); rho=s/4
    a=rng.gauss(0,1); b=rng.gauss(0,1)
    lhs=p*(a+rho*b*(1-p)/s)**4+(1-p)*(a+rho*b*(-p)/s)**4
    worst=max(worst,lhs/((a*a+b*b)**2+1e-300))
print('(a) one-coordinate ratio max %.4f (claimed <=1)'%worst)
# (b) sigma*log(4/sigma) <= 2 on (0,1/2]
print('(b) max sigma*log(4/sigma) = %.4f (claimed <=2)'%max(s*math.log(4/s) for s in np.linspace(1e-6,0.5,100000)))
# Fourier machinery on J coordinates
def fourier(h,J,p):
    s=math.sqrt(p*(1-p)); N=1<<J
    xs=np.array([[(x>>i)&1 for i in range(J)] for x in range(N)])
    mu=np.prod(np.where(xs==1,p,1-p),axis=1)
    chi1=(xs-p)/s
    coef=np.zeros(N)
    for S in range(N):
        c=np.ones(N)
        for i in range(J):
            if (S>>i)&1: c=c*chi1[:,i]
        coef[S]=(mu*h*c).sum()
    infl=np.zeros(J)
    for i in range(J):
        flip=np.arange(N)^(1<<i)
        dis=(h!=h[flip]).astype(float)
        # prob over other coords: sum over x with x_i=0 of mu_rest
        mask=((np.arange(N)>>i)&1)==0
        infl[i]=(mu[mask]/(1-p)*dis[mask]).sum()
    return coef,infl,mu
pc=lambda S:bin(S).count('1')
# (c) Parseval identities (2.3) and Lemma 2.1 on random functions with small influences
bad=0;tested=0;wr=0
for trial in range(300):
    J=rng.choice([6,8,10]); p=rng.choice([0.5,0.3,0.1,0.02]); N=1<<J
    kind=rng.random()
    if kind<0.4: h=(nrng.random(N)<rng.random()).astype(float)
    else:   # symmetric (threshold-type / weight-class) functions: all influences equal
        cls=nrng.random(J+1)<0.5; h=np.array([cls[pc(x)] for x in range(N)]).astype(float)
    coef,infl,mu=fourier(h,J,p); s2=p*(1-p); I=infl.sum()
    var=(mu*h*h).sum()-(mu*h).sum()**2
    assert abs(sum(coef[S]**2 for S in range(1,N))-var)<1e-9
    assert abs(sum(pc(S)*coef[S]**2 for S in range(N))-s2*I)<1e-9
    if I<=0: continue
    m=I/infl.max()
    if m<2: continue
    k=math.sqrt(s2)*math.log(m)/64
    # the lemma's cutoff k is <1 at these sizes; test the stronger intermediate bound (2.6) at general real k too
    for kk in [k,1,2,3]:
        rho=math.sqrt(s2)/4
        lhs=sum(coef[S]**2 for S in range(1,N) if pc(S)<=kk)
        rhs=s2*rho**(-2*kk)*(infl**1.5).sum()
        tested+=1; wr=max(wr,lhs/rhs)
        if lhs>rhs+1e-9: bad+=1
print('(c) Parseval ok; derivative-mass bound (2.6): tests',tested,'violations',bad,'max ratio %.4f'%wr)
# (d) Lemma 3.2 capture probability by exact enumeration
bad=0;tested=0;mn=9
for trial in range(400):
    r=rng.choice([3,4]); n=rng.randint(r+3,11); m=rng.randint(1,n)
    E=list(itertools.combinations(range(n),r))
    k=rng.choice([1,1.5,2,3,4,6]); al=r/(r-1); L=(k/r)**al
    if r*L*(m-1)/(n-1)>0.5 or L<1: 
        continue
    s=rng.randint(1,int(math.floor(L)))
    S=rng.sample(E,min(s,len(E)))
    cnt=0;tot=0
    for B in itertools.combinations(range(n),m):
        Bs=set(B); c=sum(1 for e in S if Bs&set(e)); tot+=1
        if 1<=c<=k: cnt+=1
    tested+=1; ratio=(cnt/tot)/(m/(2*n)); mn=min(mn,ratio)
    if ratio<1-1e-12: bad+=1
print('(d) capture lemma: tests',tested,'violations',bad,'min ratio %.3f (claimed >=1)'%mn)
# (e) theorem sanity on tiny 3-uniform properties (n=5,6 => 10 or 20 edges is too many for n=6; use n=5): Var <= sigma^2 I always
