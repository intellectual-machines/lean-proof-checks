# Numerical test of "Metric Markov cotype two of l1" (OpenAI, family 332)
# Tests: Lemma 2.1 (cuts), Lemma 3.1 (flat), Lemma 4.1 (comparison), eq (5.6)+(5.7), Theorem 1.2, median formula (5.9)
import numpy as np, itertools, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
phi=lambda r:3*r*r-2*r**3
def rev_chain(n,sparse):
    W=rng.random((n,n))**rng.choice([1,4,10]); W=(W+W.T)/2
    if sparse: 
        M=rng.random((n,n))<0.4; M=M|M.T; W=W*M+np.eye(n)*1e-3
    d=W.sum(1); return W/d[:,None], d/d.sum()
worst=dict(thm=0,stop=0,comp=0,flat=0); fails=0; N=0
for trial in range(int(sys.argv[2]) if len(sys.argv)>2 else 300):
    n=int(rng.integers(2,7)); k=int(rng.integers(1,6)); t=int(rng.choice([1,2,3,5,10,30,100]))
    A,pi=rev_chain(n,rng.random()<0.5)
    assert np.allclose(pi[:,None]*A,(pi[:,None]*A).T)
    x=rng.standard_normal((n,k))*rng.choice([1,0.1,5]); 
    if rng.random()<0.3: x=np.round(x)          # ties between coordinates
    # --- Lemma 2.1 cuts
    v=x.min(0); cuts=[]; 
    for m in range(1,n):
        for B in itertools.combinations(range(n),m):
            Bc=[i for i in range(n) if i not in B]
            b=np.maximum(x[list(B)].min(0)-x[Bc].max(0),0)
            if b.sum()>0: cuts.append((set(B),b))
    if not cuts: continue
    w=np.array([b.sum() for _,b in cuts]); bm=np.array([b for _,b in cuts])
    z=np.array([[1.0 if i in B else 0.0 for B,_ in cuts] for i in range(n)])
    T=lambda u:v+u@bm
    assert np.allclose(T(z),x)                                   # (2.1)
    d1=np.abs(x[:,None,:]-x[None,:,:]).sum(2)
    assert np.allclose(d1,(np.abs(z[:,None]-z[None])*w).sum(2))  # (2.2)
    # --- construction
    p=1/(t+1); q=1-p
    G=p*np.linalg.inv(np.eye(n)-q*A)
    h=G@z; assert np.allclose(h,p*z+q*A@h) and h.min()>-1e-12 and h.max()<1+1e-12
    y=T(phi(h))
    l1w=lambda u:(np.abs(u)*w).sum(-1)
    Bc_=(pi*l1w(z-phi(h))**2).sum()
    EA=(pi[:,None]*A*l1w(phi(h)[:,None]-phi(h)[None])**2).sum()
    lhs=(pi*np.abs(x-y).sum(1)**2).sum()+t*(pi[:,None]*A*np.abs(y[:,None]-y[None]).sum(2)**2).sum()
    stop=(pi[:,None]*G*d1**2).sum()                 # E ||x_{X_S}-x_{X_0}||^2
    Cs=sum(np.linalg.matrix_power(A,s) for s in range(1,t+1))/t
    ces=(pi[:,None]*Cs*d1**2).sum()
    N+=1
    if ces<1e-14: continue
    worst['thm']=max(worst['thm'],lhs/ces); worst['stop']=max(worst['stop'],(Bc_+t*EA)/stop); worst['comp']=max(worst['comp'],stop/ces)
    if lhs>Bc_+t*EA+1e-9 or Bc_+t*EA>108*stop+1e-9 or stop>28*ces+1e-9 or lhs>3024*ces: fails+=1
    # --- Lemma 3.1 random test
    for _ in range(20):
        u=rng.random(len(w)); u2=rng.random(len(w)); e=rng.integers(0,2,len(w)).astype(float)
        if rng.random()<.5: u2=u+1e-2*(u2-u)
        a=u-e; dl=u2-u; H=lambda s:(w*s*s).sum()
        R=H(u2-e)**2-H(a)**2-4*H(a)*(w*a*dl).sum()
        if R>1e-15: worst['flat']=max(worst['flat'],l1w(phi(u2)-phi(u))**2/R)
    # --- median formula (5.9), exact enumeration
    if n<=4:
        ym=np.zeros_like(x)
        for i in range(n):
            for j1,j2,j3 in itertools.product(range(n),repeat=3):
                ym[i]+=G[i,j1]*G[i,j2]*G[i,j3]*np.median(x[[j1,j2,j3]],axis=0)
        assert np.allclose(ym,y)
print('instances',N,'violations',fails)
print('worst ratios: theorem lhs/rhs_cesaro = %.3f (claimed <= 3024); (B+tE_A)/stopped = %.3f (claimed <= 108); stopped/cesaro = %.3f (claimed <= 28); lemma 3.1 = %.3f (claimed <= 108)'%(worst['thm'],worst['stop'],worst['comp'],worst['flat']))
