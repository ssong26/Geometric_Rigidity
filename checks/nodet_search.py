import numpy as np,sys,time
from scipy.optimize import minimize
I=np.eye(3)
def leaves(p,D):
    F=(I+np.outer(p[:3],p[3:6]))[None]; w=np.ones(1); k=6
    for d in range(D):
        m=len(F); q=p[k:k+7*m].reshape(m,7); k+=7*m
        l=1/(1+np.exp(-q[:,0])); n=q[:,4:7]/np.linalg.norm(q[:,4:7],axis=1)[:,None]
        R=np.einsum('mi,mj->mij',q[:,1:4],n)
        F=np.concatenate([F+(1-l)[:,None,None]*R,F-l[:,None,None]*R]); w=np.concatenate([w*l,w*(1-l)])
    return F,w
def fg(p,D):
    F=(I+np.outer(p[:3],p[3:6]))[None]; w=np.ones(1); k=6; st=[]
    for d in range(D):
        m=len(F); q=p[k:k+7*m].reshape(m,7)
        l=1/(1+np.exp(-q[:,0])); r=np.linalg.norm(q[:,4:7],axis=1); n=q[:,4:7]/r[:,None]
        R=np.einsum('mi,mj->mij',q[:,1:4],n); st.append((k,m,l,r,n,q[:,1:4],R,w)); k+=7*m
        F=np.concatenate([F+(1-l)[:,None,None]*R,F-l[:,None,None]*R]); w=np.concatenate([w*l,w*(1-l)])
    U,s,V=np.linalg.svd(F); sg=np.sign(np.linalg.det(F)); sg[sg==0]=1
    U2=U.copy(); U2[:,:,2]*=sg[:,None]; Q=U2@V
    a=((F-I)**2).sum((1,2)); b=((F-Q)**2).sum((1,2)); N=w@a; M=w@b
    r0=N/M; gF=(2*(F-I)-r0*2*(F-Q))*w[:,None,None]/M; gw=(a-r0*b)/M
    g=np.zeros_like(p)
    for (k,m,l,r,n,av,R,w0) in reversed(st):
        g1,g2=gF[:m],gF[m:]; h1,h2=gw[:m],gw[m:]
        gR=(1-l)[:,None,None]*g1-l[:,None,None]*g2
        gl=-(R*(g1+g2)).sum((1,2))+w0*(h1-h2)
        ga=np.einsum('mij,mj->mi',gR,n); gn=np.einsum('mij,mi->mj',gR,av)
        gn=(gn-(gn*n).sum(1)[:,None]*n)/r[:,None]
        g[k:k+7*m]=np.concatenate([(gl*l*(1-l))[:,None],ga,gn],1).ravel()
        gF=g1+g2; gw=l*h1+(1-l)*h2
    g[:3]=gF[0]@p[3:6]; g[3:6]=gF[0].T@p[:3]
    return -r0,-g
rng=np.random.default_rng(int(sys.argv[2])); D=int(sys.argv[1]); T=float(sys.argv[3]); t0=time.time(); best=0
n=6+7*(2**D-1)
p=rng.normal(size=n); from scipy.optimize import check_grad
print('gradcheck',check_grad(lambda x:fg(x,D)[0],lambda x:fg(x,D)[1],p))
c=0
while time.time()-t0<T:
    r=minimize(fg,rng.normal(size=n)*rng.uniform(.3,2),args=(D,),jac=True,method='L-BFGS-B',options=dict(maxiter=3000)); c+=1
    if -r.fun>best+1e-9: best=-r.fun; np.save(f'nodet_depth{D}.npy',r.x)
F,w=leaves(np.load(f'nodet_depth{D}.npy'),D)
print(D,'starts',c,'best',best); 
np.set_printoptions(precision=4,suppress=True)
if D<=2: 
    for f,x in zip(F,w): print(x,np.linalg.svd(f,compute_uv=False),np.linalg.det(f))
