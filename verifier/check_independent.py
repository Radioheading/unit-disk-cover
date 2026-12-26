"""Optional NumPy/SciPy cross-check. Run in the certificate directory after verify.sh."""
import numpy as np
from scipy.special import j0, j1, roots_legendre
from math import pi, sqrt
if not __debug__:
    raise SystemExit('error: the checks are assert statements; run without python -O / PYTHONOPTIMIZE')
rt=sqrt(3)
w=iter(map(int,open('weights.txt').read().split()))
def values(n):
    return np.array([next(w) for _ in range(n)])/1.e9
b=next(w)/1.e9
nu=np.r_[0.,values(649)].reshape(2,-1)
R=values(256).reshape(16,16)
Z=values(256).reshape(16,16)
weights=(1-Z)**2+2*(1-Z)*(b-R)
alpha=values(325)
beta=values(325)
waves=[(next(w)/20,next(w)/1.e9) for _ in range(next(w))]
assert next(w,None) is None and np.min(weights)>0 and np.max(Z)<=1 and np.min(Z)>=0
# Integrate both fields with a single high-order rule for each original row.
t,v=roots_legendre(48)
y=(np.arange(16)[:,None]+(t+1)/2).ravel()/32
wt=np.tile(v,16)*rt/32
l=np.sqrt(1-y*y)
step=((2-y)/rt-l)/16
xs=l[:,None]+step[:,None]*np.arange(17)
f=np.arange(353)*pi/rt
vert=np.cos(np.outer(np.arange(177)*pi,y))*wt
def transform(field):
    arr=np.repeat(field,48,axis=0)
    sp=np.empty((len(y),len(f)))
    for k in range(len(y)):
        sins=np.sin(np.outer(xs[k],f[1:]))
        sp[k,1:]=arr[k]@np.diff(sins,axis=0)/f[1:]
        sp[k,0]=arr[k].sum()*step[k]
    return vert@sp
G,D=transform(R),transform(Z)
# Enumerate every nonzero vector inside the cutoff, including negative indices.
i,j=np.indices((353,353)).reshape(2,-1)-176
v=i*i+j*j-i*j
ok=(v>0)&(v<=3*88**2)
i,j,v=i[ok],j[ok],v[ok]
freq=2*pi*np.sqrt(v/3)
u,w=np.tril_indices(25)
kernel=np.sin(np.arange(1,76)*pi/76)
window=np.zeros(353)
window[:75]=np.correlate(kernel,kernel,'full')[74:]/np.sum(kernel**2)
r=z=s=0.
op=np.zeros((4,len(v)))
for k in range(3):
    r+=G[abs(i),abs(2*j-i)]/3
    z+=D[abs(i),abs(2*j-i)]/3
    s+=window[abs(i)]*window[abs(j)]/3
    for block in np.array_split(np.arange(len(v)),40):
        op[:,block]+=np.vstack([nu,alpha,beta])@(np.cos(np.outer(u*pi/24,i[block]))*
                         np.cos(np.outer(w*pi/72,(2*j-i)[block])))/3
    i,j=i-j,i
H=-pi*j1(freq)/(rt*freq)
F=s*(op[0]*H+op[1]*pi*j1(freq/12)/(12*rt*freq))
P=s*op[2]
Q=s*op[3]
den=1-P+2*Q
assert den.min()>.01 and 1-alpha.sum()+2*beta.sum()>.01
print("least nonconstant denominator",den.min(),"zero mode",1-alpha.sum()+2*beta.sum())
# Work with the unexpanded square identity of Section 1.
X=r+F
U=H+z
cc=X*X+2*U*F-(X+U)**2+(X+U+Q*(11*H/12+z))**2/den
mu=16*(1-pi/(2*rt))
ef=nu[0].sum()*(mu-1)+nu[1].sum()*16*pi/(144*2*rt)
ex=ef+16*G[0,0]-b
eu=mu-2+16*D[0,0]
res=(wt*step)@np.repeat((R**2).sum(1),48)-G[0,0]**2-r@r
ev=eu+1-(mu-1)/12
const=ex**2+2*eu*ef-(ex+eu)**2+(ex+eu+beta.sum()*ev)**2/(1-alpha.sum()+2*beta.sum())+16*(res+cc.sum())
print('vectors',len(r),'constant before plane waves',const,'tail',240*res)
panels=np.loadtxt('radial.dat')
v,inv=np.unique(v,return_inverse=True)
c=np.bincount(inv,weights=cc)
f=2*pi*np.sqrt(v/3)
def radial(d):
    return const+240*c@j0(np.outer(f,d))+sum(h*(1/15+j0(l*d)) for l,h in waves)
for t in (0.,.43,1.):
    d=((1-t)*panels[:,0]+t*panels[:,1])/1.e6
    predicted=((1-t)*panels[:,2]+t*panels[:,3])/1.e8
    val=np.concatenate([radial(ds) for ds in np.array_split(d,80)])
    val+=240*res*np.minimum(1,np.sqrt(2/(176*pi*pi*np.maximum(1.e-20,d))))
    margin=predicted-val
    print('fraction',t,'checks',len(d),'least margin',margin.min(),'at',d[margin.argmin()])
    assert margin.min()>0

with open('motions.txt') as src:
    count=int(src.readline())
    moves=np.array([list(map(int,src.readline().split())) for _ in range(count)]).reshape(-1,2,49)
    table=[np.array(list(map(int,src.readline().split()))[1:]).reshape(-1,2) for _ in range(256)]
assert all(row[:,1].sum()==10**9 and row.min()>=0 for row in table)
patch=[(a,b) for a in range(-3,4) for b in range(-6,7) if (a+b)%2==0 and abs(a)+abs(b)<=6]
def label(i,j):
    if (i,j) in patch:return patch.index((i,j))
    sector=round((np.angle(i*rt+1j*j)*6/pi+1)*1.e6)/1.e6
    return 37+(2*int(np.floor(sector/2))+int(sector%2!=0))%12
vel=(moves[:,0,:]+moves[:,1,:]+1j*rt*(moves[:,0,:]-moves[:,1,:]))/1440
assert abs(vel).max()<19/12+1.e-14
for di,dj in [(1,1),(1,-1),(0,2)]:
    proj=(di+dj)*moves[:,0,:]+(di-dj)*moves[:,1,:]
    edges=set((label(i,j),label(i+di,j+dj)) for i in range(-40,41) for j in range(-70,71) if (i+j)%2==0)
    assert all(np.all(proj[:,a]<=proj[:,b]) for a,b in edges)
print('polar labels, contact tests passed for',len(moves),'velocity fields')
def sample(n):
    yy,xx=(np.indices((n,n)).reshape(2,-1)+.5)/n
    modes=[];pts=[];wt=[]
    for j,row in enumerate(table):
        for action,prob in row:
            y=(j//16+yy)/32
            l=np.sqrt(1-y*y)
            width=(2-y)/rt-l
            pts.append(l+width*(j%16+xx)/16+1j*y)
            modes.append(np.full(n*n,action))
            wt.append(width*(240*weights.flat[j]*rt*prob/(1.e9*256*n*n*2*pi)))
    pts=np.concatenate(pts)
    modes=np.concatenate(modes)
    h=vel[modes,label(0,0)]
    r=(h.conjugate()*pts).real/abs(h)
    tau=(r-np.sqrt(r*r-abs(pts)**2+1))/abs(h)
    assert abs(abs(pts-tau*h)-1).max()<1.e-12
    assert tau.min()>0 and tau.max()*19/12<.7
    return pts,modes,tau,np.concatenate(wt)
def arcs(R,d):
    r=np.abs(R)
    return np.arccos(np.clip((r*r+d*d-1)/(2*r*d),-1,1))
def loss(ds,n):
    pts,modes,tau,wt=sample(n)
    # Use one annulus for all arguments in this call, including all final neighbors.
    ij=[(i,j) for i in range(-40,41) for j in range(-70,71) if (i+j)%2==0 and
        ds.min()-2.1<abs(rt*i+1j*j-1-.25j)<ds.max()+2.1]
    z=np.array([rt*i+1j*j for i,j in ij])
    vv=vel[:,[label(i,j) for i,j in ij]]
    pairs=[np.where(abs(z-z0)<2.01)[0] for z0 in z]
    out=np.zeros(len(ds))
    for sl in np.array_split(np.arange(len(pts)),max(1,int(len(pts)*len(z)/1.5e6))):
        orig=z[None,:]-pts[sl,None]
        final=orig+tau[sl,None]*vv[modes[sl]]
        assert np.min(abs(final))>1-1.e-12
        for k,d in enumerate(ds):
            u=arcs(orig,d)
            w=arcs(final,d)
            total=2*u.sum(1)
            for j,partners in enumerate(pairs):
                ii=np.flatnonzero(u[:,j]>0)
                if not len(ii):continue
                ang=abs(np.angle(final[ii[:,None],partners]/orig[ii,j,None]))
                a=u[ii,j,None]
                bb=w[ii[:,None],partners]
                total-=np.bincount(ii,weights=np.minimum(2*np.minimum(a,bb),np.maximum(a+bb-ang,0)).sum(1),minlength=len(total))
            assert total.min()>-1.e-10
            out[k]+=wt[sl]@total
    return out
ds=np.unique(np.r_[.275,.374,.488,.49,.5815,.5935,.594,.595,.5955,.635,.892,.9575,.958,.961,.9635,1.0095,1.0135,1.015,1.0455,1.102,1.4476418406401441,1.448,1.485,1.4855,2,2.4325,2.782,.24,.25,.254,.2625,.2715,.2845,.391,.5,.56,.583,.6,.668,.81,.907,.94,.9815,1.015,1.053,1.096,1.09625,1.12,1.435,1.462,2,2.4065,2.457,2.524,2.78,3.29])
for n in [8,16]:
    sums=radial(ds)+loss(ds,n)
    print('near mesh',n,'x',n,'per cell,',len(ds),'distances, max with finite series',sums.max(),'at',ds[sums.argmax()])
    assert sums.max()<-3/64
ds=np.array([4.,6.,10.,20.,40.,60.])
sums=radial(ds)+[loss(np.array([d]),4)[0] for d in ds]
print('far mesh 4 x 4,',len(ds),'distances, max with finite series',sums.max(),'at',ds[sums.argmax()])
assert sums.max()<-3/64
