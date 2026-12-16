#!/usr/bin/env python3
"""Standalone exact family checks. No imported project or numerical code.
All matrix entries are (real numerator, imaginary numerator) / L.
Usage: python3 stress.py [largest_k] > observed.csv
"""
import csv, itertools, math, random, sys
from functools import lru_cache
pairs=lambda a:itertools.combinations(a,2)
Z=(0,0)
def require(cond,msg):
    if not cond: raise ValueError(msg)
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def scale(a,n):return (n*a[0],n*a[1])
def bar(a):return (a[0],-a[1])
def norm(a):return a[0]**2+a[1]**2
def tr(A):return list(map(list,zip(*A)))
def rowprod(A,v):return [sum(a*b for a,b in zip(row,v)) for row in A]

# Rational orthogonal completion in independent subspaces, unlike the
# paper's 3-4-5 seed. A common denominator suffices even after all rotations.
def seed(k,I):
    d=2*k-1
    n=4*k-1
    L=13*17*7
    basis=[[int(i==j)*L for j in range(n)] for i in range(n)]
    def blend(x,a):
        p,*co=a
        nums=[sum(t*c for t,c in zip(col,co)) for col in zip(*x)]
        require(all(y%p==0 for y in nums),'seed denominator')
        return [y//p for y in nums]
    A,B,C=[],[],[]
    nxt=k
    for g in range(k):
        u,p,q=basis[g],basis[d+g],basis[d+k+g]
        A.append(blend([u,p],(13,5,12)))
        h=blend([u,p],(13,12,-5))
        if g in I:
            B.append(blend([h,q],(17,8,15)))
            C.append(blend([h,q],(17,15,-8)))
        else:
            D=[h,basis[nxt],q]
            nxt+=1
            B.append(blend(D,(7,6,3,2)))
            C.extend(blend(D,j) for j in [(7,-2,6,-3),(7,-3,2,6)])
    return A+B+C+basis[nxt:d],L

def reflect(X,L,v,start):
    # Orthogonal Householder on the indicated contiguous columns.
    h=sum(z*z for z in v)
    prods=rowprod([r[start:start+len(v)] for r in X],v)
    Y=[[h*z for z in r] for r in X]
    for r,p in zip(Y,prods):
        for j,b in enumerate(v):r[start+j]-=2*p*b
    return Y,L*h

def near(X,L,v,start,M):
    # Apply I + (w-1) vv^t / <v,v>,  w=(M+i)/(M-i).  X is Gaussian integer.
    h=sum(z*z for z in v)
    D=h*(M*M+1)
    Y=[[scale(z,D) for z in row] for row in X]
    for row,out in zip(X,Y):
        dot=Z
        for i,a in enumerate(v): dot=add(dot,scale(row[start+i],a))
        step=mul(dot,(-2,2*M))
        for i,a in enumerate(v):out[start+i]=add(out[start+i],scale(step,a))
    return Y,L*D

@lru_cache(None)
def mask(k):
    d=2*k-1
    return [[i>=2*k or j<d or j==d+i%k or (i>=k and j==d+i)
             for j in range(4*k-1)] for i in range(4*k-1)]
def check_unit(X,L):
    for A in [X,tr(X)]:
        for i,r in enumerate(A):
            require(sum(norm(x) for x in r)==L*L,'unit norm')
            for s in A[:i]:
                a=b=0
                for (x,y),(u,v) in zip(r,s):a+=x*u+y*v;b+=x*v-y*u
                require(a==b==0,'orthogonality')
def check(X,L,k,I):
    d=2*k-1
    require(len(X)==4*k-1 and all(len(r)==len(X) for r in X),'size')
    check_unit(X,L)
    require([[z!=Z for z in r] for r in X]==mask(k),'support')
    expect=set()
    D=L*L
    for g in range(k):
        a,b=X[g],X[g+k]
        p,q=d+g,d+k+g
        # Rank using minors, independently of tail probabilities.
        line=all(mul(a[0],b[t])==mul(a[t],b[0]) for t in range(1,d))
        det=(D-norm(a[p]))*(D-norm(b[q]))-D*norm(b[p])
        require(line==(g in I) and (det==0)==line and det>=0,'rank or selector')
        if line:
            expect.update((g,g+k,i,p) for i in range(d))
            expect.update((g+k,2*k+i,p,q) for i in range(d))
    require(len(expect)==2*d*len(I),'group count')
    # Compute W as row-pair cross products. Only strict negative real counts.
    hits=set()
    supported=0
    for r,s in pairs(range(len(X))):
        u=[(i,mul(bar(z),w)) for i,(z,w) in enumerate(zip(X[r],X[s])) if z!=Z and w!=Z]
        supported+=math.comb(len(u),2)
        for (i,(a,b)),(j,(e,f)) in pairs(u):
            if b*e==a*f and a*e+b*f<0:hits.add((r,s,i,j))
    require(expect<=hits,'forced rectangle missing')
    return supported,expect,hits

def make_pair(k,code):
    d=2*k-1
    I={g for g in range(k) if (code>>g)&1}
    rng=random.Random(100000*k+code)
    vec=lambda:[rng.randint(1,10**6) for _ in range(d)]
    X,L=seed(k,I)
    for _ in range(2):
        X,L=reflect(X,L,vec(),0)
        X,L=reflect(tr(X),L,vec(),2*k)
        X=tr(X)
    A=[[(z,0) for z in row] for row in X]
    M=2**80
    B,N=near(A,L,vec(),0,M)
    B,N=near(tr(B),N,vec(),2*k,M)
    B=tr(B)
    require(all(scale(A[r][j],N)==scale(B[r][j],L)
        for r in range(2*k) for j in range(d,len(B))),'top tail changed')
    # Direct Frobenius distance test, cross-multiplied in integers.
    gap=sum(norm(add(scale(z,N),scale(w,-L))) for r,s in zip(A,B) for z,w in zip(r,s))
    require(0<gap*M*M<16*(L*N)**2,'neighborhood bound')
    return I,A,L,B,N

def run(k,code):
    I,A,L,B,N=make_pair(k,code)
    count,expect,old=check(A,L,k,I)
    count2,target,new=check(B,N,k,I)
    require(count==count2 and target==expect,'support/target changed')
    return [k,4*k-1,' '.join(str(g+1) for g in sorted(I)),count,len(expect),len(old),
            len(new),len(old-expect),len(new-expect)]

if __name__=='__main__':
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 6
    require(2<=limit<=10,'choose 2 through 10')
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k,order,I,rectangles,forced,real_hits,complex_hits,real_extra,complex_extra'.split(','))
    for k in range(2,limit+1):
        for code in range(1,2**k):out.writerow(run(k,code))
        sys.stdout.flush()
