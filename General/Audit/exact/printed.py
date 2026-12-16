"""Read TeX source and data separately at v1.0.0. Standard library only.
Use Python complex numbers with integer components and a proof of the size cap.
No normalization needed. The second pairing of opposite corners is intentional.
"""
import re,sys,subprocess as sp
from itertools import combinations,product,permutations
from pathlib import Path
sha='94a0cdf5e35540c0782745e3646acb527342f244'
def read(path):return sp.check_output(['git','-C',str(Path(sys.argv[1])),'show',sha+':'+path],text=True)
def require(b,s):
    if not b:raise ValueError(s)
tex=read('Seven.tex')
M=[[int(x) for x in r.split('&')[1:]] for r in re.findall(r'^[abc]_[123](?:&-?\d+){7}',tex,re.M)]
X,Y=[[[int(x) for x in line.split('&')] for line in content.strip().split(r'\\')] for content in re.findall(r'\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}',tex,re.S)]
raw=[list(map(int,line.split())) for line in read('witnesses.txt').splitlines() if re.match(r'\s*-?\d',line)]
require(len(raw)==21 and M+X+Y==raw and all(len(a)==7 for a in raw),'matrix mismatch')
print('PASS all 147 integer entries in Seven.tex and witnesses.txt agree.')
# Each input coordinate is bounded by b. Each intermediate coordinate of
# a length-4 product is bounded by 8*b^4, each Gram sum by 14*b^2.
b=max(abs(i) for row in raw for i in row)
require(max(8*b**4,14*b**2)<2**53,'binary64 exact integer range exceeded')
require(sys.float_info.mant_dig>=53,'requires binary64')
Z=[[complex(x,y) for x,y in zip(u,v)] for u,v in zip(X,Y)]
masks=[15,23,47,87,127,127,127]
def mask(A):
    return [sum(1<<j for j,z in enumerate(row) if z) for row in A]
require(mask(M)==mask(Z)==masks,'mask')
pairs=list(combinations(range(7),2))
allq=[(r,s,i,j) for (r,s),(i,j) in product(pairs,repeat=2)
      if all(M[x][y] for x,y in product((r,s),(i,j)))]
require(len(allq)==183,'support count')
def gram(A):return [[sum(x.conjugate()*y for x,y in zip(r,s)) for s in A] for r in A]
diags=re.findall(r'\\operatorname\{diag\}\(([^()]+)\)',tex)
for A,v in zip((M,Z),diags,strict=True):
    diag=list(map(int,v.replace(r'\,','').split(',')))
    require(gram(A)==[[z if i==j else 0 for j in range(7)] for i,z in enumerate(diag)],'Gram mismatch')
print('PASS both diagonal Gram identities in Seven.tex.')
def hit(A):
    w={(r,s,i,j):(A[r][i]*A[s][j]).conjugate()*(A[r][j]*A[s][i]) for r,s,i,j in allq}
    require(all(w.values()),'zero product')
    return {q for q,z in w.items() if z.imag==0 and z.real<0},sum(z.imag!=0 for z in w.values())
swapped=[[Z[i][j] for j in [0,1,2,4,3,6,5]] for i in [1,0,3,2,4,5,6]]
h1,n1=hit(Z)
h2,n2=hit(swapped)
for g,h,n in [(0,h1,n1),(1,h2,n2)]:
    expect={(g,2+g,i,3+g) for i in range(3)}|{(2+g,l,3+g,5+g) for l in (4,5,6)}
    require(h==expect and n==170,'complex hit set')
require(h1.isdisjoint(h2),'groups overlap')
print('PASS the two complex examples each give exactly their marked six, seven positive, 170 nonreal.')
avoid=set()
for a,b in permutations(range(2)):
    for i in permutations(range(3)):
        for j in permutations(range(4,7)):
            A=[[M[x][y] for y in (*i,3+a,3+b,5+a,5+b)] for x in (a,b,a+2,b+2,*j)]
            require(mask(A)==masks,'relabelled mask')
            h,n=hit(A)
            require(n==0,'real example')
            avoid.update(set(allq)-h)
require(avoid==set(allq),'unresolved single')
p=[(x,y) for x,y in combinations(allq,2) if {x,y}&h1 and {x,y}&h2]
require(len(p)==36,'pair count')
print('PASS each of 183 rectangles is positive under at least one of the 72 real relabellings.')
print('PASS exactly 36 of 16,653 pairs meet both complex examples. Universal sufficiency uses the full-group proof.')
