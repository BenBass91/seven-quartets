"""Reconstruct one pair. Use diagonal products, independent of stress.check."""
from stress import add,bar,check,make_pair,mul,pairs,require,scale,Z
from itertools import product
I,A,L,B,N=make_pair(2,1)
def direct(A,L):
    exact=set()
    near=set()
    for (r,s),(i,j) in product(pairs(range(7)),repeat=2):
        x=mul(A[r][i],A[s][j])
        y=mul(A[r][j],A[s][i])
        a,b=mul(bar(x),y)
        if a<0 and b==0:exact.add((r,s,i,j))
        if a<0 and abs(b)*10**12<=L**4:near.add((r,s,i,j))
    require(exact==check(A,L,2,I)[2],'direct vs row-pair count')
    return exact,near
old,old_t=direct(A,L)
new,new_t=direct(B,N)
require(len(old)>len(new) and new_t==old and new<new_t,'tolerance control')
print('k=2, I={1}. All products and thresholds evaluated with integer arithmetic.')
print('Before: exact hits',len(old),'    After: exact hits',len(new))
print('After: Re < 0 and |Im| <= 10^-12 gives',len(new_t),'of which',len(new_t-new),'are false positives.')
print('The six exact hits, 1-based paper order (r,s,i,j):',sorted(tuple(x+1 for x in q) for q in new))
for name,mod,L0,I0,msg in [
    ('perturb entry',[[add(t,(int(r==i==0),0)) for i,t in enumerate(row)] for r,row in enumerate(B)],N,I,'unit norm'),
    ('swap dependent index',B,N,{1},'rank or selector'),
    ('swap top rows',[B[1],B[0],*B[2:]],N,I,'support')]:
    try:check(mod,L0,2,I0)
    except ValueError as e:
        require(str(e)==msg,'wrong failure '+str(e))
        print('PASS rejected',name,'on',e)
    else:raise AssertionError('control unexpectedly passed')
