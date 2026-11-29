from math import factorial
def T(n,k):
    m=n-k; return sum(factorial(m)//factorial(j)*n**j for j in range(m+1))
def v2(x):
    c=0
    while x%2==0: x//=2; c+=1
    return c
bad=0;cnt=0
for n in range(0,301):
    for k in range(n+1):
        t=T(n,k); v=v2(t); m=n-k
        if n%2==0: e=v2(factorial(m)) if m>0 else 0
        elif k==0: e=1
        elif k%2==1: e=0
        elif k%16!=14: e=v2(k+2)
        else: continue
        cnt+=1
        if v!=e: bad+=1; print("bad",n,k,v,e)
print("checked",cnt,"bad",bad)
# truncation claim: T mod 16 == sum_{i<=5} falling(m,i) n^(m-i)
def ff(m,i):
    r=1
    for t in range(i): r*=m-t
    return r
ok=all(T(n,k)%16==sum(ff(n-k,i)*n**(n-k-i) for i in range(0,min(5,n-k)+1))%16 for n in range(60) for k in range(n+1))
print("trunc ok",ok)
