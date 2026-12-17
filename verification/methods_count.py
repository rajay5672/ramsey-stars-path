from collections import Counter
from e2e import params
c=Counter()
for m in range(5,14):
    for S in range(m,125):
        _,s,k,_,_,inr=params([S+1],m)
        if not inr: continue
        L=m-2;a=s+k+2-m;b=m-k
        if a==0: c['a=0']+=1
        elif L%2: c['A4 case1' if a*(L+1)<b*L else 'A4 case2']+=1
        else: c['A3 greedy' if b*L>=a*(L+1)+2*L else 'A3 case3-A']+=1
print(dict(c))
