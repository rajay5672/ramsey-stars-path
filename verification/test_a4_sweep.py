import time
from common import verify_matchings
from analysis4 import construct
t0=time.time(); ok=fail=0; c1=c2=0
for L in range(1,14,2):
    for b in range(1,16,2):
        for a in range(1,16):
            if (a*(L+1)+b*L)%2==0: continue
            try:
                M=construct(a,b,L); good,msg=verify_matchings(a,b,L,M)
            except Exception as ex:
                good,msg=False,repr(ex)
            if good:
                ok+=1
                if a*(L+1)<b*L: c1+=1
                else: c2+=1
            else:
                fail+=1; print("FAIL",(a,b,L),msg)
print(f"sweep L odd<=13, b odd<=15, a<=15: {ok} ok (case1 {c1}, case2 {c2}), {fail} fail, {time.time()-t0:.1f}s")
