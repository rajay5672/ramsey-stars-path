# sanity: the verifier must reject corrupted outputs
import random
from common import verify_matchings
from analysis4 import construct
random.seed(1)
a,b,L=5,3,3
M=construct(a,b,L)
assert verify_matchings(a,b,L,M)[0]
bad=0
for trial in range(200):
    M2={v:list(es) for v,es in M.items()}
    v=random.randrange(a*(L+1)); kind=trial%3
    if kind==0: M2[v].pop(random.randrange(len(M2[v])))           # drop an edge
    elif kind==1:                                                  # duplicate an edge of another M_w
        w=(v+1)%(a*(L+1)); M2[v][0]=M2[w][0]
    else:                                                          # rewire two edges
        i,j=random.sample(range(len(M2[v])),2); (x,y),(z,t)=M2[v][i],M2[v][j]
        M2[v][i]=(min(x,z),max(x,z)); M2[v][j]=(min(y,t),max(y,t))
    ok,msg=verify_matchings(a,b,L,M2)
    if not ok: bad+=1
    elif kind!=2: print("ACCEPTED corrupted kind",kind)
print("corrupted outputs rejected:",bad,"/200")
