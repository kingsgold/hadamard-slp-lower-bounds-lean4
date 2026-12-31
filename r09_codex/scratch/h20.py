from fractions import Fraction as Q
k=[0,20,10,5,4,3]+[2]*5+[1]*20
# ordinary 5 gets +1, any edge to k=1 parent pays for that; charge a 5 with k=3 only if some edge to k1. 
# parent reduction 3/5-child placed on fees for k1 at w>5
from functools import lru_cache
@lru_cache(None)
def dp(w,t): # t the number of bad copies, as 2 normal, 1 wrong (here 3 are considered wrong)
    if w==1:
        return (0,'!' if t else '.')
    if t>=2: cap=1
    elif t==1 and w in (2,3,6,11): cap=k[w]+1
    else: cap=k[w]
    return min((dp(i,u)[0]+dp(w-i,t-u)[0]+(Q(60,cap) if w!=5 else 21)-(3*((i==5)+(w-i==5)) if cap==1 else 0),
               '('+dp(i,u)[1]+dp(w-i,t-u)[1]+')')
               for i in range(1,w) for u in range(max(0,t-w+i),min(i,t)+1))
for t in range(4):
    print(t,[(w,round(float(dp(w,t)[0]),2)) for w in range(max(t,1),23)])
    print(dp(22 if t else 20,t))
