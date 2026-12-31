from fractions import Fraction as Q
k=[0,20,10,5,4,3]+[2]*5+[1]*20
from functools import lru_cache
@lru_cache(None)
def dp(w,t):
    if w==1:
        return (0,'!' if t else '.')
    if t and w in (2,3,4,5,6,11): cap=k[w]+1
    else: cap=k[w]
    return min((dp(i,u)[0]+dp(w-i,t-u)[0]+fee(w,t,cap,i,w-i),
               '('+dp(i,u)[1]+dp(w-i,t-u)[1]+')')
               for i in range(1,w) for u in range(t+1))
def fee(w,t,cap,i,j):
    # when bad, reduces charge to offset extras paid optimistically at clean rows
    normal=21 if w==5 else Q(60,k[w])
    if t and cap!=k[w]: normal=60-(cap-1)*normal
    if cap==1 or w==6 and t: normal-=3*((i==5)+(j==5))
    return normal
for t in range(2):
    print(t,[(w,round(float(dp(w,t)[0]),2)) for w in range(1,23)])
    print(dp(22 if t else 20,t))
