from functools import lru_cache
@lru_cache(None)
def dp(w,t):
    if w==1:
        return (0,'!' if t else '.')
    if t:
        main= (60 if w>=12 else (30 if w>=7 and w!=11 else 0))
    else:
        main=(60 if w>10 else (30 if w>=6 else [0,0,6,12,15,21][w]))
    if t and w==5: main=-3
    return min((dp(i,u)[0]+dp(w-i,t-u)[0]+main-3*((i==5)+(w-i==5))*(main==60 or (t and w==6)),
               '('+dp(i,u)[1]+dp(w-i,t-u)[1]+')')
               for i in range(1,w) for u in range(t+1))
for t in range(2):
    print(t,[dp(w,t)[0] for w in range(1,23)])
    print(dp(22 if t else 20,t))
