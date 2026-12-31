exec(open('scratch/dp.py').read().split('dp=[[')[0])
for t in [2]:
    dp=[[0,0],[0,0]]
    for w in range(2,23):
        for b in range(2):
            vals=[]
            for k in range(1,1+cap(w)+t):
                if b==0 and k>cap(w): continue
                if b and k>cap(w) and w>cap(k)+t: continue
                for a in range(1,w):
                    for c in range(1+b):
                        for d in range(1 if b==0 else min(k,w,t)+1):
                            if b and d==0 or d>min(a if c else w-a,k): continue
                            if k>cap(w)+d or (k>1 and w>cap(k)+d): continue
                            e=d*c
                            price=60+value(a,k,e)+value(w-a,k,d-e)+odd(w,k)
                            vals.append(((price-(k-d)*(dp[0][w] if b else 0))//(d if b else k),k,a,c,d))
                            if d>1:
                                for e in range(1,d):
                                    if e<=a and d-e<=w-a:
                                        price=60+value(a,k,e)+value(w-a,k,d-e)+odd(w,k)
                                        vals.append(((price-(k-d)*dp[0][w])//d,k,a,c,d))
            dp[b].append(min(vals)[0])
            if b: print(w,min(vals))
    print(t,dp[1],dp[1][-1])
