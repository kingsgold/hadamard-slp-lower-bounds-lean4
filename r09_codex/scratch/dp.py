def cap(w):
    return 10 if w==2 else 5 if w==3 else 4 if w==4 else 3 if w==5 else 2 if w<=10 else 1
def odd(w,k):
    return 3*(w==5)*(k%2)
def value(w,k,b):
    return dp[0][w]*(k-b)+dp[1][w]*b-odd(w,k)
dp=[[0,0],[0,0]]
for w in range(2,23):
    for b in range(2):
        vals=[]
        for k in range(1,1+cap(w)+b*(w in (2,3,4,5,6,11))):
            for a in range(1,w):
                for c in range(1+b):
                    price=60+value(a,k,c)+value(w-a,k,b-c)+odd(w,k)
                    vals.append(((price-(k-b)*(dp[0][w] if b else 0))//(1 if b else k), k,a,c))
        dp[b].append(min(vals)[0])
print(dp)
