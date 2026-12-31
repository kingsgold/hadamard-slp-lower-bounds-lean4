from fractions import Fraction as F
n=20
k=[0,20,10,5,4,3]+[2]*5+[1]*10
best=[0,0]
for w in range(2,n+1):
    a=sorted((60*(best[i]+best[w-i]+F(1,k[w])),i) for i in range(1,w//2+1))
    best.append(a[0][0]/60)
    print(w, a)
