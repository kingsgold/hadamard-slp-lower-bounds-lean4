#include <cstdint>
#include <cstdio>
#include <vector>
#include <array>
#include <algorithm>
using U=uint64_t;
using Edge=std::pair<int,int>;
static int n;
static U agree[36][36];
static Edge rows[18],cols[18];
static long long visits,odd,completions,total;
static const long long cap=20000000,save=100000;
static bool stop;

static int low(U t){return __builtin_ctzll(t);}
static U bit(int i){return U(1)<<i;}
static void complete(int p,U remain, U *partner){
    if(!remain){
        if(total<save){
            for(auto z:{rows,cols}){
                for(int j=0;j<n/2;j++) printf("%d %d ",z[j].first,z[j].second);
            }
            puts("");
        }
        if(++total>=save){stop=true;}
        return;
    }
    int a=low(remain);
    U rest=remain^bit(a);
    for(U opt=partner[a]&rest;opt && !stop;opt&=opt-1){
        int b=low(opt);
        cols[p]={a,b};
        complete(p+1,rest^bit(b),partner);
    }
}

static void dfs(int depth,U remain,U *cells,int count){
    if(stop) return;
    if(++visits>cap){stop=true;return;}
    if(!remain){
        completions++;
        U partner[36];
        for(int j=0;j<count;j++) for(U q=cells[j];q;q&=q-1) partner[low(q)]=cells[j];
        complete(0,bit(n)-1,partner);
        return;
    }
    int a=low(remain);
    U rest=remain^bit(a);
    for(U opt=rest;opt && !stop;opt&=opt-1){
        int b=low(opt);
        U m=agree[a][b], next[36];
        int cnt=0;
        bool ok=true;
        for(int i=0;i<count;i++){
            U l=cells[i]&m,h=cells[i]^l;
            if(__builtin_parityll(l)){ok=false;odd++;break;}
            if(l) next[cnt++]=l;
            if(h) next[cnt++]=h;
        }
        if(!ok) continue;
        rows[depth]={a,b};
        dfs(depth+1,rest^bit(b),next,cnt);
    }
}

int main(){
    if(scanf("%d",&n)!=1 || (n!=20 && n!=28 && n!=36)) return 1;
    U h[36]={};
    for(int i=0;i<n;i++) for(int j=0;j<n;j++){
        int v;
        if(scanf("%d",&v)!=1 || (v!=1 && v!=-1)) return 1;
        if(v>0) h[i]|=bit(j);
    }
    U all=bit(n)-1;
    for(int a=0;a<n;a++) for(int b=0;b<n;b++) agree[a][b]=all^(h[a]^h[b]);
    dfs(0,all,&all,1);
    fprintf(stderr,"%lld %lld %lld %lld %d\n",visits,odd,completions,total,int(stop));
}
