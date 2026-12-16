// Independent audit using actual unweighted graphs, with a BFS from each vertex.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using Z = long long;
using Edge = pair<int,int>;
using Layout = array<Edge,3>;
using Vec = array<Z,3>;

Layout layout(int k, int a, int d) {
    return {Edge{k+a,5*k}, Edge{k+a,7*k+1}, Edge{3*k+d,7*k+1}};
}
Vec sums(int n, const Layout& w) {
    Vec res{};
    for (int m=1;m<8;++m) {
        vector<vector<int>> adj(n);
        for (int i=1;i<n;++i) {adj[i].push_back(i-1);adj[i-1].push_back(i);}
        int cnt=0;
        for (int j=0;j<3;++j) if (m&(1<<j)) {
            auto [a,b]=w[j];
            if (a<0 || a+1>=b || b>=n || find(adj[a].begin(),adj[a].end(),b)!=adj[a].end())
                throw runtime_error("illegal layout");
            adj[a].push_back(b);adj[b].push_back(a);++cnt;
        }
        vector<int> q(n),dist(n);
        for (int s=0;s<n;++s) {
            fill(dist.begin(),dist.end(),-1);
            dist[s]=0;q[0]=s;
            int len=1;
            for (int j=0;j<len;++j) {
                int i=q[j];
                for (int v:adj[i]) if (dist[v]==-1) {
                    dist[v]=dist[i]+1;
                    q[len++]=v;
                }
            }
            if (len!=n) throw runtime_error("disconnected");
            res[cnt-1]+=accumulate(dist.begin()+s+1,dist.end(),0LL);
        }
    }
    return res;
}
int countChecks=0;
void check(Vec a, Vec b, Z factor, Vec want) {
    for (int j=0;j<3;++j) if ((a[j]-b[j])*factor!=want[j])
        throw runtime_error("coefficient mismatch");
    ++countChecks;
}
int main() {
    for (Z k: {2,3,4,5,6,7,8,9,12,19,20,21,22,33,49,64,100,137,201}) {
        Z v=k*k; int n=int(8*k+2);
        auto bill=[&](int a,int d) {return sums(n,layout(k,a,d));};
        auto a=bill(0,0);
        check(a,bill(0,1),2,{-10*v-4*k,7*v+k+2,-2*k});
        check(a,bill(-1,0),2,{-13*v-5*k,-5*v-7*k,v-k-2});
        check(a,bill(1,0),2,{13*v-21*k-4,5*v-39*k-2,-v-9*k-4});
        if (k>=3) check(a,bill(0,2),2,{-20*v-20*k,16*v-20*k+6,-14*k-2});
        cout<<"k="<<k<<" n="<<n<<" passed\n";
    }
    for (Z t: {2,3,4,5,6,7,8,11}) {
        Z v=t*t,w=v*t; int n=int(320*t+2);
        auto bill=[&](int a,int d){return sums(n,layout(40*t,a,d));};
        auto a=bill(0,0);
        check(a,bill(2*t,0),6,{118820*w-1941*v-17*t,38688*w-4341*v+231*t,-13670*w-966*v-10*t});
        check(a,bill(0,2*t),6,{-97430*w-966*v-4*t,84258*w-9594*v-246*t,-2400*w+717*v-3*t});
        check(a,bill(-2*t,0),6,{-130820*w+1899*v+17*t,-39630*w-4836*v-216*t,5510*w+954*v+10*t});
        cout<<"t="<<t<<" n="<<n<<" passed\n";
    }
    cout<<countChecks<<" profile differences, "<<countChecks*3<<" integer comparisons passed\n";
}
