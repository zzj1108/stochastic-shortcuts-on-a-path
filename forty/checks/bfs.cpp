// Independent exhaustive audit using simultaneous breadth-first searches.
// No packed Lean arithmetic or pruning is used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <utility>
#include <stdexcept>
using namespace std;
constexpr int N=40;
struct Edge { int a,b; };
using Mask=uint64_t;
template<int K> int saving(Edge e, Edge f={0,0}, Edge g={0,0}) {
    alignas(64) Mask x[N+2]={}, y[N+2]={};
    Mask* a=x; Mask* b=y;
    for(int i=1;i<=N;++i)a[i]=Mask(1)<<(i-1);
    int ordered=0;
    // With radius t, add the number of ordered pairs farther than t.
    for(int t=0;t<N;++t){
        int reached=0;
        for(int i=1;i<=N;++i)reached+=__builtin_popcountll(a[i]);
        if(reached==N*N)break;
        ordered+=N*N-reached;
        for(int i=1;i<=N;++i)b[i]=a[i-1]|a[i]|a[i+1];
        auto jump=[&](Edge h){b[h.a+1]|=a[h.b+1];b[h.b+1]|=a[h.a+1];};
        jump(e);if constexpr(K>=2)jump(f);if constexpr(K>=3)jump(g);
        swap(a,b);
    }
    return (21320-ordered)/2;
}
int main(){
    vector<Edge> E;
    for(int i=0;i<N;i++)for(int j=i+2;j<N;j++)E.push_back({i,j});
    int n=E.size();
    vector<int> S(n);
    vector<vector<int>> T(n,vector<int>(n));
    for(int i=0;i<n;i++){
        S[i]=saving<1>(E[i]);
        for(int j=i+1;j<n;j++)T[i][j]=saving<2>(E[i],E[j]);
    }
    vector<array<int,6>> out;
    long long count=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:count)
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
        int s=S[i]+S[j]+S[k],t=T[i][j]+T[i][k]+T[j][k],u=saving<3>(E[i],E[j],E[k]);
        if(16*s+36*t+81*u>=1252485||16*s+68*t+225*u>=2663861||16*s+100*t+625*u>=5685221){
            #pragma omp critical
            out.push_back({s,t,u,i,j,k});
        }
        ++count;
    }
    if(n!=741||count!=67537210||out.size()!=8)throw runtime_error("unexpected counts");
    cout<<n<<" shortcuts, "<<count<<" triples, "<<out.size()<<" exceptions\n";
    sort(out.begin(),out.end());
    for(auto a:out){
        cout<<a[0]<<" "<<a[1]<<" "<<a[2];
        for(int i=3;i<6;i++)cout<<" "<<E[a[i]].a<<" "<<E[a[i]].b;
        cout<<"\n";
    }
}
