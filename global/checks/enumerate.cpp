#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <cassert>
#include <string>
#include <cstdlib>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;
using Byte=unsigned char;
using Edge=pair<int,int>;
using Point=array<int,6>;
using Frontier=vector<Point>;
constexpr int W=64;
struct alignas(64) Dist { Byte a[W][W]; };
int n;
int extend(const Dist &D, Edge e, Dist *write) {
    auto [a,b]=e;
    int sum=0;
    for(int x=0;x<n;x++) {
        int u=D.a[x][a]+1,v=D.a[x][b]+1;
        for (int y=0;y<n;y++){
            int z=min<int>(D.a[x][y],min(u+D.a[b][y],v+D.a[a][y]));
            if (write) write->a[x][y]=z;
            sum+=z;
        }
    }
    return (n*n*n-n)/6-sum/2;
}
inline void add(Frontier &f,const Point &v){
    for(auto &x:f) if(x[0]>=v[0]&&x[1]>=v[1]&&x[2]>=v[2]){
        if(x[0]==v[0]&&x[1]==v[1]&&x[2]==v[2]&&x>v)x=v;
        return;
    }
    f.erase(remove_if(f.begin(),f.end(),[&](auto &x){return x[0]<=v[0]&&x[1]<=v[1]&&x[2]<=v[2];}),f.end());
    f.push_back(v);
    for(size_t i=f.size()-1;i&&f[i][2]>f[i-1][2];--i)swap(f[i],f[i-1]);
}
void solve(){
    vector<Edge> es;
    Dist init{};
    for(int i=0;i<n;i++) for(int j=0;j<n;j++){
        init.a[i][j]=abs(i-j);
        if(j>=i+2)es.emplace_back(i,j);
    }
    int m=es.size();
    vector<Dist> single(m);
    vector<int>s(m);
    vector<vector<int>>t(m,vector<int>(m));
    for(int i=0;i<m;i++) {
        s[i]=extend(init,es[i],&single[i]);
        for(int j=i+1;j<m;j++)t[i][j]=extend(single[i],es[j],nullptr);
    }
    Frontier finalSet;
    long long count=0;
    #pragma omp parallel reduction(+:count)
    {
        Frontier f;
        #pragma omp for schedule(dynamic)
        for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) {
            Dist d{};
            extend(single[i],es[j],&d);
            for(int k=j+1;k<m;k++) {
                int U=extend(d,es[k],nullptr);
                add(f,{s[i]+s[j]+s[k],t[i][j]+t[i][k]+t[j][k],U,i,j,k});
                count++;
            }
        }
        #pragma omp critical
        for(const auto &p:f)add(finalSet,p);
    }
    assert(count==1LL*m*(m-1)*(m-2)/6);
    sort(finalSet.rbegin(),finalSet.rend());
    cout<<"N "<<n<<" "<<count<<" "<<finalSet.size()<<"\n";
    for(auto p:finalSet){
        for(int j=0;j<3;j++)cout<<p[j]<<" ";
        for(int j=3;j<6;j++)cout<<es[p[j]].first<<" "<<es[p[j]].second<<(j==5?"\n":" ");
    }
    cout.flush();
}
int main(int argc,char **argv){
    if(argc!=3)return 1;
    int lo=atoi(argv[1]),hi=atoi(argv[2]);
    if(lo<4||hi>W||hi<lo)return 1;
    for(n=lo;n<=hi;n++)solve();
}
