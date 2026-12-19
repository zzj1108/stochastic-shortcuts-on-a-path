#include <algorithm>
#include <vector>
#include <iostream>
#include <array>
#include <fstream>
#include <cstdint>
using namespace std;
using P=array<int,7>;
P I={0,1,2,3,4,5,6},A;
using M=array<uint64_t,3>;
vector<M> sets;
vector<pair<P,P>> pars;
vector<int> rows[7];
vector<int> sol;
ofstream out("catalog.txt");
long long ans,active;
void go(M m){
 if(sol.size()==5){ans++;for(int j:sol){for(auto f:{pars[j].first,pars[j].second})for(int i:f)out<<i;}out<<endl;return;}
 int x=0;while(x<7&&(x==0||x==A[0]||(m[0]>>x&1)))x++;
 for(int j:rows[x]){
 auto &v=sets[j];
 if((m[0]&v[0])||(m[1]&v[1])||(m[2]&v[2]))continue;
 sol.push_back(j);go({m[0]|v[0],m[1]|v[1],m[2]|v[2]});sol.pop_back();
 }
}
int main(){
 for(auto a:vector<P>{{1,2,3,4,5,6,0},{1,2,3,4,0,6,5},{1,2,3,0,5,6,4},{1,2,0,4,3,6,5}}){
 A=a;ans=0;sets.clear();pars.clear();for(auto &v:rows)v.clear();
 vector<P> ps;P p=I;do{bool ok=true;for(int i:I)if(p[i]==i||p[i]==a[i])ok=false;if(ok)ps.push_back(p);}while(next_permutation(p.begin(),p.end()));
 for(auto f:ps)for(auto g:ps){
 M m={};bool ok=true;for(int i:I){if(g[i]==f[i]||a[g[i]]==f[i]){ok=false;break;}
 m[0]|=1ULL<<(7*i+f[i]);m[1]|=1ULL<<(7*i+g[i]);m[2]|=1ULL<<(7*f[i]+g[i]);}
 if(ok){rows[f[0]].push_back(sets.size());sets.push_back(m);pars.push_back({f,g});}}
 go({});cout<<sets.size()<<" "<<ans<<endl;
 }
}
