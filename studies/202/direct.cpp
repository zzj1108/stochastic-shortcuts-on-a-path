// Independent search in the original labels, without the change f=A(b).
#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
using P=array<int,7>;
using M=array<unsigned long long,3>;
P I={0,1,2,3,4,5,6};
vector<M> classes[7];
long long total;
void dfs(int r,M used){
 if(!r){++total;return;}
 int i=__builtin_ctz(r);
 for(const auto &m:classes[i]){
   if((m[0]&used[0])|(m[1]&used[1])|(m[2]&used[2]))continue;
   dfs(r^(1<<i),{used[0]|m[0],used[1]|m[1],used[2]|m[2]});
 }
}
int main(){
 for(P p:vector<P>{{1,2,3,4,5,6,0},{1,2,3,4,0,6,5},{1,2,3,0,5,6,4},{1,2,0,4,3,6,5}}){
  total=0;
  for(auto &c:classes)c.clear();
  int g[21][21]={};
  for(int i:I)for(auto e:vector<pair<int,int>>{{i,7+i},{i,14+i},{7+i,14+p[i]}})
    g[e.first][e.second]=g[e.second][e.first]=1;
  bool ok[21][21];
  for(int i=0;i<21;i++)for(int j=0;j<21;j++){
    ok[i][j]=!g[i][j];
    for(int k=0;k<21;k++)if(g[i][k]&&g[k][j])ok[i][j]=false;
  }
  int mask=0;P b=I;
  do{
    bool valid=true;
    for(int i:I)if(!ok[i][7+b[i]])valid=false;
    if(!valid)continue;
    P c=I;
    do{
      M m={};bool pass=true;
      for(int i:I){
        if(!ok[i][14+c[i]]||!ok[7+b[i]][14+c[i]]){pass=false;break;}
        m[0]|=1ULL<<(7*i+b[i]); m[1]|=1ULL<<(7*i+c[i]); m[2]|=1ULL<<(7*b[i]+c[i]);
      }
      if(pass){classes[c[1]].push_back(m);mask|=1<<c[1];}
    }while(next_permutation(c.begin(),c.end()));
  }while(next_permutation(b.begin(),b.end()));
  if(__builtin_popcount(mask)!=5)return 1;
  dfs(mask,{});cout<<total<<endl;
 }
}
