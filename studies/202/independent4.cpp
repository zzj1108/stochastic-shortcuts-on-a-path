#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <cassert>
using namespace std;
using P=array<int,7>;
using Q=array<int,4>;
P id={0,1,2,3,4,5,6}, A,B,C;
int rems[28],orig[28];
long long graphs,covered,partitioned,extendible;
vector<Q> cl;
vector<int> inc[28][28],sol;
bool freeQ(const Q &q){for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(!(rems[q[i]]>>q[j]&1))return false;return true;}
int used[4];
bool color(int d){
 if(d==28)return true;
 int m=0;for(int i:cl[sol[d]])m|=1<<i;
 for(int i=0;i<4;i++)if(!(used[i]&m)){
 bool empty=!used[i]; used[i]^=m;bool ok=color(d+1);used[i]^=m;if(ok)return true;if(empty)break;}
 return false;
}
bool decompose(){
 int x=-1,y=-1,best=1000;
 for(int i=0;i<28;i++)for(int w=rems[i]&((1<<i)-1);w;w&=w-1){
 int j=__builtin_ctz(w),n=0;
 for(int k:inc[i][j])if(freeQ(cl[k]) && ++n>=best)break;
 if(n==0)return false;
 if(n<best){best=n;x=i;y=j;}
 }
 if(x<0){partitioned++;return color(0);}
 for(int k:inc[x][y])if(freeQ(cl[k])){
 auto q=cl[k];sol.push_back(k);for(int i:q)for(int j:q)if(i!=j)rems[i]^=1<<j;
 bool ok=decompose();for(int i:q)for(int j:q)if(i!=j)rems[i]^=1<<j;sol.pop_back();if(ok)return true;
 }
 return false;
}
void test(){
 int adj[28]={};
 auto add=[&](int x,int y){adj[x]|=1<<y;adj[y]|=1<<x;};
 for(int i:id){for(int j=1;j<4;j++)add(i,7*j+i);add(7+i,14+A[i]);add(7+i,21+B[i]);add(14+i,21+C[i]);}
 for(int i=0;i<28;i++){
 int mask=adj[i]|(127<<(i/7*7));
 for(int w=adj[i];w;w&=w-1)mask|=adj[__builtin_ctz(w)];
 rems[i]=((1<<28)-1)^mask;
 if(__builtin_popcount(rems[i])!=12)return;
 for(int j=0;j<i;j++)inc[i][j].clear();
 }
 graphs++;cl.clear();
 for(int a:id)for(int w=rems[a]&(127<<7);w;w&=w-1){
 int b=__builtin_ctz(w);
 for(int v=rems[a]&rems[b]&(127<<14);v;v&=v-1){
 int c=__builtin_ctz(v);
 for(int u=rems[a]&rems[b]&rems[c]&(127<<21);u;u&=u-1){
 int d=__builtin_ctz(u);Q q={a,b,c,d};
 for(int i:q)for(int j:q)if(i>j)inc[i][j].push_back(cl.size());cl.push_back(q);
 }}}
 for(int i=0;i<28;i++)for(int w=rems[i]&((1<<i)-1);w;w&=w-1)if(inc[i][__builtin_ctz(w)].empty())return;
 covered++;
 if(decompose()){if(!extendible){for(auto p:{A,B,C}){for(int x:p)cerr<<x;cerr<<" ";}cerr<<endl;}extendible++;}
}
int main(){
 vector<P> der;P p=id;do{bool ok=true;for(int x:id)if(p[x]==x)ok=false;if(ok)der.push_back(p);}while(next_permutation(p.begin(),p.end()));
 for(P first:vector<P>{{1,2,3,4,5,6,0},{1,2,3,4,0,6,5},{1,2,3,0,5,6,4},{1,2,0,4,3,6,5}}){
 A=first;graphs=covered=partitioned=extendible=0;
 for(auto b:der){B=b;bool ok=true;for(int x:id)if(A[x]==B[x])ok=false;if(!ok)continue;
 for(auto c:der){C=c;bool pass=true;for(int x:id)if(B[x]==C[x]||C[A[x]]==x||C[A[x]]==B[x]){pass=false;break;}if(pass)test();}}
 cout<<graphs<<" "<<covered<<" "<<partitioned<<" "<<extendible<<endl;
 }
}
