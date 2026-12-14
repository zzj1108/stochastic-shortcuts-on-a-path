// Independent audit. Recompute distances by breadth-first search, then
// check the exact nondominated profiles and their lexicographically first witnesses.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
#include <stdexcept>
using namespace std;
using Edge=pair<int,int>;
using P=array<int,3>;
struct Row { P p; array<Edge,3> edges; bool seen=false; };
void require(bool b) { if(!b) throw runtime_error("frontier mismatch or malformed input"); }
int saving(int n, initializer_list<Edge> extra) {
    int adj[26][5], deg[26]={};
    auto link=[&](int x,int y){adj[x][deg[x]++]=y;adj[y][deg[y]++]=x;};
    for(int i=1;i<n;i++)link(i-1,i);
    for(auto [x,y]:extra)link(x,y);
    int ans=0;
    for(int i=0;i<n-1;i++) {
        int d[26], q[26]={i}, tail=1;
        fill(d,d+n,-1);d[i]=0;
        for(int h=0;h<tail;h++) {
            int u=q[h];
            for(int t=0;t<deg[u];t++){
                int v=adj[u][t];if(d[v]>=0)continue;
                d[v]=d[u]+1;q[tail++]=v;
                if(v>i)ans+=(v-i)-d[v];
            }
        }
    }
    return ans;
}
bool dominates(P a,P b) {return a[0]>=b[0]&&a[1]>=b[1]&&a[2]>=b[2];}
int main(int argc,char **argv){
    if(argc!=2)return 1;
    ifstream in(argv[1]);
    int total=0;
    for(int n=26;n<=26;n++){
        string tag;int size,count,len;in>>tag>>size>>count>>len;
        require(in && tag=="N"&&size==n&&len>0&&len<1000);
        vector<Row> rows(len);
        for(auto &row:rows){
            for(auto &x:row.p)in>>x;
            for(auto &[x,y]:row.edges)in>>x>>y;
            require(bool(in));
        }
        for(auto &a:rows)for(auto &b:rows)
            if(&a!=&b)require(!dominates(a.p,b.p));
        vector<Edge> es;
        for(int i=0;i<n;i++)for(int j=i+2;j<n;j++)es.emplace_back(i,j);
        int m=es.size(),seen=0;
        vector<int>s(m);
        vector<vector<int>>t(m,vector<int>(m));
        for(int i=0;i<m;i++){
            s[i]=saving(n,{es[i]});
            for(int j=i+1;j<m;j++)t[i][j]=saving(n,{es[i],es[j]});
        }
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++){
            P p{s[i]+s[j]+s[k],t[i][j]+t[i][k]+t[j][k],saving(n,{es[i],es[j],es[k]})};
            bool hit=false;
            for(auto &a:rows)if(dominates(a.p,p)){
                hit=true;
                if(a.p==p&&!a.seen) {require((a.edges==array<Edge,3>{es[i],es[j],es[k]}));a.seen=true;}
                break;
            }
            require(hit);seen++;
        }
        require(seen==count && seen==m*(m-1)*(m-2)/6);
        for(const auto &r:rows)require(r.seen);
        cout<<n<<" vertices, "<<seen<<" layouts, "<<len<<" frontier profiles OK\n";
        total+=seen;
    }
    string more;require(!(in>>more));
    cout<<"All "<<total<<" layouts passed.\n";
}
