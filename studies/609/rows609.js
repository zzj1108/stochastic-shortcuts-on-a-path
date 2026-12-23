"use strict";
// Standalone ECMAScript, no dependencies. All LP arithmetic uses BigInt.
function profiles() {
  let z=[];
  function add(v,n,lo) {
    if(v.length===5){if(!n)z.push(v);return;}
    for(let a=lo;a<=10 && (5-v.length)*a<=n;a++)add([...v,a],n-a,a);
  }
  add([],11,0);
  return z;
}
function assert(p){if(!p)throw Error('certificate check failed');}
const range=n=>Array.from({length:n},(_,i)=>i),I=range(5),F=x=>x*(x-1),sum=a=>a.reduce((x,y)=>x+y,0);
const schedules=[[1,5,15,6],[1,6,6,6],[1,5,15,9],[1,5,12,6]];
function model(v){
  let R=[],rows=[],b=[],names=[],basis=[];
  function rec(u,left){
    if(u.length===5){if(left<=3)R.push(u);return;}
    for(let t=0;t<=left && 3*t<=5*v[u.length];t++)rec([...u,t],left-t);
  }
  rec([],5);
  for(let i of I)for(let j of I)if(i<=j&&v[i]*(v[j]-(i===j))){
    let coef=u=>u[i]*(u[j]-(i===j));
    rows.push(R.map(coef));b.push(20*coef(v));names.push('M'+i+j);
    basis.push(R.findIndex(u=>sum(u)===2&&coef(u)>0));
  }
  let H=b.length;
  function upper(tag,f,t){
    rows.push(R.map(f));b.push(t);names.push(tag);basis.push(R.length+b.length-H-1);
  }
  for(let j of I){
    if(v[j]===3)upper('T'+j,u=>+(u[j]===5),3);
    if(v[j])upper('L'+j,u=>u[j],270*v[j]);
  }
  const A=rows.map((r,i)=>[...r,...range(b.length-H).map(j=>+(i===j+H))].map(BigInt));
  let parts=R.map(u=>{
    let r=sum(u),a=[r===5?0:6*F(r),0,0,0];
    for(let j of I)if(u[j]>1&&u[j]<5)a[v[j]===2?1:v[j]===3?2:3]+=(r===5?1:-1)*F(u[j]);
    return a;
  });
  return {R,A,b:b.map(BigInt),H,basis,names,parts};
}
function frac(x,d){
 let a=x<0n?-x:x,b=d;
 while(b)[a,b]=[b,a%b];
 return (x/a).toString()+(d===a?'':'/'+(d/a).toString());
}
function dot(a,b){let z=0n;assert(a.length===b.length);for(let i=0;i<a.length;i++)z+=a[i]*b[i];return z;}
function solve(v,t){
 const {R,A,b,H,basis:B,names,parts}=model(v);
 let c=[...parts.map(q=>BigInt(sum(q.map((x,i)=>x*schedules[t][i])))),...Array(b.length-H).fill(0n)];
 const m=b.length,n=c.length,J=range(m),N=range(n),L=n+m+1;
 let D=1n,T=A.map((a,i)=>[...a,...J.map(j=>BigInt(i===j)),b[i]]);
 function pivot(k,j){
   let P=T[k],s=P[j];assert(s>0n);
   for(let i of J)if(i!==k){
     let row=T[i],u=row[j];
     for(let l=0;l<L;l++)row[l]=(row[l]*s-u*P[l])/D;
   }
   D=s;B[k]=j;
 }
 for(let i of J)pivot(i,B[i]);
 let steps=0;
 for(;;){
   assert(steps++<5000);
   let cost=B.map(j=>c[j]);
   let y=J.map(i=>dot(cost,T.map(z=>z[n+i])));
   let j=-1,min=0n;
   for(let a of N){
     let x=D*c[a]-dot(y,A.map(r=>r[a]));
     if(x<min){j=a;min=x;if(steps>130)break;}
   }
   if(j===-1){
     let X=N.map(()=>0n);
     for(let i of J)X[B[i]]=T[i][L-1];
     for(let i of J){
       assert(dot(A[i],X)===D*b[i]);
       if(i>=H)assert(y[i]<=0n);
     }
     let tight=0,positive=0;
     for(let a of N){
       let gap=D*c[a]-dot(y,A.map(r=>r[a]));
       assert(X[a]>=0n&&gap>=0n&&X[a]*gap===0n);
       if(a<R.length){if(!gap)tight++;if(X[a])positive++;}
     }
     assert(dot(X,c)===dot(y,b));
     let val=dot(y,b);
     if(t===0)assert(val>=1000n*D);
     return {V:frac(val,D),components:range(4).map(i=>frac(dot(parts.map(p=>BigInt(p[i])),X.slice(0,R.length)),D)),tight,positive,types:R.length,
       primal:R.flatMap((u,j)=>X[j]?[u.join('')+'='+frac(X[j],D)]:[]),
       dual:y.flatMap((a,i)=>a?[names[i]+'='+frac(a,D)]:[])};
   }
   let k=-1;
   for(let i of J)if(T[i][j]>0n){
     let diff=k<0?-1n:T[i][L-1]*T[k][j]-T[k][L-1]*T[i][j];
     if(diff<0n||(!diff&&B[i]<B[k]))k=i;
   }
   assert(k>=0);pivot(k,j);
 }
}
function run(){let V=profiles();assert(V.length===36);return V.map(v=>({v,Q:range(4).map(t=>solve(v,t))}));}

function seven(){
 // Scale each perturbed mass by 12, then sum over 24 permutations with repetitions.
 const codes=['00002','00011','00020','00030','00122','00131','11111'];
 const v=[2,2,2,2,3],W=[360,160,360,40,360,40,820],D=12*24;
 const dx=[[0,-4,-12,2,0,2,-1],[-6,-24,6,-2,6,-2,-1],[0,-12,0,-6,0,6,-3]];
 function permute(a){if(!a.length)return [[]];return a.flatMap((x,i)=>permute(a.filter((_,j)=>i!==j)).map(p=>[x,...p]));}
 for(let k of range(3))for(let s of [-1,0,1]){
   const R=codes.flatMap((code,i)=>permute(code.slice(0,4).split('').map(Number)).map(p=>[[...p,Number(code[4])],W[i]+s*dx[k][i]]));
   const moment=f=>sum(R.map(([u,w])=>w*f(u)));
   for(let i of I)R.push([I.map(j=>+(i===j)),D*270*v[i]-moment(u=>u[i])]);
   R.push([[0,0,0,0,0],2970*D-moment(u=>1)]);
   assert(R.every(([u,w])=>w>=0&&sum(u)<=5&&u.every((x,j)=>3*x<=5*v[j]&&x<=3)));
   assert(moment(u=>1)===2970*D);
   for(let i of I){
     assert(moment(u=>u[i])===D*270*v[i]);
     for(let j of I)assert(moment(u=>u[i]*(u[j]-(i===j)))===D*20*v[i]*(v[j]-(i===j)));
     for(let t of [2,3,4]){
       let target=t===2?(i===4?1:0):i!==4&&t===3?2:-1;
       assert(moment(u=>u[i]===t?(sum(u)===5?1:-1):0)===(target===k?s*D/(i===4?1:4):0));
     }
   }
   assert(moment(u=>sum(u)<5?6*F(sum(u)):0)===D*(1000-s*[10,30,30][k]));
 }
 return true;
}
function verify(){
 const results=run();
 const v=x=>{let a=x.split('/').map(Number);return a[0]/(a[1]||1);};
 const minima=h=>range(4).map(t=>Math.min(...results.filter(z=>z.v.filter(Boolean).length<=h).map(z=>v(z.Q[t].V))));
 assert(JSON.stringify(minima(5))===JSON.stringify([1000,480,-3000,880]));
 assert([2,3,4,5].every((h,i)=>minima(h)[0]===[2400,2400,1800,1000][i]));
 assert(seven());
 return results;
}

function scanInputs(){
 const R=verify();
 return R.map(o=>({v:o.v,w:o.Q[0].V}));
}
const K=range(25);
function cat(a,b){
 const i=Math.floor(a/5),j=a%5,k=Math.floor(b/5),l=b%5
 if(a===b)return i===j?0:1
 if(i===j&&k===l)return 2
 if(i===j||k===l)return new Set([i,j,k,l]).size===2?3:4
 if(i===k||j===l)return 5
 if(i===l&&j===k)return 6
 return new Set([i,j,k,l]).size===3?7:8
}
const C=[-12,18,0,9,5,-6,-30,-10,10], table=K.map(a=>K.map(b=>C[cat(a,b)]));
function lower(v){
 let z=0;for(let a of K)for(let b of K)z+=v[a]*(v[b]-(a===b))*table[a][b]
 return z
}
function test(t=1){
 let n=0,bad=[],bad2=[],z=0
 function rec(r,start){
 if(r.length<5){for(let j=start;j<25;j++)rec([...r,j],j);return;}
 let m=Array(25).fill(0),x=[0,0,0,0,0],y=[0,0,0,0,0],w=0;
 for(let a of r){x[Math.floor(a/5)]++;y[a%5]++;m[a]++;for(let b of r)w+=table[a][b];w-=table[a][a]}
 let cost=[...x,...y].reduce((s,a)=>s+(a<5?a*(a-1):0),0)
 if(24*cost<w){bad.push([r,w-24*cost]);if(Math.max(...m)<=3)bad2.push([r,w-24*cost])}
 if(24*cost==w)z++
 n++
 }
 rec([],0);return [n,z,bad.length,bad2.length,bad.slice(0,3)]
}
function perms(A){return !A.length?[[]]:A.flatMap((x,i)=>perms(A.filter((_,j)=>i!==j)).map(z=>[x,...z]))}
const P=perms(I)
const U=[0,-167,-20000,716,-107,-575,0,111,-1000,-889,541,666,89,0,250,213,-400,0,-167,-1000,246];
const V2=[-20000,-167,-1000,592,111,-538,0,111,-1000,-889,592,666,100,0,250,111,-470,0,-167,-1000,239];
function DS(n){let p=range(n),r=x=>p[x]===x?x:(p[x]=r(p[x]));return [r,(x,y)=>p[r(x)]=r(y)]}
function groups(X){
 const pp=perms(I),F=X.flat(),[r,join]=DS(625)
 let count=0
 for(let a of pp)for(let b of pp){
   if(a[0]>=2||a[1]>=2||b[0]!=0)continue;
   count++
   let z=K.map(i=>5*a[(i/5)|0]+b[i%5])
   for(let i of K)for(let j of K)join(i*25+j,z[i]*25+z[j])
 }
 for(let i of K)for(let j of K)join(i*25+j,j*25+i)
 let idx=[...new Set(range(625).map(r))],J=range(625).map(k=>idx.indexOf(r(k)))
 let B=idx.map(()=>0)
 for(let i of K)for(let j of K)B[J[25*i+j]]+=F[i]*(F[j]-(i===j))
 return {count,idx,J,B}
}
function checkAll(J,coef,den){
 let n=0,bad=0,worst=1e20
 function rec(start,r){
  if(r.length<5){for(let i=start;i<25;i++)rec(i,[...r,i]);return}
  let x=[0,0,0,0,0],y=[0,0,0,0,0],W=0
  for(let a of r){x[(a/5)|0]++;y[a%5]++;for(let b of r)W+=coef[J[a*25+b]];W-=coef[J[a*25+a]]}
  let cost=0;for(let t of [...x,...y])if(t<5)cost+=t*(t-1)
  n++;worst=Math.min(worst,den*cost-W);if(den*cost<W)bad++;
 }
 rec(0,[]);return [n,bad,worst];
}function compact(X,coef){
 let v=X.flat(),z=0;for(let i of K)for(let j of K)z+=v[i]*(v[j]-(i===j))*coef[i*25+j]
 return z
}

const J=groups(Array.from({length:5},()=>I)).J;
function certify(){
 const a=test();
 assert(a[0]===118755 && a[2]===20 && a[3]===0);
 for(let i of K)if(i%6)assert(20*table[i][i]===360);
 for(let coef of [U,V2]){let [n,b,w]=checkAll(J,coef,1000);assert(n===118755 && b===0 && w===0);}
 for(let k of K)for(let l of K)if(k!==l)assert(J[25*k+l]===J[25*l+k]);
}
function fromFraction(t){let [x,d=1]=t.split('/').map(Number);assert(7%d===0);return 7*x/d}
const V=scanInputs().map(x=>({v:x.v,w:fromFraction(x.w)}));
const price=new Map(V.map(o=>[o.v.join(','),o.w]));
const cap=x=>x<=2?0:x===3?3:x*(x-1);
const base=x=>40*x*x-18*cap(x);
const score=x=>1240*x-140*x*x+18*cap(x);
function assignment(X){
 let dp=[0],back=[];
 for(let i=0;i<5;i++){
  let D=Array(32).fill(-Infinity)
  for(let mask=0;mask<dp.length;mask++)if(dp[mask]>-Infinity){
    for(let j=0;j<5;j++)if(!(mask&(1<<j))){
      let n=mask|(1<<j);D[n]=Math.max(D[n],dp[mask]+score(X[i][j]));
    }
  }
  dp=D
 }
 return dp[31]+X.flat().reduce((q,a)=>q+base(a),-14300)
}
function visit(bound,loose=false){
 let limit=120*7*bound,Q=V.filter(o=>o.w<=limit/2-4*7000);
 let orders=Q.map(o=>[...new Set(P.map(p=>p.map(i=>o.v[i]).join(',')))].map(s=>s.split(',').map(Number)))
 let C=[0,0,0,0,0],R=[],good=[],count=0,comb=0,totals={},min=1e9,example,MP={};
 function rec(start,w){
  let n=R.length;
  if(n===4){
    let z=C.map(a=>11-a);if(z.some(x=>x<0||x>10))return
    let t=z.slice().sort((a,b)=>a-b).join(',');
    let i=Q.findIndex(o=>o.v.join(',')===t);
    if(i<start||w+Q[i].w>limit/2)return
    let X=[...R,z],L=w+Q[i].w,H=0;comb++
    for(let j of I)H+=price.get(X.map(r=>r[j]).sort((a,b)=>a-b).join(','))??Infinity;
    if(L>H||L+H>limit)return
    count++;
    let b=assignment(X),max=Math.max(Math.ceil((L+H)/840),Math.ceil(b/24));
    if(max<min){min=max;example=X.map(r=>[...r])}
    if(b<=24*bound)good.push(X.map(r=>[...r]))
    totals[max]=(totals[max]||0)+1;
    let key=X.map(r=>r.slice().sort((a,b)=>a-b).join('')).join('-')
    MP[key]??=[0,1e9,0];MP[key][0]++;MP[key][1]=Math.min(MP[key][1],b);MP[key][2]=Math.max(MP[key][2],b);
    return
  }
  for(let i=start;i<Q.length;i++){
   if(w+Q[i].w+7000*(4-n)>limit/2)continue;
   outer:for(let r of (loose&&n===0?[Q[i].v]:orders[i])){
    if(!loose&&n&&i===start&&r.join(',')<R[n-1].join(','))continue
    for(let a=0;a<5;a++){
     if(C[a]+r[a]>11)continue outer
     if(!loose&&a&&r[a]<r[a-1]&&R.every(x=>x[a]===x[a-1]))continue outer
    }
    for(let a of I)C[a]+=r[a]
    R.push(r);rec(i,w+Q[i].w);R.pop();
    for(let a of I)C[a]-=r[a]
   }
  }
 }
 rec(0,0)
 return {count,comb,min,example,totals,MP,good}
}
function special(X){
 for(let a of P)for(let b of I){
   let cols=[b,...I.filter(i=>i!==b)];
   let W=a.map(i=>cols.map(j=>X[i][j]));
   let s0=compact(W,J.map(k=>U[k])),s1=compact(W,J.map(k=>V2[k]));
   if(Math.max(s0,s1)>101000)return [s0,s1];
 }
 throw Error("residual case")
}
function proof609(loose=false){
 certify();
 let r=visit(101,loose);
 let residual=r.good.map(X=>[X,special(X)]);
 return {count:r.count,completed:r.comb,groups:r.MP,residual};
}

assert(visit(100,false).count===1794);
console.log(JSON.stringify(proof609(false)));
console.log(JSON.stringify(proof609(true)));
