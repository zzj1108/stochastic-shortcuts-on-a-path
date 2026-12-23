"use strict";
// Independent verifier for study 609. Integer arithmetic throughout.
const dual=[[[0,0,0,1,10],"2400",["M34=12"]],[[0,0,0,2,9],"3800",["M33=-13","M34=12"]],[[0,0,0,3,8],"4680",["M33=-9","M34=12"]],[[0,0,0,4,7],"4480",["M34=8"]],[[0,0,0,5,6],"4800",["M34=8"]],[[0,0,1,1,9],"3600",["M23=-36","M24=12","M34=12"]],[[0,0,1,2,8],"3800",["M23=-36","M24=12","M33=-13","M34=12"]],[[0,0,1,3,7],"4080",["M23=9","M24=-3","M33=-9","M34=12"]],[[0,0,1,4,6],"3840",["M23=-12","M24=8","M34=8"]],[[0,0,1,5,5],"3600",["M23=8","M24=-12","M34=8"]],[[0,0,2,2,7],"3440",["M22=-1","M23=-12","M24=8","M33=-1","M34=8"]],[[0,0,2,3,6],"3440",["M22=-4","M23=9","M24=-3","M33=-9","M34=12"]],[[0,0,2,4,5],"2840",["M22=1","M23=-10","M24=6","M34=8"]],[[0,0,3,3,5],"3000",["M22=-9","M23=12","M24=7","M33=-9","M34=7","M44=-3"]],[[0,0,3,4,4],"2760",["M22=-9","M23=12","M24=12","M34=-6"]],[[0,1,1,1,8],"3600",["M12=-36","M13=-36","M14=12","M23=-36","M24=12","M34=12"]],[[0,1,1,2,7],"3240",["M12=-12","M13=-12","M14=8","M23=-12","M24=8","M33=-1","M34=8"]],[[0,1,1,3,6],"3240",["M12=-18","M13=9","M14=-3","M23=9","M24=-3","M33=-9","M34=12"]],[[0,1,1,4,5],"2640",["M12=8","M13=8","M14=-12","M23=-12","M24=8","M34=8"]],[[0,1,2,2,6],"2800",["M12=-12","M13=-12","M14=8","M22=-1","M23=-12","M24=8","M33=-1","M34=8"]],[[0,1,2,3,5],"2360",["M12=-18","M13=9","M14=-3","M22=-4","M23=9","M24=-3","M33=-9","M34=12"]],[[0,1,2,4,4],"1960",["M12=8/3","M13=14/3","M14=-6","M22=1","M23=-6","M24=14/3","M34=20/3"]],[[0,1,3,3,4],"2040",["M12=7","M13=7","M14=-18","M22=-9","M23=12","M24=7","M33=-9","M34=7","M44=-3"]],[[0,2,2,2,5],"1800",["M11=1","M12=-8","M13=-8","M14=6","M22=1","M23=-8","M24=6","M33=1","M34=6"]],[[0,2,2,3,4],"1800",["M11=1/2","M12=-9","M13=23/2","M14=-13/2","M22=1/2","M23=23/2","M24=-13/2","M33=-9","M34=12"]],[[0,2,3,3,3],"2000",["M11=-4","M12=-3","M13=-3","M14=-3","M22=-9","M23=12","M24=12","M33=-9","M34=12","M44=-9"]],[[1,1,1,1,7],"3040",["M01=-12","M02=-12","M03=-12","M04=8","M12=-12","M13=-12","M14=8","M23=-12","M24=8","M34=8"]],[[1,1,1,2,6],"2600",["M01=-12","M02=-12","M03=-12","M04=8","M12=-12","M13=-12","M14=8","M23=-12","M24=8","M33=-1","M34=8"]],[[1,1,1,3,5],"2160",["M01=-18","M02=-18","M03=9","M04=-3","M12=-18","M13=9","M14=-3","M23=9","M24=-3","M33=-9","M34=12"]],[[1,1,1,4,4],"12960/7",["M01=-24/7","M02=-24/7","M03=6/7","M04=6/7","M12=-24/7","M13=6/7","M14=6/7","M23=6/7","M24=6/7","M34=36/7"]],[[1,1,2,2,5],"1600",["M01=8","M02=-12","M03=-12","M04=8","M12=8","M13=8","M14=-12","M22=-1","M23=-12","M24=8","M33=-1","M34=8"]],[[1,1,2,3,4],"1600",["M01=-9","M02=-9","M03=23/2","M04=-13/2","M12=-9","M13=23/2","M14=-13/2","M22=1/2","M23=23/2","M24=-13/2","M33=-9","M34=12"]],[[1,1,3,3,3],"1800",["M01=-18","M02=-3","M03=-3","M04=-3","M12=-3","M13=-3","M14=-3","M22=-9","M23=12","M24=12","M33=-9","M34=12","M44=-9"]],[[1,2,2,2,4],"1080",["M01=-8","M02=-8","M03=4","M04=6","M11=1","M12=-8","M13=4","M14=6","M22=1","M23=4","M24=6","M33=1","M34=-6"]],[[1,2,2,3,3],"1000",["M01=-18","M02=-18","M03=7","M04=7","M11=-4","M12=-18","M13=7","M14=7","M22=-4","M23=7","M24=7","M33=-9","M34=12","M44=-9"]],[[2,2,2,2,3],"1000",["M00=1","M01=-8","M02=-8","M03=-8","M04=12","M11=1","M12=-8","M13=-8","M14=12","M22=1","M23=-8","M24=12","M33=1","M34=12","M44=-9"]]];
const check=b=>{if(!b)throw Error("failed")};
const range=n=>[...Array(n).keys()],S=range(5),F=x=>x*(x-1),f=x=>x===5?0:F(x);
const total=A=>A.reduce((a,b)=>a+b,0);
function rat(s,k){const [a,b=1]=s.split('/').map(Number);check(k%b===0);return k*a/b}
const tag=r=>r.slice().sort((a,b)=>a-b).join('');
let prices=new Map(),Nrow=0;
for(const [v,t,forms] of dual){
 const w=rat(t,7),q=forms.map(s=>[+s[1],+s[2],rat(s.split('=')[1],42)]);
 const cost=u=>total(q.map(([i,j,z])=>z*u[i]*(u[j]-(i===j))));
 check(total(v)===11 && v[4]<11 && S.every(i=>v[i]>=0&&(!i||v[i]>=v[i-1])));
 check(20*cost(v)===6*w);
 check(w>=({2:2400,3:2400,4:1800,5:1000}[v.filter(Boolean).length])*7);
 function types(u){
  const r=total(u);
  if(u.length===5){
   const adjust=total(u.map((a,i)=>f(a)*(v[i]===2?5:v[i]===3?15:6)));
   check(cost(u)<=42*(6*f(r)+(r===5?adjust:-adjust)));
   Nrow++;return
  }
  for(let x=0;x+r<=5&&3*x<=5*v[u.length];x++)types([...u,x]);
 }
 types([]);prices.set(tag(v),w);
}
let Nprof=0;
for(let a=0;a<=2;a++)for(let b=a;b<=5;b++)for(let c=b;c<=5;c++)for(let d=c;d<=5;d++){
 let e=11-a-b-c-d;if(e>=d&&e<11){check(prices.has(tag([a,b,c,d,e])));Nprof++;}
}
check(Nprof===36&&prices.size===36);
// h=2 with exchange 1. 18 times the dual from 607.
let bs={},oc=0,Ntwo=0,lossRows={},low={},mcount=0;
for(let p=0;p<=1;p++)for(let q=0;q<=1;q++)for(let x=0;x<=5;x++)for(let y=0;y<=5;y++)
for(let a=0;a<=5;a++)for(let b=0;b<=5;b++){
 const c=5-x-y-p-q-a-b;if(c<0)continue;
 const cost=f(x+p)+f(y+q)+f(x+q)+f(y+p)+2*(f(a)+f(b)+f(c));
 const z=180-100*(x+y)-140*(p+q)+16*(F(x)+F(y))+20*x*y+40*p*q+96*(x+y)*(p+q)-9*(F(a)+F(b)+F(c));
 check(18*cost>=z);Ntwo++;
 const t=x+y+p+q, slack=3*cost-2*t*(5-t)-(14*t-34)*(p+q)+12*x*y;
 const r=x+y,F0=f(a)+f(b)+f(c);
 const residual=(x===5||y===5||((x===4||y===4)&&p+q===1))?0:F(x)+F(y);
 const margin=3*cost-4*r+8*(p+q)+F(x)+F(y)+8*x*y-10*r*(p+q)-4*F0;
 check(margin>=3*residual);
 if(residual>=6)check(margin>20);
 if(Math.max(a,b,c)===4)check(margin>=20&&(margin!==20||r===1));
 if(Math.max(a,b,c)===3)check(margin>=8);
 if(b===c&&b<=1){
   const h=slack-20*(p+q)*(a-b);
   check(h>=-14*a*(5-a)+(32*a+24)*b);
   low[b+','+a]=Math.min(low[b+','+a]??Infinity,h);mcount++;
 }
 if(b===0||b===1||b===5){let z=b===5?0:b,w=a+c-z,ss=slack-20*(p+q)*(w-z)+14*w*(5-w)-(32*w+24)*z+12*(a-z)*(c-z);
 check(ss>=0);oc++;bs[z+','+(a+c)]=Math.min(bs[z+','+(a+c)]??Infinity,ss);
}
if(slack<0){
   const key=[Math.min(x,y),Math.max(x,y),p,q,...[a,b,c].sort((a,b)=>b-a)].join('');
   lossRows[key]=slack;
 }
 check(slack>=0||p*q===1&&(t===3||t===4)&&slack>=-16);
}
check(180*2970-100*5400-140*540+16*3600+20*2000+40*20+96*800-9*6600===290*120);
// d>=2 uses a direct inequality for the four active cells.
function fee(x,y,p,q){return f(x+p)+f(y+q)+f(x+q)+f(y+p)}
for(let x=0;x<=5;x++)for(let y=0;y+x<=5;y++)for(let p=0;p+y+x<=5;p++)for(let q=0;q+p+y+x<=5;q++)
 check(4*fee(x,y,p,q)>=8*(x+y)*(p+q)-8*(F(p)+F(q)));
for(let d=2;d<=5;d++)check(8*d*(11-d)-4*F(d)>=136);
// 21 representatives and coefficients. Canonical label via equality patterns.
const reps=[[0,0,0,-20000],[0,1,-167,-167],[0,5,-20000,-1000],[0,6,716,592],[0,10,-107,111],[0,11,-575,-538],[1,1,0,0],[1,2,111,111],[1,6,-1000,-1000],[1,7,-889,-889],[1,10,541,592],[1,11,666,666],[1,12,89,100],[10,10,0,0],[10,11,250,250],[10,15,213,111],[10,16,-400,-470],[11,11,0,0],[11,12,-167,-167],[11,16,-1000,-1000],[11,17,246,239]];
function orbit(a,b){
 let i=Math.trunc(a/5),j=a%5,k=Math.trunc(b/5),l=b%5;
 return [(i<2)+(k<2),+(i===k),+(j===0)+(l===0),+(j===l),(i<2&&j===0?1:0)+(k<2&&l===0?1:0)].join('.');
}
const map=new Map(reps.map(z=>[orbit(z[0],z[1]),z.slice(2)]));
check(map.size===21);
const K=range(25),A=K.map(a=>K.map(b=>{
 let i=a/5|0,j=a%5,k=b/5|0,l=b%5,d=i===j,e=k===l;
 let z=a===b?(d?-12:18):d&&e?0:d||e?(i===k||i===l||j===k||j===l?9:5):
 i===k||j===l?-6:i===l&&j===k?-30:i===l||j===k?-10:10;
 return [z,...map.get(orbit(a,b))];
}));
function price(u){
 const t=[0,0,0],pos=K.filter(i=>u[i]);
 for(let i of pos)for(let j of pos){
   const k=u[i]*(u[j]-(i===j)),p=A[i][j];
   for(let h=0;h<3;h++)t[h]+=k*p[h];
 }
 return t;
}
let hits=[0,0,0],tested=0;
let u=Array(25).fill(0);
function local(a,n){
 if(n===0){
  const cost=total(S.map(i=>f(total(S.map(j=>u[i*5+j])))+f(total(S.map(j=>u[i+j*5])))));
  const P=price(u),err=K.some(i=>i%6!==0&&u[i]===5);
  const slack=[24*cost+(err?360:0)-P[0],1000*cost-P[1],1000*cost-P[2]];
  slack.forEach((x,i)=>{check(x>=0);if(!x)hits[i]++});
  tested++;return;
 }
 if(a===25)return;
 for(let k=0;k<=n;k++){u[a]=k;local(a+1,n-k)}
 u[a]=0;
}
local(0,5);check(tested===118755);
const perms=[];
for(let k=0;k<3125;k++){
 let p=S.map(i=>Math.trunc(k/(5**i))%5);
 if(new Set(p).size===5)perms.push(p);
}
check(perms.length===120);
const cap=x=>x<3?0:x===3?3:F(x);
const transpose=X=>S.map(j=>X.map(z=>z[j]));
let regression=0,candidate=0,reject=0,live=new Map(),classes=new Map(),early=0,profiles=0,byRows=new Map();
function canonical(X){
 // Permute the rows and sort column strings. Account for transpose.
 let best='Z';
 for(let M of [X,transpose(X)])for(let p of perms){
   let s=M.map(row=>p.map(j=>row[j]).join('')).sort().join('/');
   if(s<best)best=s;
 }
 return best;
}
function analyze(X,t){
 candidate++;
 const R=X.flat(),squares=total(R.map(x=>x*x)),base=40*squares-14300-18*total(R.map(cap));
 let best=-Infinity;
 for(let p of perms){
  let score=0;
  for(let i=0;i<5;i++){let x=X[i][p[i]];score+=1240*x-140*x*x+18*cap(x)}
  if(base+score>best)best=base+score;
 }
 const id=canonical(X);
 check(!classes.has(id)||classes.get(id)===best);
 classes.set(id,best);
 if(!byRows.has(t))byRows.set(t,[0,Infinity,0]);
 const v=byRows.get(t);v[0]++;v[1]=Math.min(best,v[1]);v[2]=Math.max(best,v[2]);
 if(best>2424){reject++;return}
 let sup=[-Infinity,-Infinity];
 for(let i=0;i<4;i++)for(let j=i+1;j<5;j++)for(let k of S){
  let r=[i,j,...S.filter(h=>h!==i&&h!==j)],c=[k,...S.filter(h=>h!==k)];
  const Y=r.flatMap(a=>c.map(b=>X[a][b]));
  const [z,s,t]=price(Y);
  check(z===1240*total(S.map(a=>Y[6*a]))-140*total(S.map(a=>Y[6*a]**2))+40*squares-14300);
  sup[0]=Math.max(sup[0],s);sup[1]=Math.max(sup[1],t);
 }
 check(Math.max(...sup)>101000);
 live.set(id,[best,...sup]);
}
// Build columns, in lexicographic order, from prescribed row bags.
const affordable=dual.filter(([r])=>prices.get(tag(r))<=14420).map(([r])=>r);
function fill(rows,L){
 profiles++;
 const bags=rows.map(r=>range(6).map(t=>r.filter(k=>k===t).length));
 const t=rows.map(tag).join('-'),cols=[];
 function extend(c,i,left,limit,H){
  if(i===5){
    if(left)return;
    const h=H+prices.get(tag(c));
    const n=4-cols.length;
    if(h+L+7000*n>84840)return;
    if(!n){
      early++;
      if(h>=L&&h+L<=84000)regression++;
      if(h>=L)analyze(transpose([...cols,c]),t);
    }else{
      cols.push(c);extend([],0,11,true,h);cols.pop();
    }
    return;
  }
  const lo=limit?cols[cols.length-1][i]:0;
  for(let x=lo;x<=5&&x<=left;x++)if(bags[i][x]){
    bags[i][x]--;
    extend([...c,x],i+1,left-x,limit&&x===lo,H);
    bags[i][x]++;
  }
 }
 extend([],0,11,false,0);
}
function choose(rows,k,L){
 if(rows.length===5){fill(rows,L);return}
 for(let i=k;i<affordable.length;i++){
   const r=affordable[i],w=L+prices.get(tag(r));
   if(w+7000*(4-rows.length)<=42420)choose([...rows,r],i,w);
 }
}
choose([],0,0);
check(regression===4991);
const result={bs,oc,low,mcount,lossRows,Nrow,Ntwo,Nprof,hits,tested,profiles,early,candidate,reject,orbits:classes.size,live:Object.fromEntries(live),byRows:Object.fromEntries(byRows)};

const benchmark=[[1,2,2,3,3],[2,2,3,2,2],[2,3,2,2,2],[3,2,2,2,2],[3,2,2,2,2]];
function boundary(X) {
 check(JSON.stringify(X)===JSON.stringify(transpose(X))&&X.every(r=>prices.get(tag(r))===7000));
 let common=-Infinity,pair=-Infinity,third=-Infinity;
 for (let p of perms) {
  let v=X.flatMap(row=>p.map(j=>row[j]));
  const c=price(v)[0]-18*total(v.map((x,i)=>i%6?cap(x):0));
  common=Math.max(common,c);
 }
 for (let i=0;i<4;i++)for(let j=i+1;j<5;j++)for(let k of S){
   let rows=[i,j,...S.filter(x=>x!==i&&x!==j)],cols=[k,...S.filter(x=>x!==k)];
   let [w,b,c]=price(rows.flatMap(a=>cols.map(z=>X[a][z])));
   pair=Math.max(pair,b);third=Math.max(third,c);
 }
 return [common,pair,third];
}
result.boundary=boundary(benchmark);
check(result.boundary.join(',')==='2432,-22608,20344');
check(result.orbits===628&&Object.keys(result.live).length===5&&result.candidate===5405);
check(JSON.stringify(result.lossRows)==='{"1111100":-16,"0111200":-4,"0111110":-16,"0211100":-16}');

console.log(JSON.stringify(result));
