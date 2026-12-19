// Node 22+. These tests certify bounded observations only.
'use strict'
const check = require('node:assert/strict')
function sieve(n) {
  const c=new Uint8Array(n+1);c[0]=c[1]=1
  for(let i=2;i*i<=n;i++)if(!c[i])for(let j=i*i;j<=n;j+=i)c[j]=1
  return c
}
function goldbach(){
  const c=sieve(2000000), ps=[]
  for(let i=2;i<=1415;i++)if(!c[i])ps.push(i)
  let worst=0,at=0
  for(let k=31637;k<=1000000;k++){
    const p=ps.find(p=>p*p<2*k-2&&!c[2*k-p])
    if(k===31637){check.equal(p,undefined);continue}
    check.ok(p)
    if(p>worst){worst=p;at=k}
  }
  console.log('A307818 31638..1000000 max least witness',worst,at)
}
function missing(){
  const a=new Uint32Array(100000000);a.set([2,3])
  const candidates=[];let mx=3
  for(let n=2;n<a.length;n++){
    const x=a[n-1]%n,y=a[n-2]%n,v=a[x]+a[y]
    if(v>=2**32||v<4||((v===4)!==(x===0&&y===0))||v===4)throw Error(String(n))
    if(!y)candidates.push(n)
    a[n]=v;mx=Math.max(mx,v)
    if(n===19999999||n===99999999)console.log('A308818 prefix',n+1,'max',mx,'eligible',candidates.join(','))
  }
}
function greedy(){
  // The next selected number is among the first 30 gaps: 1+popcount stays below 30 here.
  const q=Array.from({length:30},(_,i)=>i+1)
  let x=0,last=30,j=0
  const position=[]
  for(let i=1;i<=2**24+48;i++){
    let b=x,c=0;while(b){b&=b-1;c++}
    if(c>q.length)throw Error('window')
    x=q.splice(Math.max(0,c-1),1)[0];q.push(++last)
    if(!(x&(x-1)))position[Math.log2(x)]=i
  }
  for(let e=3;e<=24;e++)check.ok(position[e]>0&&position[e]<2**e+2*e)
  console.log('A357993 positions (e=0..24)',position.join(','))
}
function digits(){
  const used=new Uint8Array(100000000),big=new Set(),next=Array(110).fill(0)
  const mark=x=>x<used.length?used[x]=1:big.add(x)
  const taken=x=>x<used.length?used[x]:big.has(x)
  const c=sieve(10000000)
  let x=1,last=0,mx=0,missing=1
  mark(x)
  for(let i=2;i<=10000000;i++){
    let d=1;while(x){d+=x%10;x=Math.floor(x/10)}
    x=next[d]+d;while(taken(x))x+=d
    next[d]=x;mark(x);mx=Math.max(mx,x)
    if(x===d&&!c[x]){check.ok(last<x);last=x}
  }
  while(taken(missing))missing++
  console.log('A380494 10^7 terms, maximum, first missing, last prime',mx,missing,last)
}
function lpf(){
  const n=1e7, g=new Int32Array(n+1), h=new Int32Array(n+1).fill(-1)
  g[1]=1
  for(let p=2;p<=n;p++)if(g[p]===0)for(let k=p;k<=n;k+=p)g[k]=p
  const step=i=>i+Math.trunc(i/g[i])+1
  let count=0,last=0
  for(let i=1;i<=n;i=step(i)){count++;last=i;h[i]=0}
  let max=[0,0,0],arg=[0,0,0]
  function record(j,x,i){if(x>max[j]){max[j]=x;arg[j]=i}}
  for(let i=1;i<=1e6;i++){
    let path=[],x=i
    while(x<=n&&h[x]<0){path.push(x);x=step(x)}
    check.ok(x<=n)
    let d=h[x];while(path.length)h[path.pop()]=++d
    record(0,d,i)
    if(i%6===5){let t=0;for(x=i;x<=n&&x%6===5;x=step(x))t++;check.ok(x<=n);record(1,t,i)}
    if(i%12===11){let t=0;for(x=i;x<=n&&g[x]%12===1;x=step(x))t++;check.ok(x<=n);record(2,t,i)}
  }
  console.log('A269304 anchor size/last, maxima, seeds',count,last,max,arg)
}
function gcdTest(){
  const a=new Float64Array(16000)
  for(let r=4;r<=250;r++)for(let v=1;v<=40;v++){
    a[0]=v
    for(let i=1;i<a.length;i++){
      let x=a[i-1],y=i+1
      while(y){let t=x%y;x=y;y=t}
      a[i]=x===1?a[i-1]+i+1+r:a[i-1]/x
    }
    for(let t=1;t<=512;t++){
      let b=a.length-1
      while(b>=a.length-21-2*t&&a[b]+a[b-2*t]===2*a[b-t])b--
      if(b<a.length-21-2*t)throw Error([r,v,t].join())
    }
  }
  console.log('A262922 9880 length-16000 trajectories, no tested periods 1..512 in the final window')
}
goldbach();greedy();digits();lpf();missing();gcdTest()
