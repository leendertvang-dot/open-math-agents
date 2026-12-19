'use strict'
// Independent integer enumeration for the R3.H2.R3.H1 inequalities.
const assert=require('node:assert/strict')
let total=0,skip=0,retained=0,checks=0,worst=0
function profile(t) {
  const m=[],p=[]
  const sum=t.reduce((a,b)=>a+b)
  for(let i=0;i<5;i++){
    const side=t[(i+2)%5]+t[(i+4)%5]
    m.push(Math.min(sum-side,side))
    p.push(t[i]*t[(i+1)%5])
  }
  return {m,p}
}
function visit(a){
  total++
  const A=profile(a)
  if(A.p.some((p,i)=>p+2*A.m[i]<=25)){skip++;return}
  const V=[]
  // Mixed-radix encoding enumerates every possible t exactly once.
  const size=a.reduce((n,x)=>n*(x+1),1)
  const t=Array(5).fill(0)
  for(let z=0;z<size;z++){
    let k=z
    for(let i=0;i<5;i++){const b=a[i]+1;t[i]=k%b;k=Math.floor(k/b)}
    const v=profile(t)
    if(v.m.every((m,i)=>m+A.p[i]+A.m[i]>25+v.p[i]))V.push(v)
  }
  retained+=V.length
  for(let j=0;j<V.length;j++)for(let k=0;k<=j;k++){
    checks++
    let b=Infinity
    for(let i=0;i<5;i++)b=Math.min(b,A.p[i]+V[j].m[i]+V[k].m[i]-Math.max(V[j].p[i],V[k].p[i]))
    worst=Math.max(worst,b)
    if(b>25)throw Error(a.toString())
  }
}
function split(a,left){
  if(a.length===4)return visit([...a,left])
  for(let x=0;x<=left;x++)split([...a,x],left-x)
}
split([],23)
console.log({total,skip,retained,checks,worst})
assert.deepEqual([total,skip,retained,checks],[17550,15930,118585,39946710])
