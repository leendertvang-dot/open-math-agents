#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
int main(int argc,char**argv){
 int L=argc>1?stoi(argv[1]):10000000;
 int N=argc>2?stoi(argv[2]):1000000;
 assert(L>N && N>=1);
 vector<int> p(L+1),dist(L+1,-1), exit12(L+1,-1),exit6(L+1,-1);
 p[1]=1;for(int i=2;i<=L;i++)if(!p[i])for(int j=i;j<=L;j+=i)p[j]=i;
 auto step=[&](int n)->int64_t{return (int64_t)n+n/p[n]+1;};
 int last=1,anchorlen=0;for(int64_t x=1;x<=L;x=step(x)){dist[x]=0;last=x;anchorlen++;}
 for(int n=L;n>=1;n--){int64_t s=step(n);
   if(dist[n]<0 && s<=L && dist[s]>=0)dist[n]=dist[s]+1;
   if(p[n]%12!=1)exit12[n]=0;else if(s<=L && exit12[s]>=0)exit12[n]=exit12[s]+1;
   if(n%6!=5)exit6[n]=0;else if(s<=L && exit6[s]>=0)exit6[n]=exit6[s]+1;
 }
 int failed=0,first=0,mx=0,arg=0,rs6=0,m6=0,a6=0,rs12=0,m12=0,a12=0,ct6=0,ct12=0;
 for(int n=1;n<=N;n++){
   if(dist[n]<0){failed++;if(!first)first=n;}else if(dist[n]>mx){mx=dist[n];arg=n;}
   if(n%6==5){ct6++;if(exit6[n]<0)rs6++;else if(exit6[n]>m6){m6=exit6[n];a6=n;}}
   if(n%12==11){ct12++;if(exit12[n]<0)rs12++;else if(exit12[n]>m12){m12=exit12[n];a12=n;}}
 }
 cout<<"limit "<<L<<" seeds "<<N<<" anchor_terms "<<anchorlen<<" last_anchor "<<last<<" unresolved "<<failed<<" first_unresolved "<<first<<" max_distance "<<mx<<" seed "<<arg<<"\n";
 cout<<"residue5_mod6 cases "<<ct6<<" unresolved "<<rs6<<" max_steps "<<m6<<" seed "<<a6<<"\n";
 cout<<"residue11_mod12 cases "<<ct12<<" unresolved "<<rs12<<" max_steps "<<m12<<" seed "<<a12<<"\n";
}
