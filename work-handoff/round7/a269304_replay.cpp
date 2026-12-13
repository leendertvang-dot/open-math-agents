#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
int main(){const int L=10000000,N=1000000;vector<int> s(L+1),g(L+1),hit(L+1,-1);g[1]=1;for(int p=2;p<=L;p++)if(!s[p])for(int j=p;j<=L;j+=p)if(!s[j])s[j]=p;for(int n=2;n<=L;n++)g[n]=(s[n]==n?n:g[n/s[n]]);auto f=[&](int n){return n+n/g[n]+1;};for(int n=1;n<=L;n=f(n))hit[n]=0;int maxd=0,max6=0,max12=0;
for(int n=1;n<=N;n++){int x=n;vector<int> trail;while(x<=L&&hit[x]<0){trail.push_back(x);x=f(x);}assert(x<=L&&hit[x]>=0);int d=hit[x];for(auto it=trail.rbegin();it!=trail.rend();it++)hit[*it]=++d;maxd=max(maxd,hit[n]);if(n%6==5){int t=0;for(x=n;x<=L&&x%6==5;x=f(x)){++t;}assert(x<=L);max6=max(max6,t);}if(n%12==11){int t=0;for(x=n;x<=L&&g[x]%12==1;x=f(x)){++t;}assert(x<=L);max12=max(max12,t);}}
assert(maxd==656&&max6==11&&max12==7);cout<<"Independent smallest-prime sieve + forward replay: 1000000 seeds passed; maxima "<<maxd<<" "<<max6<<" "<<max12<<"\n";}
