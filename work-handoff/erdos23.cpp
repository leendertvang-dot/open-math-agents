// Exhaustive verifier; not a formal Lean proof.
#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
using namespace std;
using A=array<int,5>;
int m(A v,int i){return min(v[i]+v[(i+1)%5]+v[(i+3)%5],v[(i+2)%5]+v[(i+4)%5]);}
int p(A v,int i){return v[i]*v[(i+1)%5];}
int main(){
long long n=0,skip=0,ret=0,pairs=0;
for(int x=0;x<=23;x++)for(int y=0;y<=23-x;y++)for(int z=0;z<=23-x-y;z++)for(int w=0;w<=23-x-y-z;w++){
A a={x,y,z,w,23-x-y-z-w};n++;
bool easy=false;
for(int i=0;i<5;i++)if(p(a,i)+2*m(a,i)<=25)easy=true;
if(easy){skip++;continue;}
vector<A> v;
for(int b=0;b<=a[0];b++)for(int c=0;c<=a[1];c++)for(int d=0;d<=a[2];d++)for(int e=0;e<=a[3];e++)for(int f=0;f<=a[4];f++){
A t={b,c,d,e,f};bool keep=true;
for(int i=0;i<5;i++)if(p(a,i)+m(t,i)+m(a,i)-p(t,i)<=25)keep=false;
if(keep)v.push_back(t);
}
ret+=v.size();
for(size_t j=0;j<v.size();j++)for(size_t k=j;k<v.size();k++){
pairs++;bool ok=false;
for(int i=0;i<5;i++)if(p(a,i)+m(v[j],i)+m(v[k],i)<=25+max(p(v[j],i),p(v[k],i)))ok=true;
if(!ok){cerr<<"COUNTEREXAMPLE"<<endl;return 1;}
}
}
cout<<n<<" "<<skip<<" "<<ret<<" "<<pairs<<endl;
}
