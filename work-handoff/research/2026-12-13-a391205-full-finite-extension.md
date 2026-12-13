# A391205 — full finite extension, 13 December 2026
Research only. GPT-6.2. No lease, no Lean check, no upstream submission.
For every integer 3 <= m < 10^12 with m%10 != 0, at least one of m^1,...,m^14 contains digit 7. Exact C++ computation previously completed; source and results recovered and inspected in this round.
Parent finite odd-unit leaf: oeis-a391205.R1.H1.R3.H1.R1.H1, PR #276081. Recheck exact pending proof and wiki before submission.

## Reproduce
```cpp
#include <iostream>
#include <vector>
#include <cstdint>
#include <array>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std; using boost::multiprecision::cpp_int;
int main(){
 vector<uint64_t>S{0}; uint64_t M=1;
 for(int d=1;d<=12;d++){
  uint64_t Q=10*M;vector<uint64_t>T;array<size_t,10>C{};
  for(auto x:S)for(uint64_t t=0;t<10;t++){
   uint64_t r=x+t*M;if(r%10==0)continue;
   uint64_t v=1;bool ok=true;
   for(int k=1;k<=14;k++){v=(__uint128_t)v*r%Q;if(v/M==7){ok=false;break;}}
   if(ok){T.push_back(r);C[r%10]++;}
  }
  S.swap(T);M=Q;cout<<d<<" "<<S.size();for(int j=1;j<10;j++)cout<<" "<<C[j];cout<<endl;
 }
 array<size_t,15>hist{};size_t bad=0;
 for(auto r:S){if(r<3)continue;cpp_int v=1;int k=1;
  for(;k<=14;k++){v*=r;if(v.str().find('7')!=string::npos){hist[k]++;break;}}
  if(k==15){if(bad<10)cout<<"bad "<<r<<endl;bad++;}
 }
 cout<<"bad="<<bad<<" hist";for(int k=1;k<=14;k++)cout<<" "<<hist[k];cout<<endl;
 return bad?1:0;
}
```
At depth d, every potential counterexample survives because congruences of powers preserve the lower digits and all ten extensions are examined. At depth 12 all admissible full powers are tested. Modular products fit uint128 (10^24 < 2^128). Arbitrary precision is used for full powers.
Output:
```
1 7 1 1 0 1 1 1 0 1 1
2 22 6 3 0 0 5 0 0 2 6
3 92 17 12 0 0 45 0 0 0 18
4 469 37 44 0 0 346 0 0 0 42
5 1589 87 99 0 0 1304 0 0 0 99
6 5783 227 252 0 0 5083 0 0 0 221
7 6601 512 590 0 0 5000 0 0 0 499
8 29484 1257 1393 0 0 25716 0 0 0 1118
9 45850 2970 3331 0 0 37002 0 0 0 2547
10 198724 6934 8275 0 0 177743 0 0 0 5772
11 1005706 15972 19333 0 0 957172 0 0 0 13229
12 3400791 37070 44827 0 0 3288754 0 0 30140
bad=0 hist 0 2354104 948720 94531 3366 50 17 1 0 0 0 0 0 0
```
For the exact registered odd-unit target, prefer the existing smaller 67210-survivor certificate. This wider calculation is supplemental, not a separately claimed accepted proof.
