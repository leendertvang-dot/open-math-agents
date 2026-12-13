// A324296, independent C++17 audit and extension to 10^11.
// AI assistance: ChatGPT GPT-6.2. Exact finite search, not Lean verified.
// Compile: g++ -O3 -std=c++17 a324296-suffix-audit.cpp -o audit
// Run: ./audit
// For a d-digit base all positive powers have at least d digits.
// A repeated adjacent pair in the last d digits is therefore genuine.
// A residue eliminated at any level cannot have an uneliminated lift.
// Full exact powers are checked for every remaining d-digit base.
// No unsigned overflow in modular products: use __uint128_t.
// Full powers use arbitrary precision cpp_int.
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <boost/multiprecision/cpp_int.hpp>
using U=uint64_t;
using W=__uint128_t;
using boost::multiprecision::cpp_int;
int witness(U x){
    cpp_int p=1;
    for(int k=1;k<=16;k++){
        p*=x;
        auto s=p.str();
        for(size_t j=1;j<s.size();j++)if(s[j]==s[j-1])return k;
    }
    return 0;
}
int main(){
    std::vector<U> v{0}; U mod=1,total=0;
    for(int d=1;d<=11;++d){
        U M=mod*10;
        std::vector<U>w;
        std::array<U,10>hist{};
        std::array<U,17>ks{};
        for(U r:v)for(U i=0;i<10;++i){
            U x=r+i*mod,y=1; bool bad=false;
            for(int k=1;k<=16;++k){
                y=(W)y*x%M;
                if(d>1 && y/mod==y/(mod/10)%10){bad=true;break;}
            }
            if(!bad){
                w.push_back(x); ++hist[x%10];
                if(x>=mod && x>=2){
                    int k=witness(x);
                    if(!k){std::cout<<"COUNTEREXAMPLE "<<x<<std::endl;return 1;}
                    ++ks[k]; ++total;
                }
            }
        }
        std::cout<<d<<" "<<w.size()<<" last digits:";
        for(U h:hist)std::cout<<" "<<h;
        std::cout<<" | full witnesses:";
        for(int k=1;k<=16;k++)std::cout<<" "<<ks[k];
        std::cout<<std::endl;
        v.swap(w);mod=M;
    }
    std::cout<<"Total full checks "<<total<<std::endl;
}
// ACTUAL RUN, d / suffix survivors / final-digit histogram (0..9):
// 1 10 1 1 1 1 1 1 1 1 1 1
// 2 50 0 6 4 7 2 9 9 6 2 5
// 3 96 0 4 8 8 4 45 10 6 4 7
// 4 482 0 6 8 20 8 383 22 16 8 11
// 5 2475 0 5 11 39 55 2204 96 27 11 27
// 6 16750 0 7 86 74 175 15993 251 36 86 42
// 7 32032 0 21 61 141 106 31234 263 64 61 81
// 8 92215 0 44 111 262 284 90458 669 130 111 146
// 9 304592 0 82 451 524 641 300405 1503 242 451 293
// 10 1189594 0 142 950 987 1155 1181807 2651 457 950 495
// 11 2663199 0 276 1635 1849 2150 2648989 4891 874 1635 900
// At d=11, full witnesses: k=2:1613044, k=3:704678,
// k=4:76341, k=5:2783, k=6:27. Total across d<=11: 3871317.
// No counterexample for 2 <= m < 10^11. Earlier d<=10 counts reproduced.
// A324296 remains open. PRs #176381 and #215527 concern related results.
// No live lease, no claim of novelty or checked formal proof.
