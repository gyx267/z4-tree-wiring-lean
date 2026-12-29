// AI-developed independent all-profile census. C++17, no external libraries.
// A,B,C are terminals; X,Y,Z are helpers. One slot per unordered vertex pair.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using Mask = unsigned;
using Label = std::array<int,6>;
static std::vector<Mask> two, three;
static std::vector<std::string> critical;
static std::uint64_t total, fail_two, fail_three, binary;
static long long hist[28]{};

static void require(bool ok) {
    if (!ok) throw std::runtime_error("census consistency check failed");
}
static Mask cut(const Label& c) {
    int e = 0;
    Mask ans = 0;
    for (int u=0;u<6;u++) for (int v=u+1;v<6;v++,e++)
        if (c[u]!=c[v]) ans |= 1u<<e;
    return ans;
}
static void parts() {
    for (int b=0;b<2;b++) for (int c=0;c<2;c++) if (b||c)
        for (int x=0;x<2;x++) for (int y=0;y<2;y++) for (int z=0;z<2;z++)
            two.push_back(cut({0,b,c,x,y,z}));
    for (int x=0;x<3;x++) for (int y=0;y<3;y++) for (int z=0;z<3;z++)
        three.push_back(cut({0,1,2,x,y,z}));
    require(two.size()==24 && three.size()==27);
    require(std::set<Mask>(two.begin(),two.end()).size()==24);
    require(std::set<Mask>(three.begin(),three.end()).size()==27);
    auto bysize=[](Mask a,Mask b){return __builtin_popcount(a)<__builtin_popcount(b);};
    std::sort(two.begin(),two.end(),bysize);
    std::sort(three.begin(),three.end(),bysize);
}
// active is the set of edges of dimension >=2. high is the subset of width 4.
// For each cut the true product is 2^lanes * (3/2)^t with t in {0,1,2}.
static inline void count(Mask active,Mask high,Mask trits) {
    total++;
    Mask both=active|(high<<15);
    for (auto cut:two) {
        if (__builtin_popcount(both & (cut|(cut<<15))) < 2) {fail_two++;return;}
    }
    int nbad=0;
    for (auto cut:three) {
        int lanes=__builtin_popcount(both & (cut|(cut<<15)));
        if (lanes>=4) continue;
        if (lanes!=3 || (cut&trits)!=trits) {fail_three++;return;}
        nbad++;
    }
    if (!nbad) {binary++;return;}
    hist[nbad]++;
    std::string d;
    for (Mask m=1;m<(1u<<15);m<<=1)
        d += (high&m)?'4':(trits&m)?'3':(active&m)?'2':'1';
    critical.push_back(d);
}
// The two trit slots are chosen first, then all subsets of the other 13 slots
// are made active. Every subset of those active slots may be doubled.
int main(int argc,char **argv){
    if (argc!=2) {std::cerr<<"usage: census OUTPUT.txt\n";return 2;}
    parts();
    for (int u=0;u<15;u++) for (int v=u+1;v<15;v++) {
        Mask trits=(1u<<u)|(1u<<v);
        Mask other=((1u<<15)-1)^trits;
        for (Mask m=other;;m=(m-1)&other) {
            for (Mask h=m;;h=(h-1)&m) {
                count(m|trits,h,trits);
                if (!h) break;
            }
            if (!m) break;
        }
    }
    std::uint64_t expected=105;
    for (int i=0;i<13;i++) expected*=3;
    require(total==expected && total==fail_two+fail_three+binary+critical.size());
    std::sort(critical.begin(),critical.end());
    require(std::adjacent_find(critical.begin(),critical.end())==critical.end());
    std::ofstream out(argv[1]);
    for(auto& s:critical) out<<s<<'\n';
    out.close();
    require(bool(out));
    std::cout<<"All labeled width profiles (15 pairs, two trits): "<<total
             <<"\nFail a two-block cut: "<<fail_two
             <<"\nPass two-block cuts but fail a three-block cut: "<<fail_three
             <<"\nPass all cuts and binary baseline: "<<binary
             <<"\nPass all cuts but fail binary baseline: "<<critical.size()<<'\n';
    for(int n=1;n<=27;n++) if(hist[n]) std::cout<<"Critical profiles with "<<n<<" bad partitions: "<<hist[n]<<'\n';
}
