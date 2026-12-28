// Test for at least goal edges with at least lo points and at most hi (0 = unbounded).
// Input rows come from kernels.py. For witness tests a single critical family suffices.
// Masks for sets of points. Bits in U index triples, bits in A index fours.
#include <bitset>
#include <cstdint>
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <string>
using namespace std;
using Tri = bitset<64>;
using Four = bitset<256>;
using Rows = vector<unsigned>;
void require(bool ok) { if (!ok) throw runtime_error("invalid input or capacity exceeded"); }
int goal, lo, hi;
long long in_range=0;
long long leaves=0, splits=0, blockers=0, hit=0, pass=0;
int card(Tri a){return int(a.count());}
int card(Four a){return int(a.count());}
long long visits = 0, survivors = 0;

struct Search {
    int w,r,deg[22]={};
    Rows B, Q;
    vector<Tri> apart, omit3;
    vector<Four> meet, omit4;

    bool fits(Tri U, Four A) const{
        const int d=card(U), L=d-2*(r-1);
        if(d<2*r||d+w*L<4*goal||d+card(A)<goal)return false;
        int incidences=d;
        for(int v=0;v<w;v++){
            int u=card(U & omit3[v]), a=card(A & omit4[v]);
            if(u<deg[v]+2*(r-1)||L+u+a<goal)return false;
            incidences+=min(L,d+card(A)-u-a);
        }
        return incidences>=4*goal;
    }
    // Each distinct exterior point gives a disjoint pair, and all cross pairs meet.
    bool enough(Tri U, int need) const {
        if (need<=0) return true;
        for (int i=0; i<int(B.size()); ++i) if(U[i]) {
            if (card(U)<2*need) return false;
            U.reset(i);
            Tri J = U & apart[i];
            for (int j=i+1; j<int(B.size()); ++j) if (J[j])
                if (enough(U & ~(apart[i] | apart[j]),need-1)) return true;
        }
        return false;
    }

    // Here all U meet all A. Every potential covering triple lies in B.
    void internal(Tri U, Four A) const {
        ++splits;
        if(!fits(U,A))return;
        for(int i=0; i<int(B.size()); ++i)
            if ((apart[i] & U).none() && (A & ~meet[i]).none()) {
                ++blockers; return;
            }
        for(int i=0; i<int(Q.size()); ++i) if (A[i])
            for(int j=i+1; j<int(Q.size()); ++j) if (A[j] && !(Q[i]&Q[j])){
                Four X=A; X.reset(i);
                internal(U,X);
                A.reset(j);
                internal(U,A);
                return;
            }
        ++survivors;
    }
    void visit(Tri U, Four A, Tri P={}) const {
        ++visits;
        // A real triple has a disjoint partner. Only delete isolated vertices.
        for (int i=0; i<int(B.size()); ++i)
            if (U[i] && (U & apart[i]).none()) U.reset(i);
        if((P & ~U).any()||!fits(U,A))return;
        // Choose any possible triple that misses at least one possible four.
        int t = -1, largest = 0;
        for (int i=0; i<int(B.size()); ++i) if (U[i]) {
            int cost = int((A & ~meet[i]).count());
            if (cost > largest) { t=i; largest=cost; }
        }
        if(t<0){
            ++leaves;
            // The component count can INCREASE when we remove triples.
            // If it is too small, branch on any undecided triple.
            Tri V=U;
            int c=0;
            while(V.any()){
                if(++c>=r)break;
                int a=0;
                while(!V[a])++a;
                Tri S;S.set(a);
                while(S.any()){
                    V&=~S;
                    Tri R;
                    for(int i=0;i<int(B.size());i++)if(S[i])R|=apart[i];
                    S=R & V;
                }
            }
            if(c>=r){++hit;internal(U,A);return;}
            if(P==U)return;
            int b=0;
            while(!U[b]||P[b])++b;
            Tri drop=U;drop.reset(b);visit(drop,A,P);
            P.set(b);visit(U,A,P);return;
        }
        // P is forced, U is possible. Each P triple already meets all of A.
        // Either t is unused, or every internal edge must meet t.
        Tri smaller = U;
        smaller.reset(t);
        visit(smaller,A,P);P.set(t);
        visit(U,A & meet[t],P);
    }

    void check(const Rows& K) {
        for (unsigned s=1; s<(1u<<w); ++s) {
            int k = int(bitset<32>(s).count());
            if (k!=3 && k!=4) continue;
            bool cover=true;
            for (unsigned e: K) if (!(s & e)) cover=false;
            if (cover) (k==3 ? B : Q).push_back(s);
        }
        require(B.size()<=Tri().size() && Q.size()<=Four().size());
        apart.resize(B.size()); meet.resize(B.size());
        omit3.resize(w); omit4.resize(w);
        Tri U;
        Four A;
        for (int i=0; i<int(B.size()); ++i) {
            U.set(i);
            for (int j=0; j<int(B.size()); ++j) if (!(B[i]&B[j])) apart[i].set(j);
            for (int j=0; j<int(Q.size()); ++j) if (B[i]&Q[j]) meet[i].set(j);
            for (int v=0; v<w; ++v) if (!(B[i]&(1u<<v))) omit3[v].set(i);
        }
        for (int i=0; i<int(Q.size()); ++i) {
            A.set(i);
            for (int v=0; v<w; ++v) if (!(Q[i]&(1u<<v))) omit4[v].set(i);
        }
        r=max(1,lo-w);
        for(unsigned e:K)for(int v=0;v<w;v++)deg[v]+=e>>v&1;
        if (!fits(U,A) || (r>1 && !enough(U,r)))return;
        ++pass;
        visit(U,A);
    }
};
int main(int argc, char **argv) {
    require(argc==4);
    lo=stoi(argv[1]); hi=stoi(argv[2]); goal=stoi(argv[3]);
    require(0<=lo && lo<=64 && (!hi || lo<=hi) && goal>0 && goal<=256);
    int m,count=0;
    while ((cin >> ws) && cin.peek()!=EOF) {
        Search s;
        require(bool(cin>>m>>s.w) && m>0 && m<64 && 4<=s.w && s.w<=20);
        Rows K(m);
        for (auto& e: K)
            require(bool(cin>>e) && e<(1u<<s.w) && bitset<32>(e).count()==4);
        // x has positive degree and lies outside W, so at least w+1 points occur.
        if(!hi || s.w<hi){++in_range;s.check(K);}
        ++count;
    }
    require(cin.eof() && count>0);
    cout<<"lo "<<lo<<" hi "<<hi<<" target "<<goal<<" kernels "<<count
        <<" considered "<<in_range<<" passed "<<pass<<" visits "<<visits
        <<" leaves "<<leaves<<" enough_components "<<hit<<" internal "<<splits
        <<" triple_covers "<<blockers<<" survivors "<<survivors<<endl;
}
