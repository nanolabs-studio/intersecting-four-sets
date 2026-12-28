// Read the kernels printed by kernels.py. Test the existence of 43 edges.
// Masks for sets of points. Bits in U index triples, bits in A index fours.
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <string>
#include <cstdio>
using namespace std;
using Tri = bitset<64>;
using Four = bitset<256>;
using Rows = vector<unsigned>;
void require(bool ok) { if (!ok) throw runtime_error("invalid input or capacity exceeded"); }
int goal = 43;
long long visits = 0, survivors = 0;

struct Search {
    int w;
    Rows B, Q;
    vector<Tri> apart, omit3;
    vector<Four> meet, omit4;

    void visit(Tri U, Four A) const {
        ++visits;
        // A real triple has a disjoint partner. Only delete isolated vertices.
        for (int i=0; i<int(B.size()); ++i)
            if (U[i] && (U & apart[i]).none()) U.reset(i);
        int d = int(U.count());
        if ((w+1)*d < 4*goal || d + int(A.count()) < goal) return;
        for (int v=0; v<w; ++v)
            if (d + int((U & omit3[v]).count()) + int((A & omit4[v]).count()) < goal)
                return;
        // Choose any possible triple that misses at least one possible four.
        int t = -1, largest = 0;
        for (int i=0; i<int(B.size()); ++i) if (U[i]) {
            int cost = int((A & ~meet[i]).count());
            if (cost > largest) { t=i; largest=cost; }
        }
        if (t == -1) {
            // At threshold 42, write each surviving pair of lists for classification.
            // Use w as a provisional outside label. The driver checks connectedness.
            if (goal == 42) {
                cerr << w;
                for (int i=0; i<int(B.size()); ++i)
                    if (U[i]) cerr << " " << (B[i] | (1u<<w));
                for (int i=0; i<int(Q.size()); ++i)
                    if (A[i]) cerr << " " << Q[i];
                cerr << endl;
            }
            ++survivors;
            return;
        }
        // Either t is unused, or every internal edge must meet t.
        Tri smaller = U;
        smaller.reset(t);
        visit(smaller,A);
        visit(U,A & meet[t]);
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
        visit(U,A);
    }
};
int main(int argc, char **argv) {
    if (argc==2 && string(argv[1])=="42") goal=42;
    else require(argc==1);
    int m, count=0;
    while ((cin >> ws) && cin.peek()!=EOF) {
        Search s;
        require(bool(cin>>m>>s.w) && m>0 && m<64 && 4<=s.w && s.w<=20);
        Rows K(m);
        for (auto& e: K)
            require(bool(cin>>e) && e<(1u<<s.w) && bitset<32>(e).count()==4);
        s.check(K);
        ++count;
    }
    require(cin.eof() && count>0);
    cout<<"target "<<goal<<" kernels "<<count<<" visits "<<visits<<" survivors "<<survivors<<endl;
    if (goal==43 && survivors) return 1;
    if (goal==42 && !survivors) return 1;
}
