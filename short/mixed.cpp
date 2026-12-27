// Independent all-row coloring for the short-order rank positions.
// AP test by endpoints and size. Enumerate every row from the left.
// Every pruning that certifies a count is a complete binary subtree.
// Input records: id n pivot minimum below mask guard p g t target; use mask in FULL below "below".
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using Row=uint32_t;
constexpr int words=40;
using Set=array<uint64_t,words>;
int hi(Row x){assert(x);return 31-countl_zero(x);}
int lo(Row x){assert(x);return countr_zero(x);}
Row bit(int x){assert(0<=x && x<=27);return Row(1)<<x;}
struct Part{
    int first,last;
    int count(const Set&M)const{
        int u=first/64,v=(last-1)/64;
        assert(u>=0 && v<words && last>first);
        uint64_t cut=~uint64_t(0)<<(first%64),end=~uint64_t(0)>>(63-(last-1)%64);
        if(u==v)return popcount(M[u]&cut&end);
        int s=popcount(M[u]&cut)+popcount(M[v]&end);
        for(int j=u+1;j<v;++j)s+=popcount(M[j]);
        return s;
    }
};
struct Cell{Row x;int price;Set flags;};
struct Question{
    string id;
    int n,pivot,k,s;
    Row mandatory,guard;
    bool omitOnly=false;
    int p,g,t,target;
    Row apmask[28][28][28]{};
    bool ap(Row x)const{return x && apmask[lo(x)][hi(x)][popcount(x)]==x;}
    bool legal(Row x)const{
        return popcount(x)>=k && lo(x)<=pivot && hi(x)>=pivot &&
            (popcount(x)>=s || (x&mandatory)==mandatory) &&
            (!guard || (x&guard));
    }
    void init(){
        omitOnly=(id.substr(0,3)=="om.");
        if(omitOnly)assert(popcount(mandatory)==1);
        assert(13<=n && n<=27 && 0<=pivot && pivot<n && 3<=k && k<=s && s<=n);
        assert(min({p,g,t,target})>=0 && p+g<=t && target>0);
        assert(mandatory<bit(n) && guard<bit(n));
        for(int a=0;a<n;++a)for(int d=1;d<n;++d){
            Row v=0;
            for(int j=a;j<n;j+=d){
                v|=bit(j);apmask[a][j][popcount(v)]=v;
            }
        }
        // Check the predicate on every possible start/end/cardinality entry.
        for(int a=0;a<n;++a)for(int b=a;b<n;++b)for(int m=1;m<=n;++m){
            bool valid=m==1?a==b:b>a && (b-a)%(m-1)==0;
            assert(bool(apmask[a][b][m])==valid);
        }
    }
    int seq=0,mod=1,res=0;
    vector<vector<Part>> bins;
    vector<Row> runs;
    vector<vector<int>> inc;
    Set full;
    vector<Cell> list;
    vector<vector<int>> classes;
    int slots;
    uint64_t pruned=0,rejected=0,leaves=0,nodes=0;
    bool acceptResidue(int a,int d)const{return (a-res)%gcd(mod,d)==0;}
    void build(){
        inc.assign(n,{});bins.clear();runs.clear();list.clear();classes.clear();
        nodes=pruned=rejected=leaves=0;full.fill(0);
        for(int d=1;(k-1)*d<n;++d){
            bins.push_back({});
            for(int a0=0;a0<d;++a0)if(acceptResidue(a0,d)){
                int start=int(runs.size());
                for(int a=a0;a<n;a+=d)for(int b=a+(k-1)*d;b<n;b+=d){
                    Row v=apmask[a][b][1+(b-a)/d];
                    if(!legal(v))continue;
                    assert(ap(v));
                    int index=int(runs.size());
                    assert(index<64*words);
                    runs.push_back(v);
                    full[index/64]|=uint64_t(1)<<(index%64);
                    for(int i=a;i<=b;i+=d)inc[i].push_back(index);
                }
                if(int(runs.size())>start)bins.back().push_back({start,int(runs.size())});
            }
        }
        slots=(int(runs.size())+63)/64;
    }
    int price(const Set& live)const{
        int plain=0,spaced=0;
        for(int d=0;d<int(bins.size());++d){
            int best=0;
            for(auto range:bins[d])best=max(best,range.count(live));
            if(d)spaced+=best;
            else{
                plain=best;
                if(plain<p)return -1;
            }
        }
        return spaced>=g && spaced+plain>=t?spaced+plain:-1;
    }
    bool phase(Row v)const{
        if(!ap(v))return true;
        int d=(hi(v)-lo(v))/(popcount(v)-1);
        return acceptResidue(lo(v),d);
    }
    // A trace on [0,j) of a genuine member must be empty or a progression.
    bool visit(Row x,int j,const Set&live){
        ++nodes;
        int rank=price(live);
        if(rank<0 || (j>pivot && !x) || popcount(x)+n-j<k ||
            (omitOnly && ((x&mandatory) || popcount(x)+n-j<s))){
            pruned+=bit(n-j);
            return true;
        }
        if(j==n){
            if(legal(x) && phase(x)){
                ++leaves;list.push_back({x,rank,live});
                return leaves<=2000000; // resource limit only: a truncated tree is never accepted
            }
            ++rejected;
            return true;
        }
        Set yes=live,no=live;
        for(int i:inc[j]){
            const uint64_t flag=uint64_t(1)<<(i%64);
            int b=i/64;
            if(!(live[b]&flag))continue;
            Row v=runs[i],a=x&v;
            if(!a && hi(v)==j)no[b]^=flag;
            if(a && !ap(a|bit(j)))yes[b]^=flag;
        }
        return visit(x,j+1,no) && visit(x|bit(j),j+1,yes);
    }
    bool incompatible(const Cell&u,const Cell&v)const{
        if(!ap(u.x&v.x))return true;
        Set joint;
        for(int i=0;i<slots;++i)joint[i]=u.flags[i]&v.flags[i];
        return price(joint)<0;
    }
    int paint(){
        sort(list.begin(),list.end(),[](auto&u,auto&v){
            return tuple(-u.price,popcount(u.x),u.x)<tuple(-v.price,popcount(v.x),v.x);
        });
        for(int i=0;i<int(list.size());++i){
            if(int(classes.size())>=target)return target;
            int c=0;
            for(;c<int(classes.size());++c){
                bool ok=true;
                for(int j:classes[c])if(!incompatible(list[i],list[j])){ok=false;break;}
                if(ok)break;
            }
            if(c==int(classes.size()))classes.emplace_back();
            classes[c].push_back(i);
        }
        return int(classes.size());
    }
    bool test(int m,int r){
        mod=m;res=r;
        build();
        bool complete=visit(0,0,full);
        if(complete)assert(pruned+rejected+leaves==bit(n) && leaves==list.size());
        int count=complete?paint():target;
        bool accepted=complete && count<target;
        cout<<"test "<<id<<" "<<n<<" "<<target<<" "<<mod<<" "<<res<<" "<<runs.size()<<" "
            <<nodes<<" "<<pruned<<" "<<rejected<<" "<<leaves<<" "<<count<<" "<<accepted<<"\n";
        return accepted;
    }
    bool run(){
        init();
        if(test(1,0))return true;
        for(int r=0;r<6;++r)if(!test(6,r))return false;
        return true;
    }
};
int main(){
    assert(__cplusplus>=202002);
    string line;int all=0,fail=0;
    while(getline(cin,line)){
        Question q;
        istringstream in(line);
        if(!(in>>q.id>>q.n>>q.pivot>>q.k>>q.s>>q.mandatory>>q.guard>>q.p>>q.g>>q.t>>q.target))return 2;
        string extra;if(in>>extra)return 3;
        bool ok=q.run();++all;fail+=!ok;
        cout<<"end "<<q.id<<" "<<ok<<"\n";
    }
    cout<<"total "<<all<<" "<<fail<<endl;
    cerr<<"processed "<<all<<" failures "<<fail<<" seconds "<<double(clock())/CLOCKS_PER_SEC<<"\n";
    return (fail||!all)?1:0;
}
