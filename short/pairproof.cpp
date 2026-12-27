// Second derivation of the mixed-graph lower bounds for the unique-pair case.
// Enumerate physical placements first. No displacement, profile, pre-pair,
// 9+ grouping, simultaneous-slope or common nonunit reservation bound.
// Units come from the deficient pairs in the allowed board itself.
// Labels are the rates in D. O'Keefe, Private triples through a fixed site.
#include <algorithm>
#include <array>
#include <cassert>
#include <ctime>
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;
using Tri=array<int,3>;
const vector<Tri> tags[10]={
 {},{},{},{},
 {{1,4,1},{1,6,1},{-1,2,1}},
 {{-2,3,1},{-1,4,1},{1,4,1},{1,6,2},{3,4,1}},
 {{-2,3,1},{-1,4,1},{1,6,2}},
 {{-1,4,1},{-2,5,1},{1,6,2},{1,8,1},{1,10,1},{1,12,1}},
 {{-1,4,2},{-2,5,1},{-2,3,1},{1,6,3},{1,8,2},{1,9,1},{1,10,2},{1,12,2}},
 {{-3,4,2},{-2,7,2},{1,6,4},{1,8,2},{1,9,1},{1,10,3},{1,12,3},{1,14,1},{1,18,1}}};
int choose(int n){return n*(n-1)/2;}
int scale(int k){return k==4?2:max(3,min(k,9)-3);}
int charge(int u,int v,int k){
    if(u==-v || u==2*v || v==2*u)return 0;
    if(abs(u)>abs(v))swap(u,v);
    int h=gcd(u,v)*(v>0?1:-1);
    for(auto [i,j,w]:tags[min(9,k)])if(u/h==i && v/h==j)return 1+w;
    return 1;
}
int price(int arms,int rows){
    int v=0;
    while(4*(rows-arms+1)>(v+2)*(v+2))++v;
    return v;
}
int common_saving(int x,int y,int g,int t){
    if(!t)return 0;
    int loss=0;
    for(int u=2;u<g;++u)if(g%u==0)
        for(int v=2;v<g;++v)if(g%v==0 && v%u && u%v)++loss;
    int ext=100000;
    for(int i=0;i<=x;++i)for(int j=0;j<=y;++j)
        if((i+1)*(j+1)>=t)ext=min(ext,i+j);
    assert(ext<100000);
    return max(0,g-1-loss)+ext;
}
// Coordinates relative to the chosen endpoint. The other endpoint is at g.
long long tight=0,trial=0;
struct Range{
    int first,both,room,outside;
    vector<array<int,4>> candidates;
    // Already sorted in decreasing order of weight.
    int bound(int f,int t)const{
        if(f>room || t>both)return -1;
        int remain[2]={first-f,both-t};
        int total=outside,used[2]={};
        for(auto [wt,i,j,group]:candidates){
            if(i<=remain[0] && j<=remain[1] && used[group]<remain[group]){
                total+=wt;++used[group];
            }
        }
        return total;
    }
};
struct Side{
    int n,x,g,w,z,beta;
    array<int,28> cap{};
    vector<Tri> sites;
    map<Tri,int> memo;
    map<pair<int,bool>,vector<Range>> stored;
    Side(int n_,int x_,int g_,int w_):n(n_),x(x_),g(g_),w(w_),z(n-1-x){
        beta=x/4+z/4+2*(min(x,z)/2);
        for(int u=-x;u<=z;++u)if(u && u!=g)
            for(int v=u+1;v<=z;++v)if(v && v!=g && charge(u,v,4))sites.push_back({u,v,1});
        cap[3]=4000;
        for(int k=4;k<=9;++k){
            int sum=0;
            for(auto [u,v,_]:sites)sum+=charge(u,v,k);
            cap[k]=min(cap[k-1],sum/scale(k));
        }
        cap[4]=min(cap[4],(int(sites.size())+beta)/2);
        for(int k=5;k<n;++k)cap[k]=min(cap[k-1],cap[min(k,9)]);
    }
    int contact(int k,int a,int f)const{
        int slots=a-1;
        return min(cap[k],slots*(n-3)-choose(slots)-price(slots,f));
    }
    const vector<Range>& choices(int k,bool common){
        auto [it,make]=stored.try_emplace({k,common});
        if(!make)return it->second;
        auto&out=it->second;
        for(int l=-x;l<=0;++l)for(int r=w;r<=z;++r){
            if((r>=g)!=common)continue;
            Range row{};
            for(int a=l;a<=0;++a)for(int b=w;b<=r;++b)if(b-a>=2){
                if(b>=g)++row.both;
                else{
                    ++row.first;
                    if(b-a+1>=k)++row.room;
                }
            }
            if(!row.both && !row.room)continue;
            for(auto [u,v,_]:sites){
                int weight=charge(u,v,k);
                if(u<l || v>r){row.outside+=weight;continue;}
                if(u>=0 || v<=w)continue;
                int both=(u-l+1)*max(0,r-max(v,g)+1);
                int left=(u-l+1)*max(0,min(r,g-1)-v+1);
                row.candidates.push_back({weight,left,both,v>=g});
            }
            sort(row.candidates.rbegin(),row.candidates.rend());
            out.push_back(std::move(row));
        }
        return out;
    }
    int arms(int k,int f,int t){
        if(!f && !t)return cap[k];
        Tri key{k,f,t};
        auto q=memo.find(key);
        if(q!=memo.end())return q->second;
        ++tight;
        int best=-1;
        for(const Range& row:choices(k,t>0))best=max(best,row.bound(f,t));
        return memo[key]=best<0?-1:min(best/scale(k),cap[k]);
    }
};
// The actual slot inventory. A real spanning condition is used even at nonunit pitch.
struct Progression {int d,r,k,kind;bool inner;};
struct Inventory{
    vector<Progression> all;
    int p[3][28]{},inner[2][28]{};
    Inventory(int n,int x,int g,int w){
        int y=x+g,c=x+w;
        for(int a=0;a<=c;++a)for(int d=1;a+2*d<n;++d)
            for(int b=a+2*d;b<n;b+=d)if(b>=c){
                auto has=[&](int h){return a<=h && h<=b && (h-a)%d==0;};
                if(!has(x) && !has(y))continue;
                int kind=has(x)?(has(y)?2:0):1;
                int k=1+(b-a)/d;
                if(d>1){all.push_back({d,a%d,k,kind,false});continue;}
                for(int j=3;j<=k;++j){
                    ++p[kind][j];
                    if((kind==0 && a>0 && b<y-1) || (kind==1 && a>x+1 && b<n-1))++inner[kind][j];
                }
            }
    }
    int other(int a,int b)const{
        int count[14][14]{},mx[14]{};
        int total=0;
        for(auto [d,r,k,z,_]:all)if(k>=(z==2?3:z==1?b:a)){
            if(++count[d][r]>mx[d]){++mx[d];++total;}
        }
        return total;
    }
};
constexpr int inf=100000;
void board(int n){
    long long blocks=0,outputs=0,cases=0,after=0,live=0;
    int B=choose(n)+1+(n-1)/4,r=n-1,Z=choose(n-2);
    tight=trial=0;
    for(int x=0;x<n;++x)for(int g=1;x+g<n;++g)for(int w=0;w<=g;++w){
        int y=r-x-g;
        Inventory slot(n,x,g,w);
        Side L(n,x,g,w),R(n,y,g,g-w);
        Tri floor[2]={{inf,inf,inf},{inf,inf,inf}};
        int J=slot.p[2][3];
        int save[200]={};
        for(int t=0;t<=J;++t)save[t]=common_saving(x,y,g,t);
        for(int a=4;a<n;++a)for(int b=a;b<n;++b){
            ++cases;
            int P=slot.p[0][a],Q=slot.p[1][b];
            int U=slot.other(a,b);
            int need=B+1-r-U;
            int c1=P+L.contact(a,b,P),c2=Q+R.contact(b,a,Q);
            if(J+c1+c2<need)continue;
            int lh=(Z+L.beta+2*Q-slot.inner[1][b])/2;
            int rf=(Z+R.beta+2*P-slot.inner[0][a])/2;
            int bound=min(c1+c2,min(lh,Q+L.cap[a])+min(rf,P+R.cap[b]));
            if(J+bound<need)continue;
            ++after;
            for(int t=0;t<=J;++t){
                int D=need+save[t]-t;
                if(D>bound)continue;
                for(int f=P;f>=0;--f){
                    int c=L.contact(a,b,f);
                    if(f+c+c2<D)break;
                    c=min(c,L.arms(a,f,t));
                    if(c<0 || f+c+c2<D)continue;
                    for(int h=Q;h>=0;--h){
                        ++trial;
                        int d=min(R.contact(b,a,h),rf-f);
                        if(f+c+h+d<D)break;
                        int cx=min(c,lh-h);
                        if(cx<0 || d<0 || f+cx+h+d<D)continue;
                        int cy=min(d,R.arms(b,h,t));
                        if(cy<0 || f+cx+h+cy<D)continue;
                        ++live;
                        int p=t+f+h,A=max(p,B+1-r-cx-cy+(t?save[t]:0));
                        Tri here{p,A-p,A};
                        auto &out=floor[n==13 && p<13];
                        for(int j=0;j<3;++j)out[j]=min(out[j],here[j]);
                    }
                }
            }
        }
        cout<<"P "<<n<<" "<<x<<" "<<g<<" "<<w<<" "<<choose(n-3);
        for(auto row:floor){
            if(row[0]<inf)++outputs;
            for(int z:row)cout<<" "<<(z==inf?-1:z);
        }
        cout<<"\n";++blocks;
    }
    assert(cases==blocks*choose(n-3));
    cout<<"end P "<<n<<" "<<blocks<<" "<<outputs<<"\n";
    cerr<<"board "<<n<<" rootcases "<<cases<<" coarse "<<after<<" tables "<<tight
        <<" inner "<<trial<<" survivors "<<live<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
int main(int argc,char**argv){
    assert(argc==3);
    int low=stoi(argv[1]),high=stoi(argv[2]);
    assert(13<=low && low<=high && high<=27);
    for(int n=low;n<=high;++n)board(n);
}
