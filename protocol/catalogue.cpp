// Independent intrinsic catalogue. Inputs are n, size, strict threshold.
// ASCII records bracket every query, including empty catalogues.
// Ordered points and exact AP hulls, with no counting by totients at leaves.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U = __uint128_t;
using Entry = pair<int,int>;
using Table = map<U,Entry>;
static constexpr U one=1;
static int C2(int x){return x*(x-1)/2;}
static int C3(int x){return x*(x-1)*(x-2)/6;}
static string dec(U x){string s;do{s+=char('0'+x%10);x/=10;}while(x);reverse(s.begin(),s.end());return s;}
static int count(U x){return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
static int smallest(U x){assert(x);return uint64_t(x)?countr_zero(uint64_t(x)):64+countr_zero(uint64_t(x>>64));}
static uint64_t nodes=0, leaves=0;
static int phi(int d){int c=0;for(int i=1;i<d;i++)c+=gcd(i,d)==1;return c;}
// Lower bound for each outlier from triples using two sites in the base.
static int failures(int l,int delta){
    int a=0;
    for(int h=1;h<l;h++){
        int least=l;
        for(int shift=0;shift<h;shift++){
            int u=0;
            for(int i=0;i<l-h;i++)u+=gcd(i+shift,h)==1;
            least=min(least,u);
        }
        a+=least;
    }
    return min(a,C2(l-min(delta,(l-1)/2)));
}
// Pinned coordinates of the chosen run, actual board includes [0,L].
// Bounds are deliberately redundant with the independent Python domain check.
struct Frame{
    int n,t,p,l,d,L,m;
    vector<int> v;
    vector<int> x;
    vector<int> single;
    vector<vector<int>> edges;
    Table &out;
    // Compute a lower bound for f by checking the whole hull against
    // the base, its forbidden extensions and the budget for extra sites.
    int costly(int a,int b,int c){
        int lo=min({a,b,c}), hi=max({a,b,c}), s=gcd(b-a,c-a);
        if(hi-lo >= l*s) return 1;
        int outside=0;
        for(int z=lo;z<=hi;z+=s){
            if(z==-d||z==L+d)return 1;
            if(z<0||z>L||z%d)outside++;
        }
        return outside>m;
    }
    // A triple is charged exactly when some term of its primitive hull is absent.
    // A contained AP of length at least 3 is detected by its first, second and last sites.
    void check(int low){
        leaves++;
        assert(int(x.size())==t);
        U bits=0;
        for(int a:x){assert(0<=a-low&&a-low<n);bits|=one<<(a-low);}
        assert(count(bits)==t&&smallest(bits)==0);
        if(out.count(bits))return;
        int f=0, longest=2;
        for(int i=2;i<t;i++)for(int j=1;j<i;j++)for(int k=0;k<j;k++){
            int a=x[i], b=x[j], c=x[k];
            int lo=min({a,b,c}),hi=max({a,b,c}), step=gcd(b-a,c-a);
            bool good=true;
            for(int z=lo+step;z<hi;z+=step)if(!((bits>>(z-low))&one)){good=false;break;}
            if(good){longest=max(longest,1+(hi-lo)/step);if(longest>l)return;}
            else if(++f>=p)return;
        }
        assert(longest==l&&f>0);
        out.emplace(bits,Entry(f,t-longest));
    }
    // Remaining indices are in [0,last). The trial order is decreasing
    // in the cost of a new point. The cheapest r choices give a lower bound.
    void descend(int last,int lo,int hi,int rem,const vector<int>&cost){
        if(++nodes>15000000)throw runtime_error("node limit");
        int r=t-int(x.size());
        if(!r){check(lo);return;}
        if(last<r)return;
        int best=0;
        for(int i=0;i<r;i++)best+=single[i];
        if(best>=rem)return;
        best-=single[r-1];
        for(int i=r-1;i<last;i++){
            int z=v[i],a=min(z,lo),b=max(z,hi);
            if(single[i]+best>=rem)break;
            if(cost[i]+best>=rem || b-a>=n)continue;
            x.push_back(z);
            if(r==1)check(a);
            else{
                vector<int>more(i);int least=rem;
                for(int j=0;j<i;j++){
                    more[j]=cost[j]+edges[i][j];
                    least=min(least,more[j]);
                }
                if(least*(r-1)<rem-cost[i])descend(i,a,b,rem-cost[i],more);
            }
            x.pop_back();
        }
    }
    Frame(int n0,int t0,int p0,int l0,int d0,Table&tab):
            n(n0),t(t0),p(p0),l(l0),d(d0),L((l-1)*d),m(t-l),out(tab){
        vector<Entry>ord;
        for(int j=0;j<l;j++)x.push_back(j*d);
        for(int z=L-n+1;z<n;z++){
            if(z==-d||z==L+d||(z>=0&&z<=L&&z%d==0))continue;
            int c=0;
            for(int a:x)for(int b:x)if(a<b)c+=costly(a,b,z);
            if(c<p)ord.emplace_back(c,z);
        }
        sort(ord.begin(),ord.end());
        for(auto [c,z]:ord){
            if(int(ord.size())<m||c+(m-1)*ord.front().first>=p)break;
            vector<int>e;
            if(m>1)for(int y:v){
                int f=0;for(int a:x)f+=costly(a,y,z);
                e.push_back(f);
            }
            single.push_back(c);v.push_back(z);edges.push_back(e);
        }
        descend(int(v.size()),0,L,p,single);
    }
};
static void query(int n,int t,int p){
    assert(t>=6&&t<=n&&n<=120&&p>0&&p<=min(C3(t),67));
    nodes=leaves=0;
    Table out;
    int a=0, best=0, den=1, runs=0;
    for(int l=3;l<t;l++){
        a=0;for(int h=2;h<l;h++)a+=(l-h)*phi(h);
        if(a*den>best*(l-2)){best=a;den=l-2;}
        if((C3(t)-p+1)*den>best*((t-1)*(t-1)/4))continue;
        if((t-1)*(t-l)-(t-2)>=p)continue;
        if((t-l)*failures(min(l,17),t-l)>=p)continue;
        // For l>17, the use of min(l,17) is valid for integral z
        // (only 17 consecutive sites are used) and when delta<=1.
        // For nonintegral z and larger delta, use the direct l bound
        // C2(l - floor((l-1)/2)) * delta >= 72 if l>=17.
        runs++;
        for(int d=1;(l-1)*d<n;d++)Frame(n,t,p,l,d,out);
    }
    cout<<"begin "<<n<<" "<<t<<" "<<p<<"\n";
    for(auto&[w,v]:out)cout<<dec(w)<<" "<<v.first<<" "<<v.second<<"\n";
    cout<<"end "<<n<<" "<<t<<" "<<p<<" "<<out.size()<<" "<<runs<<" "<<nodes<<" "<<leaves<<"\n";
    cout.flush();if(!cout)throw runtime_error("write error");
}
int main(){
    int n,t,p,q=0;
    while(cin>>n){if(!(cin>>t>>p))return 2;query(n,t,p);q++;}
    if(!cin.eof()||!q)return 2;
    cout<<"done "<<q<<endl;
    return !cout;
}
