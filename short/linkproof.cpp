// Second geometric estimates for triangles meeting only at h, 13 <= n <= 27.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <ctime>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
int choose(int n){return n*(n-1)/2;}
int least(int m,int a){assert(m>0);return m*choose(a/m)+(a/m)*(a%m);}
int room(int m,int b){
    int i=0,j=m+b+1;
    while(j-i>1){
        int q=(i+j)/2;
        (least(m,q)<=b?i:j)=q;
    }
    return i;
}
int square_free(int N,int s){
    int t=0;
    for(int i=0;i<=choose(s);++i){
        int free=choose(s)-least(s,2*i);
        if(free<0)break;
        t=max(t,i+room(N-s,free));
    }
    return min(t,room(N,choose(N))/2);
}
int limitlinks(int j,int N,int y,int D){
    if(y==0)return choose(N)-choose(N-j);
    int best=j;
    for(int a=1;a<=j;++a)
        best=max(best,j-a+a*(N-1-y)+min(y*a,room(y,D*choose(a))));
    return min(best,choose(N)-choose(N-j));
}
int degreesum(int j,int N,int y,int D){
    int best=j;
    for(int a=1;a<=j;++a)
        best=max(best,j-a+a*(N-1-y)+min(y*a,room(y,D*choose(a))));
    return best;
}
int discount(int cnt,int v){
    if(cnt<=1)return 0;
    int d=0;
    while(4*(cnt-v+1)>(d+2)*(d+2))++d;
    return d;
}
int incomparable(int g){
    int val=0;
    for(int i=2;i<g;++i)if(g%i==0)for(int j=2;j<g;++j)if(g%j==0 && i%j && j%i)++val;
    return val;
}
bool deficient(int i,int j){return i!=-j && i!=2*j && j!=2*i;}
struct Slot{
    int a,b,f,f4;
};
struct Pitch{
    int d,O=0,other=0,stock=0;
    vector<Slot> slots;
};
struct Stats{
    long long pos=0,arms=0,pass=0,tuples=0,live=0,calls=0;
};
Stats stats;
struct Position{
    int n,h,w,s,rho;
    const int N=n-1,L=h,R=N-h,k=rho==4?4:3,u=rho==2;
    const int M=choose(n)+(n+3)/4+1-u,need=M-(k-3)*s;
    const int V=s*(n-2)-choose(s),save=s-4-(s>=8)-(s>=14),D=N-2-save;
    Position(int n0,int h0,int w0,int s0,int rho0):n(n0),h(h0),w(w0),s(s0),rho(rho0){}
    int tbase,away=0,ybound,ordinary,spaced=0;
    int pmin=10000,gmin=10000,tmin=10000;
    int by[120]{};
    vector<Pitch> all;
    int Y(int o)const{
        int K=(rho-1)*((save+2)*(save+2)/4);
        return ybound-max(0,discount(o-K,1)-save);
    }
    void links(){
        ybound=rho*D-2*(rho-2)-(n<20);
        assert(0<=ybound && ybound<120);
        vector<int> deg;
        for(int v=0;v<n;++v)if(v!=h){
            int best=0;
            // the triple {h,v,j} has to span the pivot h+w; for w=0 it always does
            auto fits=[&](int j){return j!=h && j!=v && max({h,v,j})>=h+w;};
            {
                for(int a=0;a<n;++a)for(int d=1;d<n;++d){
                    int total=0;
                    for(int j=a;j<n && j!=h && j!=v;j+=d)total+=fits(j);
                    best=max(best,total);
                }
            }
            deg.push_back(best);
        }
        if(u)*min_element(deg.begin(),deg.end())=N-1;
        sort(deg.rbegin(),deg.rend());
        tbase=min(accumulate(deg.begin(),deg.end(),0)/2,accumulate(deg.begin(),deg.begin()+s,0));
        int ordered=0;
        for(int i=0;i<s;++i)ordered+=min(deg[i],N-s+i);
        if(n>20)tbase=min(tbase,ordered);
        if(rho==3)tbase=min(tbase,square_free(N,s));
        if(rho==4)tbase=min(tbase,s);
        by[0]=tbase;
        for(int y=1;y<=ybound;++y)
            by[y]=min({by[y-1],limitlinks(s,N,y,D),degreesum(N,N,y,D)/2});
    }
    void progressions(){
        for(int d=1;d*(k-1)<n;++d){
            Pitch line{};
            line.d=d;
            int counts[28]{};
            for(int a=0;a<=h+w && a+d*(s-1)<n;++a)
                for(int b=a+d*(s-1);b<n;b+=d)if(b>=h+w){
                    auto hit=[&](int q){return q>=a && q<=b && (q-a)%d==0;};
                    if(!hit(h))++counts[a%d];
                }
            line.O=counts[h%d];
            for(int q=0;q<d;++q)if(q!=h%d)line.other=max(line.other,counts[q]);
            line.slots.push_back({0,0,0,0});
            for(int i=0;i<=L/d;++i)for(int j=(w+d-1)/d;j<=R/d;++j){
                if(i+j+1<k)continue;
                int f=0,f4=0;
                for(int a=0;a<=i;++a)for(int b=(w+d-1)/d;b<=j;++b){
                    f+=a+b+1>=k;
                    f4+=a+b>=3;
                }
                line.slots.push_back({i,j,f,f4});
                line.stock=max(line.stock,f);
            }
            line.stock=max(line.stock+line.O,line.other);
            if(d==1)ordinary=line.O;
            else{
                spaced+=line.stock;
                away+=max(line.O,line.other);
            }
            all.push_back(std::move(line));
        }
    }
    int contact(int a,int b)const{
        vector<int> caps;
        for(int v=-L;v<=R;++v)if(v){
            int z=v<0?a:b;
            caps.push_back(abs(v)<=z?n-1-z+incomparable(abs(v)):n-2);
        }
        sort(caps.rbegin(),caps.rend());
        int out=0;
        for(int i=0;i<s;++i)out+=min(caps[s-1-i],n-2-i);
        return out;
    }
    int nonap(int a,int b,bool prim)const{
        int c=0;
        for(int i=-a;i<=b;++i)if(i)
            for(int j=i+1;j<=b;++j)if(j && deficient(i,j) && (!prim || gcd(i,j)==1))++c;
        return c;
    }
    void test(Slot root){
        ++stats.arms;
        auto [a,b,F,F4]=root;
        int o=ordinary;
        int coarse=F+spaced+o+Y(o);
        if(coarse+V-max(0,discount(F,2)-1)<need)return;
        int cap=contact(a,b);
        if(coarse+cap<need)return;
        int vacancies=nonap(L,R,false)-nonap(a,b,false);
        int e=2*(min(L,R)/2);
        for(int i=1;i<=L/4;++i)e+=4*i>a || (6*i<=L && 6*i>a);
        for(int i=1;i<=R/4;++i)e+=4*i>b || (6*i<=R && 6*i>b);
        int H=vacancies+F,J=vacancies+e+F4;
        for(auto&line:all)if(line.d>1){
            int d=line.d,u1=line.other,u2=2*line.other;
            for(auto [i,j,z,z4]:line.slots){
                int rem=nonap(i,j,true)-nonap(min(i,a/d),min(j,b/d),true);
                u1=max(u1,z+line.O-rem);
                u2=max(u2,z+z4+2*line.O-rem);
            }
            H+=u1;J+=u2;
        }
        if(H+o+Y(o)<need)return;
        ++stats.pass;
        // For each pair (o,y) it suffices to retain the least possible f and
        // the greatest possible f, using the monotonicity of f + Cmax(f).
        for(;o>=0;--o){
            int ymax=Y(o);
            if(o+ymax+away<n+1-u)break;
            int need0=need-o-ymax;
            if(need0>min(H,F+spaced+cap))break;
            int t=tbase;
            int first=max({0,need0-spaced-cap,2*need0-J-(4-k)*t});
            if(first>F)break;
            for(int y=ymax;y>=max(0,n+1-u-o-away);--y){
                ++stats.tuples;
                t=by[y];
                int z=need-o-y+(n>20 && u && y==ymax);
                if(z>min(H,F+spaced+cap))break;
                int f=max({0,z-spaced-cap,2*z-J-(4-k)*t});
                if(f>F)continue;
                int invalid=0;
                for(int d=1;d<=min(L,R)/2;++d)for(int left:{d,2*d}){
                    int right=3*d-left;
                    if(left>a || right>b)continue;
                    invalid+=(a-left+1)*(b-max(right,w)+1)>F-f;
                }
                if(n>20)f=max(f,2*z-J-(4-k)*t+invalid);
                auto crooks=[&](int r){return min(cap,V-max(0,discount(r,2)-1));};
                while(f<=F && f+crooks(f)+spaced<z)++f;
                if(f>F)continue;
                ++stats.live;
                pmin=min(pmin,o+f);
                gmin=min(gmin,max(0,z-F-crooks(F)));
                tmin=min(tmin,max(f+o,z+o-crooks(f)));
            }
        }
    }
    void run(){
        ++stats.pos;
        links();
        progressions();
        if(tbase>=(u?1:5))for(auto a:all[0].slots)test(a);
        cout<<"L "<<n<<" "<<s<<" "<<h<<" "<<w<<" "<<rho<<" "<<all[0].slots.size();
        if(tmin==10000)cout<<" -1 -1 -1\n";
        else{
            ++stats.calls;
            cout<<" "<<pmin<<" "<<gmin<<" "<<tmin<<"\n";
        }
    }
};
int main(int argc,char**argv){
    assert(argc==2);
    int n=stoi(argv[1]);
    assert(13<=n && n<=27);
    for(int s=4;s<=n-3;++s)for(int h=0;h<n;++h)for(int w=0;h+w<n;++w)if(w>0 || 2*h<n){
        for(int rho=2;rho<=(n<20?2:n>=24 && s>=5?4:3);++rho)
            Position(n,h,w,s,rho).run();
    }
    cout<<"end L "<<n<<" "<<stats.pos<<" "<<stats.calls<<"\n";
    cerr<<"board "<<n<<" pos "<<stats.pos<<" arms "<<stats.arms<<" pass "<<stats.pass
        <<" tuples "<<stats.tuples<<" live "<<stats.live<<" calls "<<stats.calls<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
