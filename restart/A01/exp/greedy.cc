// Greedy covering-capacity experiment.
// Elements: all s = sum of j distinct powers 2^a, 0<=a<H, 0<=j<=k (i.e. s in S_k, s < 2^H).
// Candidates: odd primes q with a residue r; (q,r) covers {s : s = r mod q}.
// Lazy greedy maximizing (#newly covered)/log2(q). Each prime used at most once.
// Output: trajectory of (bits used, uncovered count). Usage: greedy k H Qsmall Qord ordmax
#include <bits/stdc++.h>
using namespace std;
typedef long long ll; typedef unsigned long long ull;
static ull pw(ull b, ull e, ull m){ull r=1%m;b%=m;while(e){if(e&1)r=(__uint128_t)r*b%m;b=(__uint128_t)b*b%m;e>>=1;}return r;}
int main(int argc,char**argv){
  int k=atoi(argv[1]), H=atoi(argv[2]); ll Qs=atoll(argv[3]), Qo=atoll(argv[4]); int ordmax=atoi(argv[5]);
  // elements as exponent lists
  vector<array<int,6>> el; vector<int> len;
  function<void(int,int,array<int,6>&)> rec=[&](int start,int j,array<int,6>&cur){
    el.push_back(cur); len.push_back(j);
    if(j==k) return;
    for(int a=start;a<H;a++){cur[j]=a; rec(a+1,j+1,cur);} };
  array<int,6> cur{}; rec(0,0,cur);
  int N=el.size(); fprintf(stderr,"elements %d\n",N);
  // sieve primes up to Qo
  vector<char> comp(Qo+1,0); vector<ll> primes;
  for(ll i=2;i<=Qo;i++){ if(!comp[i]){ if(i>2) primes.push_back(i); for(ll j=i*i;j<=Qo;j+=i) comp[j]=1; } }
  // candidate filter: q<=Qs, or ord_q(2)<=ordmax
  auto ord2=[&](ll q)->ll{ ll n=q-1, d=n; vector<ll> f; ll m=n; for(ll p=2;p*p<=m;p++) if(m%p==0){f.push_back(p); while(m%p==0)m/=p;} if(m>1)f.push_back(m);
    for(ll p: f){ while(d%p==0 && pw(2,d/p,q)==1) d/=p; } return d; };
  vector<ll> cand; vector<ll> cord;
  for(ll q: primes){ ll o=ord2(q); if(q<=Qs || o<=ordmax){cand.push_back(q); cord.push_back(o);} }
  fprintf(stderr,"candidates %zu\n",cand.size());
  vector<char> covered(N,0); int unc=N;
  vector<int> hist; ll maxq=*max_element(cand.begin(),cand.end()); hist.assign(maxq+1,0);
  vector<ll> pv(H);
  auto best=[&](ll q, ll &rbest)->int{ // residues of uncovered elements
    ll p=1; for(int a=0;a<H;a++){pv[a]=p; p=p*2%q;}
    vector<ll> touched; touched.reserve(1024);
    int bc=0; rbest=0;
    for(int i=0;i<N;i++) if(!covered[i]){ ll r=0; for(int j=0;j<len[i];j++){ r+=pv[el[i][j]]; } r%=q; if(hist[r]==0) touched.push_back(r); int c=++hist[r]; if(c>bc){bc=c;rbest=r;} }
    for(ll r: touched) hist[r]=0; return bc; };
  priority_queue<pair<double,int>> pq;
  for(size_t i=0;i<cand.size();i++){ ll r; int c=best(cand[i],r); pq.push({c/log2((double)cand[i]),(int)i}); }
  double bits=0; printf("# k=%d H=%d N=%d\n",k,H,N);
  printf("%.2f %d\n",bits,unc);
  while(!pq.empty() && unc>0){
    auto t=pq.top(); pq.pop(); int i=t.second; ll q=cand[i]; ll r; int c=best(q,r); double sc=c/log2((double)q);
    if(c==0) continue;
    if(!pq.empty() && sc < pq.top().first - 1e-12){ pq.push({sc,i}); continue; }
    // accept
    ll p=1; for(int a=0;a<H;a++){pv[a]=p; p=p*2%q;}
    for(int e=0;e<N;e++) if(!covered[e]){ ll rr=0; for(int j=0;j<len[e];j++) rr+=pv[el[e][j]]; if(rr%q==r){covered[e]=1;unc--;} }
    bits+=log2((double)q);
    printf("%.2f %d q=%lld ord=%lld r=%lld cov=%d\n",bits,unc,q,cord[i],r,c);
  }
}
