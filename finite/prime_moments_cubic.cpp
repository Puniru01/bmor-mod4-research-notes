// Exact mod-4 prime moments, degrees 0..3, with checked unsigned 128-bit arithmetic.
// No GMP or other external dependency. GCC/Clang unsigned __int128 is required.
// The fixed N<=8.5e9 domain makes all initial moments fit; updates are checked.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using U64=std::uint64_t;
using U=unsigned __int128;
using Row=std::array<std::array<U,4>,2>;
constexpr U64 LIMIT=8500000000ULL;

static U mul(U a,U b) {
  U out;
  if(__builtin_mul_overflow(a,b,&out))throw std::overflow_error("128-bit multiplication");
  return out;
}
static U sub(U a,U b) {
  if(a<b)throw std::overflow_error("128-bit subtraction");
  return a-b;
}
static std::string decimal(U v) {
  if(!v)return "0";
  std::string s;
  while(v){s.push_back('0'+v%10);v/=10;}
  std::reverse(s.begin(),s.end());return s;
}
static Row initial(U64 v) {
  Row out{};
  for(unsigned r=0;r<2;r++) {
    U c=(v+3-2*r)/4;
    if(!c)continue;
    U c2=mul(c,c);
    if(r==0) {
      out[r][0]=c-1;
      out[r][1]=sub(mul(c,2*c-1),1);
      out[r][2]=sub(mul(c,16*c2-12*c-1)/3,1);
      out[r][3]=sub(mul(mul(c,2*c-1),8*c2-4*c-3),1);
    } else {
      out[r][0]=c;
      out[r][1]=mul(c,2*c+1);
      out[r][2]=mul(c,16*c2+12*c-1)/3;
      out[r][3]=mul(mul(c,2*c+1),8*c2+4*c-3);
    }
  }
  return out;
}
static void strike(Row& dst,const Row& src,const Row& low,const std::array<U,4>& pp,unsigned flip) {
  for(unsigned r=0;r<2;r++)for(unsigned j=0;j<4;j++)
    dst[r][j]=sub(dst[r][j],mul(pp[j],sub(src[r^flip][j],low[r^flip][j])));
}
static bool pow_le(U64 a,unsigned k,U64 n) {
  U64 z=1;
  for(unsigned j=0;j<k;j++){if(z>n/a)return false;z*=a;}
  return true;
}
static U64 iroot(U64 n,unsigned k) {
  U64 lo=1,hi=n;
  while(lo<hi){U64 mid=lo+(hi-lo+1)/2;if(pow_le(mid,k,n))lo=mid;else hi=mid-1;}
  return lo;
}
int main(int argc,char** argv)try {
  if(argc!=2)return 2;
  U64 n=std::stoull(argv[1]);
  if(n<2||n>LIMIT)return 2;
  auto begin=std::chrono::steady_clock::now();
  unsigned root=iroot(n,2),big=n/(root+1);
  // Bound both initial odd lanes uniformly at the declared upper input limit.
  const Row cap=initial(LIMIT);
  std::vector<Row>a(root+big+1);
  for(unsigned v=1;v<=root;v++)a[v]=initial(v);
  for(unsigned i=1;i<=big;i++)a[root+i]=initial(n/i);
  auto sieve_begin=std::chrono::steady_clock::now();
  U64 updates=0,primes=0;
  for(unsigned p=3;p<=root;p+=2) {
    unsigned flip=(p%4)/2;
    if(a[p][flip][0]==a[p-1][flip][0])continue;
    ++primes;
    std::array<U,4>pp{1,p,mul(p,p),mul(mul(p,p),p)};
    U64 square=U64(p)*p;
    unsigned cut=std::min<U64>(n/square,big);
    for(unsigned i=1;i<=cut;i++) {
      U64 q=n/(U64(i)*p);
      unsigned key=q<=root?q:root+U64(i)*p;
      strike(a[root+i],a[key],a[p-1],pp,flip);++updates;
    }
    for(U64 v=root;v>=square;--v){strike(a[v],a[v/p],a[p-1],pp,flip);++updates;}
  }
  auto sieve_end=std::chrono::steady_clock::now();
  std::set<U64,std::greater<U64>> nodes;
  for(U64 d=1;n/d>=2;d*=2)nodes.insert(n/d);
  for(unsigned k=2;;k++) {
    U64 rt=iroot(n,k);
    if(rt<3)break;
    for(U64 v=rt;v>=2;v/=2)nodes.insert(v);
  }
  for(U64 v:nodes) {
    unsigned key=v<=root?v:root+n/v;
    std::cout<<v;
    for(unsigned r=0;r<2;r++)for(unsigned j=0;j<4;j++)std::cout<<' '<<decimal(a[key][r][j]);
    std::cout<<'\n';
  }
  std::cerr<<"n="<<n<<" root="<<root<<" large_nodes="<<big
    <<" states="<<a.size()<<" state_bytes="<<a.size()*sizeof(Row)
    <<" odd_base_primes="<<primes<<" quotient_updates="<<updates
    <<" moment_updates="<<8*updates
    <<" sieve_seconds="<<std::chrono::duration<double>(sieve_end-sieve_begin).count()
    <<" total_seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()
    <<" max_initial_cube_at_cap="<<decimal(std::max(cap[0][3],cap[1][3]))
    <<" all_checked_arithmetic_passed=true\n";
  return std::cout?0:1;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
