/* External exact prime counts for deterministic geometric cells.
 * Outputs ONLY c1 c3 for each (left,right], without first moments.
 * Variable output cells are internally sieved in <= 1e6 integer tiles.
 * Small-prime wheel 3*5*7*11*13*17; all other odd multiples start at
 * max(p^2, first odd multiple strictly above START).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <time.h>

typedef uint64_t U;
enum { MAX_WIDTH=1000000, MAX_ODDS=MAX_WIDTH/2, PERIOD=3*5*7*11*13*17 };
static U parse(const char*s){char*e;U x=strtoull(s,&e,10);if(!*s||*e)exit(2);return x;}
static unsigned root(U n){unsigned l=0,h=2000001;while(h-l>1){unsigned m=l+(h-l)/2;if((U)m*m<=n)l=m;else h=m;}return l;}
static U next_right(U left,U end){
    U den=left<16000000000ULL?32768:16384;
    U right=left+4*(left/(4*den));
    const U stops[]={16000000000ULL,20000000000ULL,80000000000ULL};
    for(unsigned i=0;i<3;i++)if(left<stops[i]&&right>stops[i])right=stops[i];
    return right<end?right:end;
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    U start=parse(argv[1]),end=parse(argv[2]);
    if(start<1000000||start>=end||end>4000000000000ULL||start%4||end%4)return 2;
    unsigned r=root(end),np=0,active=0;
    unsigned char*composite=calloc(r+1,1),*alive=malloc(MAX_ODDS),*wheel=malloc(PERIOD+MAX_ODDS);
    unsigned*primes=malloc((r+1)*sizeof(unsigned));U*next=malloc((r+1)*sizeof(U));
    if(!composite||!alive||!wheel||!primes||!next)return 1;
    for(unsigned p=2;(U)p*p<=r;p++)if(!composite[p])for(unsigned j=p*p;j<=r;j+=p)composite[j]=1;
    for(unsigned p=19;p<=r;p+=2)if(!composite[p]){
        primes[np]=p;U first=(start/p+1)*p;if(!(first&1))first+=p;
        if(first<(U)p*p)first=(U)p*p;
        next[np++]=first;
    }
    for(unsigned j=0;j<PERIOD;j++){unsigned n=2*j+1;wheel[j]=n%3&&n%5&&n%7&&n%11&&n%13&&n%17;}
    for(unsigned j=PERIOD;j<PERIOD+MAX_ODDS;j++)wheel[j]=wheel[j-PERIOD];
    U cells=0,progress=start+10000000000ULL;clock_t begin=clock();
    for(U left=start;left<end;){
        U right=next_right(left,end),c1=0,c3=0;
        for(U tile=left;tile<right;){
            U tr=tile+MAX_WIDTH;if(tr>right)tr=right;
            unsigned odds=(unsigned)((tr-tile)/2);
            memcpy(alive,wheel+(tile/2)%PERIOD,odds);
            while(active<np&&(U)primes[active]*primes[active]<=tr)active++;
            for(unsigned k=0;k<active;k++){
                if(next[k]<=tile){fprintf(stderr,"next invariant failure\n");return 3;}
                U j=(next[k]-tile-1)/2;
                for(;j<odds;j+=primes[k])alive[j]=0;
                next[k]=tile+1+2*j;
            }
            for(unsigned j=0;j<odds;j+=2){c1+=alive[j];c3+=alive[j+1];}
            tile=tr;
        }
        printf("%" PRIu64 " %" PRIu64 "\n",c1,c3);cells++;left=right;
        if(left>=progress||left==end){
            fprintf(stderr,"count sieve through %" PRIu64 ", cells=%" PRIu64 ", CPU=%.2fs\n",left,cells,(double)(clock()-begin)/CLOCKS_PER_SEC);
            fflush(stderr);progress=left+10000000000ULL;
        }
    }
    if(ferror(stdout))return 1;
    free(composite);free(alive);free(wheel);free(primes);free(next);return 0;
}
