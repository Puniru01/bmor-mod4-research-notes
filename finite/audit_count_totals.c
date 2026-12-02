/* Independent mod-4 prime counts by quotient-value combinatorial sieve.
 * Counts only: no first moments, hence no large-prime-sum overflow. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <inttypes.h>
typedef uint64_t U;
typedef struct { U count[2]; } G;
static G initial(U v){G g={{(v+3)/4-1,(v+1)/4}};return g;}
static void strike(G*d,const G*s,const G*l,unsigned p){
 unsigned swap=(p%4)/2;
 for(unsigned r=0;r<2;r++)d->count[r]-=s->count[r^swap]-l->count[r^swap];
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 char*e;U n=strtoull(argv[1],&e,10);
 if(*e||n<2||n>4000000000000ULL)return 2;
 unsigned root=1;while((U)(root+1)*(root+1)<=n)root++;
 unsigned big=(unsigned)(n/(root+1));
 G*a=calloc(root+big+1,sizeof(G));if(!a)return 1;
 for(unsigned v=1;v<=root;v++)a[v]=initial(v);
 for(unsigned i=1;i<=big;i++)a[root+i]=initial(n/i);
 for(unsigned p=3;p<=root;p+=2){
  unsigned residue=(p%4)/2;
  if(a[p].count[residue]==a[p-1].count[residue])continue;
  U square=(U)p*p;
  unsigned cutoff=(unsigned)(n/square<big?n/square:big);
  for(unsigned i=1;i<=cutoff;i++){
   U q=n/((U)i*p);
   unsigned key=q<=root?(unsigned)q:root+(unsigned)((U)i*p);
   strike(a+root+i,a+key,a+p-1,p);
  }
  for(unsigned v=root;v>=square;v--)strike(a+v,a+v/p,a+p-1,p);
 }
 G*g=a+root+1;
 printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n",n,g->count[0],g->count[1]);
 free(a);return 0;
}
