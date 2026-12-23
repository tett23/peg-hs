#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/resource.h>
#include "peghs.h"
static char *rd(const char*p,size_t*n){FILE*f=fopen(p,"rb");if(!f){perror(p);exit(1);}fseek(f,0,2);*n=ftell(f);rewind(f);char*b=malloc(*n+64);fread(b,1,*n,f);b[*n]=0;fclose(f);return b;}
static double now(void){return clock_gettime_nsec_np(CLOCK_MONOTONIC)/1e6;}
static double cpu(void){struct rusage r;getrusage(RUSAGE_SELF,&r);return r.ru_utime.tv_sec*1e3+r.ru_utime.tv_usec/1e3+r.ru_stime.tv_sec*1e3+r.ru_stime.tv_usec/1e3;}
static int cmp(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return x<y?-1:x>y;}
static peghs_grammar*g;
static size_t parse(const char*s,size_t n){uint8_t*o=0;size_t on=0;int r=peghs_parse(g,(const uint8_t*)s,n,PEGHS_CBOR_CST,&o,&on);if(r){fprintf(stderr,"rc %d\n",r);exit(1);}peghs_free(o);return on;}
/* b lsp FILE N GAPMS | b batch FILES... */
int main(int c,char**v){size_t rn;char*req=rd("req.json",&rn);double t0=now();uint8_t*d=0;size_t dn;
 if(peghs_grammar_load((uint8_t*)req,rn,&g,&d,&dn)){puts("load");return 1;}peghs_free(d);
 struct rusage r; size_t out=0,in=0;
 if(!strcmp(v[1],"lsp")){size_t n;char*s=rd(v[2],&n);int N=atoi(v[3]),gap=atoi(v[4]);double*t=malloc(N*8);
  for(int i=0;i<5;i++)parse(s,n);double c0=cpu();
  for(int i=0;i<N;i++){/* an edit: a comment of a changing length at the end */int k=snprintf(s+n,60,"\n// %0*d\n",1+i%20,i);double a=now();out=parse(s,n+k);t[i]=now()-a;if(gap){struct timespec q={0,gap*1000000L};nanosleep(&q,0);}}
  double cc=(cpu()-c0)/N;qsort(t,N,8,cmp);getrusage(RUSAGE_SELF,&r);
  printf("lsp bytes=%zu n=%d p50=%.1f p95=%.1f p99=%.1f max=%.1f cpu/req=%.1f rss=%.0f\n",n,N,t[N/2],t[N*95/100],t[N*99/100],t[N-1],cc,r.ru_maxrss/1048576.0);
 }else{for(int i=2;i<c;i++){size_t n;char*s=rd(v[i],&n);in+=n;out+=parse(s,n);free(s);}getrusage(RUSAGE_SELF,&r);
  printf("batch bytes=%zu out=%zu wall=%.0f cpu=%.0f rss=%.0f\n",in,out,now()-t0,cpu(),r.ru_maxrss/1048576.0);}
}
