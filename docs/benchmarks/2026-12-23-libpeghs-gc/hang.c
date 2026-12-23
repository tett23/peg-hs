#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdatomic.h>
#include "peghs.h"
static char *req; static size_t reqn; static char *src[64]; static size_t srcn[64]; static int ns;
static peghs_grammar *_Atomic G; static int W=3;
static char *rd(const char*p,size_t*n){FILE*f=fopen(p,"rb");fseek(f,0,2);*n=ftell(f);rewind(f);char*b=malloc(*n+1);fread(b,1,*n,f);b[*n]=0;fclose(f);return b;}
static void parse(peghs_grammar*g,const char*s,size_t n){uint8_t*o=0;size_t on=0;int r=peghs_parse(g,(const uint8_t*)s,n,PEGHS_JSON_CST,&o,&on);if(r)fprintf(stderr,"rc %d\n",r);peghs_free(o);}
static _Atomic int nextf;
static void*wk(void*a){for(;;){int i=atomic_fetch_add(&nextf,1);if(i>=ns)break;parse(G,src[i],srcn[i]);}return 0;}
static void*test(void*a){peghs_grammar*g=0;uint8_t*d=0;size_t dn=0;
 if(!G){int r=peghs_grammar_load((uint8_t*)req,reqn,&g,&d,&dn);if(r)fprintf(stderr,"load %d\n",r);peghs_free(d);peghs_grammar*e=0;if(!atomic_compare_exchange_strong(&G,&e,g))peghs_grammar_free(g);}
 parse(G,"fun main()\n  println(1)\n",24);
 pthread_t t[16];pthread_attr_t at;pthread_attr_init(&at);pthread_attr_setstacksize(&at,64<<20);
 for(int i=0;i<W;i++)pthread_create(&t[i],&at,wk,0);for(int i=0;i<W;i++)pthread_join(t[i],0);return 0;}
int main(int c,char**v){int T=atoi(v[1]);W=atoi(v[2]);req=rd("req.json",&reqn);FILE*f=fopen("files.txt","r");char l[512];int mx=atoi(v[3]);while(ns<mx&&fgets(l,512,f)){l[strcspn(l,"\n")]=0;src[ns]=rd(l,&srcn[ns]);ns++;}
 pthread_t t[16];pthread_attr_t at;pthread_attr_init(&at);pthread_attr_setstacksize(&at,64<<20);
 for(int i=0;i<T;i++)pthread_create(&t[i],&at,test,0);for(int i=0;i<T;i++)pthread_join(t[i],0);puts("ok");}
