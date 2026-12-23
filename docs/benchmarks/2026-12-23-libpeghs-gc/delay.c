#include <pthread.h>
#include <string.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdio.h>
#include <unistd.h>
#include <mach-o/dyld.h>
static pthread_mutex_t*T; static int us=0; static _Atomic int cnt;
static __thread int k;
static void find(void){ if(T)return; for(uint32_t i=0;i<_dyld_image_count();i++){const char*n=_dyld_get_image_name(i); if(n&&strstr(n,"libHSrts")){us=getenv("IP_US")?atoi(getenv("IP_US")):2000; T=(void*)((char*)_dyld_get_image_header(i)+strtoull(getenv("IP_OFF"),0,16));}} }
static int L(pthread_mutex_t*m){ if(!k){char b[64]="";pthread_getname_np(pthread_self(),b,64); if(b[0]){k=strcmp(b,"nonmoving-mark")?1:2; if(k==2)find();} }
 if(k==2&&m==T){cnt++;usleep(us);} return pthread_mutex_lock(m);}
__attribute__((destructor)) static void e(void){fprintf(stderr,"delayed %d\n",cnt);}
__attribute__((used)) static struct{const void*r;const void*o;} i_ __attribute__((section("__DATA,__interpose")))={(const void*)(uintptr_t)&L,(const void*)(uintptr_t)&pthread_mutex_lock};
