// Programs of locks on the first n primes, in the whole's own history, exact in whole numbers mod 2^64.
// A relation takes each mode at most once. A lock exchanges it with a fresh mode that stands near zero (used once). When a held relation has drifted out
// of the window it is locked again if a fresh mode stands ready, and let go if not. Fresh modes come in at S for each unit of label.
// gcc -D_GNU_SOURCE -O3 -march=native -o programs programs.c -lm ; ./programs n S T w t0 [dt [1]]
// With the last 1, S is an energy for each unit of label, and a fresh mode r costs log r, one quantum.
// No random numbers: the start is the state of the history at the label t0. At the end every lock is undone, and the start has to come back bit for bit.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
typedef uint64_t U; typedef int64_t I;
#define TURN 18446744073709551616.0L
static int isp(int x){for(int d=2;d*d<=x;d++)if(x%d==0)return 0;return x>1;}
static U ph(long double lab,int p){long double r=lab*logl(p)/(2*M_PIl); r-=floorl(r); return (U)(r*TURN);}
typedef struct{int k,q,r;U off;I tick;}Ev;
int main(int c,char**v){
  int n=atoi(v[1]);double S=atof(v[2]),T=atof(v[3]),w=atof(v[4]);long double t0=strtold(v[5],0);double dt=c>6?atof(v[6]):0.004;I steps=T/dt;
  int P[32];int x=2;for(int i=0;i<n;x++)if(isp(x))P[i++]=x;
  U th[32],rt[32],th0[32];for(int i=0;i<n;i++){th[i]=th0[i]=ph(t0,P[i]);rt[i]=(U)(dt*logl(P[i])/(2*M_PIl)*TURN);}
  int h1=n/2,h2=n-h1,N1=1,N2=1;for(int i=0;i<h1;i++)N1*=3;for(int i=0;i<h2;i++)N2*=3;int NK=N1*N2;
  int maxF=(int)(S*T)+8;U*f=malloc(8*maxF),*fr=malloc(8*maxF),*f0=malloc(8*maxF);char*used=calloc(maxF,1);I*born=malloc(8*maxF);int F=0,lo=0;x=P[n-1]+1;
  Ev*ev=malloc(sizeof(Ev)*(maxF+8));int E=0;
  int paid=c>7&&atoi(v[7]);double paidout=0;U W=(U)(w/(2*M_PI)*TURN),A=W/4;
  int held[32],hq[32],H=0;I since[32];double*D=malloc(8*NK);unsigned*mask=malloc(4*NK);
  #define C(k,i) ((i)<h1?((k)/N2/p3[i])%3-1:((k)%N2/p3[(i)-h1])%3-1)
  int p3[16];p3[0]=1;for(int i=1;i<16;i++)p3[i]=p3[i-1]*3;
  for(int k=0;k<NK;k++){D[k]=0;mask[k]=0;for(int i=0;i<n;i++){int z=C(k,i);D[k]+=z*log(P[i]);if(z)mask[k]|=1u<<i;}}
  U*a1=malloc(8*N1),*a2=malloc(8*N2);
  double sumH[8]={0},sumD[8]={0},sumM[8]={0};I cnt[8]={0},free_[8]={0};int lock8[8]={0},let8[8]={0};double life[8]={0};
  double longest=0;int longk=0;
  for(I s=0;s<steps;s++){
    int oct=(int)(8*s/steps);
    for(int i=0;i<n;i++)th[i]+=rt[i];
    for(int j=lo;j<F;j++)f[j]+=fr[j];
    for(;F<maxF-1;){while(!isp(x))x++;if(paid?paidout+log(x)>S*dt*(s+1):F>=S*dt*(s+1))break;paidout+=log(x);f[F]=f0[F]=ph(t0+(s+1)*dt,x);fr[F]=(U)(dt*logl(x)/(2*M_PIl)*TURN);born[F]=s;F++;x++;}
    // ready list
    int R[4096],nR=0;for(int j=lo;j<F&&nR<4096;j++)if(!used[j]&&(U)(f[j]+A)<=2*A)R[nR++]=j;
    int iR=0;
    #define TELL(k) ({U u=0;for(int i=0;i<n;i++){int z=C(k,i);u+=(U)(I)z*th[i];}u;})
    #define DO(kk,qq) {int r=R[iR++];int z=C(kk,qq);U u=TELL(kk);if(z<0)u=-u;U o=u-f[r];th[qq]-=o;f[r]+=o;used[r]=1;ev[E++]=(Ev){kk,qq,r,o,s};lock8[oct]++;}
    for(int h=0;h<H;){U u=TELL(held[h]);if((U)(u+W)>2*W){if(iR<nR){DO(held[h],hq[h]);h++;}
        else{double L=(s-since[h])*dt;let8[oct]++;life[oct]+=L;if(L>longest){longest=L;longk=held[h];}H--;held[h]=held[H];hq[h]=hq[H];since[h]=since[H];}}else h++;}
    if(iR<nR&&H<n){ // take up the relation closest to zero that has a mode of its own and leaves the others theirs
      unsigned all=0,own=0;for(int h=0;h<H;h++){all|=mask[held[h]];own|=1u<<hq[h];}
      a1[0]=0;for(int m=0;m<N1;m++){U u=0;for(int i=0;i<h1;i++)u+=(U)(I)((m/p3[i])%3-1)*th[i];a1[m]=u;}
      for(int m=0;m<N2;m++){U u=0;for(int i=0;i<h2;i++)u+=(U)(I)((m/p3[i])%3-1)*th[h1+i];a2[m]=u;}
      U best=A;int bk=-1;
      for(int m=0;m<N1;m++)for(int l=0;l<N2;l++){U u=a1[m]+a2[l];U d=(I)u<0?-u:u;if(d<best){int k=m*N2+l;unsigned M=mask[k];if(M&&!(M&own)&&(M&~all)&&(M&(M-1))){best=d;bk=k;}}}
      if(bk>=0){unsigned g=mask[bk]&~all;int q=31-__builtin_clz(g);DO(bk,q);held[H]=bk;hq[H]=q;since[H]=s;H++;}
    }
    while(lo<F&&used[lo])lo++;
    sumH[oct]+=H;cnt[oct]++;free_[oct]+=nR-iR;for(int h=0;h<H;h++){sumD[oct]+=log10(fabs(D[held[h]]));sumM[oct]+=__builtin_popcount(mask[held[h]]);}
  }
  // undo
  {U*g=malloc(8*maxF);memcpy(g,f,8*maxF);int e=E-1;int ok=1;
   U y[32];memcpy(y,th,sizeof y);
   I now=steps-1;
   for(;e>=0;e--){I dts=now-ev[e].tick;for(int i=0;i<n;i++)y[i]-=rt[i]*(U)dts;now=ev[e].tick;
     Ev q=ev[e];y[q.q]+=q.off;}
   for(int i=0;i<n;i++){y[i]-=rt[i]*(U)(now+1);if(y[i]!=th0[i])ok=0;}
   printf("n %d S %g w %g  energy in %.0f  fresh %d used %d  undone exactly: %s\n",n,S,w,paidout,F,E,ok?"yes":"NO");}
  printf(" eighth  held  dimension  modes in each  drift(geo mean)  locks  let go  spare fresh\n");
  for(int o=0;o<8;o++){double h=sumH[o];printf("   %d   %6.2f  %6.2f     %5.2f        %9.2g      %6d  %6d  %8.1f\n",o+1,h/cnt[o],n-h/cnt[o],h?sumM[o]/h:0,h?pow(10,sumD[o]/h):0,lock8[o],let8[o],(double)free_[o]/cnt[o]);}
  printf(" at the end:");for(int h=0;h<H;h++){long a=1,b=1;for(int i=0;i<n;i++){int z=C(held[h],i);if(z>0)a*=P[i];if(z<0)b*=P[i];}printf(" %ld/%ld(%.2g, %.0f)",a>b?a:b,a>b?b:a,fabs(D[held[h]]),(steps-since[h])*dt);}
  printf("\n");
}
