// Two oscillators held in contact: the lock rule of ../hysteresis_programs/programs.c, on two sets of modes A and B, exact in whole numbers mod 2^64.
// A relation that joins m modes has the window w * l^(m-2): its coupling, and so the width of its resonance, falls by l for each mode more.
// Modes are numbers x with the frequency log x. They need not be primes: other numbers of the same density are the backdrop.
// gcc -D_GNU_SOURCE -O3 -march=native -o contact contact.c -lm ; ./contact A B S T w t0 l [dt [top]]     (A, B: lists like 2,7,13)
// top: the most modes a relation may join. 2 is pairs only; leave it out for no limit.
// With A and B the two halves of the first n primes and l = 1 this is programs.c, line for line.
// No random numbers. At the end every lock is undone, and the start has to come back bit for bit.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
typedef uint64_t U; typedef int64_t I;
#define TURN 18446744073709551616.0L
static int isp(int x){for(int d=2;d*d<=x;d++)if(x%d==0)return 0;return x>1;}
static U ph(long double lab,long double p){long double r=lab*logl(p)/(2*M_PIl); r-=floorl(r); return (U)(r*TURN);}
typedef struct{int k,q,r;U off;I tick;}Ev;
int main(int c,char**v){
  if(c<8){fprintf(stderr,"contact A B S T w t0 l [dt]\n");return 2;}
  long double P[32];int n=0,nA=0;for(int a=1;a<=2;a++){char*q=v[a];while(*q){P[n++]=strtold(q,&q);if(*q==',')q++;if(n>=28)break;}if(a==1)nA=n;}
  double S=atof(v[3]),T=atof(v[4]),w=atof(v[5]);long double t0=strtold(v[6],0);double l=atof(v[7]);double dt=c>8?atof(v[8]):0.004;int top_=c>9?atoi(v[9]):99;I steps=T/dt;
  if(n<2||n>14||nA<1||nA>=n){fprintf(stderr,"2 to 14 modes, some in each\n");return 2;}
  int x=2;long double top=0;for(int i=0;i<n;i++)if(P[i]>top)top=P[i];
  U th[32],rt[32],th0[32];for(int i=0;i<n;i++){th[i]=th0[i]=ph(t0,P[i]);rt[i]=(U)(dt*logl(P[i])/(2*M_PIl)*TURN);}
  int h1=nA,h2=n-h1,N1=1,N2=1;for(int i=0;i<h1;i++)N1*=3;for(int i=0;i<h2;i++)N2*=3;int NK=N1*N2;
  int maxF=(int)(S*T)+8;U*f=malloc(8*maxF),*fr=malloc(8*maxF),*f0=malloc(8*maxF);char*used=calloc(maxF,1);I*born=malloc(8*maxF);int F=0,lo=0;x=(int)top+1;
  Ev*ev=malloc(sizeof(Ev)*(maxF+8));int E=0;
  int paid=0;double paidout=0;U W=(U)(w/(2*M_PI)*TURN),A=W/4;
  int held[32],hq[32],H=0;I since[32];double*D=malloc(8*NK);unsigned*mask=malloc(4*NK);
  #define C(k,i) ((i)<h1?((k)/N2/p3[i])%3-1:((k)%N2/p3[(i)-h1])%3-1)
  int p3[16];p3[0]=1;for(int i=1;i<16;i++)p3[i]=p3[i-1]*3;
  U*Ak=malloc(8*NK);unsigned mA=(1u<<nA)-1;
  for(int k=0;k<NK;k++){D[k]=0;mask[k]=0;for(int i=0;i<n;i++){int z=C(k,i);D[k]+=z*logl(P[i]);if(z)mask[k]|=1u<<i;}int m=__builtin_popcount(mask[k]);Ak[k]=m<2||m>top_?0:(U)(A*pow(l,m-2));}
  U*a1=malloc(8*N1),*a2=malloc(8*N2);
  double sumH[8]={0},sumD[8]={0},sumM[8]={0},sumX[8]={0};I cnt[8]={0},free_[8]={0};int lock8[8]={0},let8[8]={0};double life[8]={0};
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
    for(int h=0;h<H;){U u=TELL(held[h]);U Wk=4*Ak[held[h]];if((U)(u+Wk)>2*Wk){if(iR<nR){DO(held[h],hq[h]);h++;}
        else{double L=(s-since[h])*dt;let8[oct]++;life[oct]+=L;if(L>longest){longest=L;longk=held[h];}H--;held[h]=held[H];hq[h]=hq[H];since[h]=since[H];}}else h++;}
    if(iR<nR&&H<n){ // take up the relation closest to zero that has a mode of its own and leaves the others theirs
      unsigned all=0,own=0;for(int h=0;h<H;h++){all|=mask[held[h]];own|=1u<<hq[h];}
      a1[0]=0;for(int m=0;m<N1;m++){U u=0;for(int i=0;i<h1;i++)u+=(U)(I)((m/p3[i])%3-1)*th[i];a1[m]=u;}
      for(int m=0;m<N2;m++){U u=0;for(int i=0;i<h2;i++)u+=(U)(I)((m/p3[i])%3-1)*th[h1+i];a2[m]=u;}
      U best=A;int bk=-1;
      for(int m=0;m<N1;m++)for(int j=0;j<N2;j++){U u=a1[m]+a2[j];U d=(I)u<0?-u:u;if(d<best){int k=m*N2+j;unsigned M=mask[k];if(d<Ak[k]&&!(M&own)&&(M&~all)){best=d;bk=k;}}}
      if(bk>=0){unsigned g=mask[bk]&~all;int q=31-__builtin_clz(g);DO(bk,q);held[H]=bk;hq[H]=q;since[H]=s;H++;}
    }
    while(lo<F&&used[lo])lo++;
    sumH[oct]+=H;cnt[oct]++;free_[oct]+=nR-iR;for(int h=0;h<H;h++){sumD[oct]+=log10(fabs(D[held[h]]));sumM[oct]+=__builtin_popcount(mask[held[h]]);sumX[oct]+=(mask[held[h]]&mA)&&(mask[held[h]]&~mA);}
  }
  // undo
  {U*g=malloc(8*maxF);memcpy(g,f,8*maxF);int e=E-1;int ok=1;
   U y[32];memcpy(y,th,sizeof y);
   I now=steps-1;
   for(;e>=0;e--){I dts=now-ev[e].tick;for(int i=0;i<n;i++)y[i]-=rt[i]*(U)dts;now=ev[e].tick;
     Ev q=ev[e];y[q.q]+=q.off;}
   for(int i=0;i<n;i++){y[i]-=rt[i]*(U)(now+1);if(y[i]!=th0[i])ok=0;}
   printf("n %d of them A %d top %d  S %g w %g l %g  fresh %d used %d  undone exactly: %s\n",n,nA,top_,S,w,l,F,E,ok?"yes":"NO");}
  printf(" eighth  held  dimension  modes in each  drift(geo mean)  locks  let go  spare fresh  across\n");
  for(int o=0;o<8;o++){double h=sumH[o];printf("   %d   %6.2f  %6.2f     %5.2f        %9.2g      %6d  %6d  %8.1f  %5.2f\n",o+1,h/cnt[o],n-h/cnt[o],h?sumM[o]/h:0,h?pow(10,sumD[o]/h):0,lock8[o],let8[o],(double)free_[o]/cnt[o],h?sumX[o]/h:0);}
  printf(" at the end:");for(int h=0;h<H;h++){unsigned M=mask[held[h]];printf(" [");for(int i=0;i<n;i++){int z=C(held[h],i);if(i==nA)printf("|");printf("%c",z>0?'+':z<0?'-':'0');}printf("](%d modes, %.2g, %.0f)",__builtin_popcount(M),fabs(D[held[h]]),(steps-since[h])*dt);}
  printf("\n");
}
