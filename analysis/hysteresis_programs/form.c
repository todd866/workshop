// Things that fall and lock, where each thing is a program: n prime modes of its own, with whole numbers of quanta. gcc -O3 -march=native -ffast-math -o form form.c -lm
// ./form N G n K T t0 [H [e [S]]] : n = modes in each thing (0: no locks), K = the coupling, H = how fast space opens at the start, e = the energy of a mode for each unit of log p, S = the coupling of a relation is K / (its height)^S.
// The pull is the slowing of clocks with depth, in its weak form. All is in whole numbers, there are no random numbers, and every run is undone bit for bit.
// A lock (Hysteresis.lean): a relation k between the modes of the two things, a mode q in it, a fresh empty mode r (the next prime). It takes the wave J to J + (J_r - J_q)(k - r).
// Its cost is J_q (log r - frequency k). It is made if it takes up the energy at which the two close, to within 2K (CoupledOscillators.goes_over: at least one half goes over).
// Two things in contact get one try in each unit TRY of label, the time an exchange takes.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
typedef int64_t I;
#define ONE 1099511627776.0
#ifndef TRY
#define TRY 64
#endif
#ifndef SH
#define SH 10 // half a step is 2^-SH
#endif
#ifndef FALL
#define FALL 1.0 // the coupling of a relation is less by this for each mode that it joins after two
#endif
#ifndef POOL
#define POOL 0 // the most modes that a try may draw on, counting those of the things that touch the two
#endif
#ifndef JOIN
#define JOIN 16 // the most modes that a relation may join
#endif
static int N,n;static double G,dt=2.0/(1<<SH),eps=0.03,K,e1=0.1;static I *X[3],*V[3];static double *x[3],*a[3];
static void pull(int sgn){
  for(int k=0;k<3;k++)for(int i=0;i<N;i++)x[k][i]=X[k][i]/ONE;
  for(int i=0;i<N;i++){double s0=0,s1=0,s2=0,p=x[0][i],q=x[1][i],r=x[2][i];
    for(int j=0;j<N;j++){double u=x[0][j]-p,v=x[1][j]-q,w=x[2][j]-r,d=u*u+v*v+w*w+eps*eps;d=1/(d*sqrt(d));s0+=u*d;s1+=v*d;s2+=w*d;}
    a[0][i]=s0;a[1][i]=s1;a[2][i]=s2;}
  for(int k=0;k<3;k++)for(int i=0;i<N;i++)V[k][i]+=sgn*(I)llrint(a[k][i]*G/N*dt*ONE);}
static void drift(int sgn){for(int k=0;k<3;k++)for(int i=0;i<N;i++)X[k][i]+=sgn*(V[k][i]>>SH);}
static double energy(void){double e=0;for(int i=0;i<N;i++){for(int k=0;k<3;k++){double v=V[k][i]/ONE;e+=v*v/2;}
  for(int j=0;j<i;j++){double d=eps*eps;for(int k=0;k<3;k++){double u=(X[k][i]-X[k][j])/ONE;d+=u*u;}e-=G/N/sqrt(d);}}return e/N;}
static int par[4096];static int root(int i){while(par[i]!=i)i=par[i]=par[par[i]];return i;}
static void clumps(double link,int*nc,int*big,int*in){for(int i=0;i<N;i++)par[i]=i;
  for(int i=0;i<N;i++)for(int j=0;j<i;j++){double d=0;for(int k=0;k<3;k++){double u=(X[k][i]-X[k][j])/ONE;d+=u*u;}if(d<link*link)par[root(i)]=root(j);}
  int*c=calloc(N,4);for(int i=0;i<N;i++)c[root(i)]++;*nc=*big=*in=0;for(int i=0;i<N;i++){if(c[i]>=3){++*nc;*in+=c[i];}if(c[i]>*big)*big=c[i];}free(c);}
static int isp(int p){for(int d=2;d*d<=p;d++)if(p%d==0)return 0;return p>1;}
static int *P,*J;static int np=2; // mode a of thing i: P[i*n+a], J[i*n+a]
static double lg[16],hi[17],lo[17],bestg,S=0; // the coupling of a relation is K / (its height)^S (CoupledOscillators.strength)
static double lz[17];static int cf[16],best[16],Q[16],m,qq,jq,got;
static void look(int s,int c,double f,double h,double t,double w){ // coefficients -1, 0, 1 with t <= f <= t + w, as near t as can be
  if(f+hi[s]<t||f+lo[s]>t+w||f+lo[s]-t>=bestg)return;
  if(s==m){double g=f-t;if(g>=0&&g<=w*(c>2?pow(FALL,c-2):1)*exp(-S*h)&&g<bestg){got=1;bestg=g;memcpy(best,cf,sizeof cf);}return;}
  if(s==qq){cf[s]=1;look(s+1,c,f+lg[s],h+lg[s],t,w);return;}
  cf[s]=0;look(s+1,c,f,h,t,w);if(c==JOIN)return;cf[s]=-1;look(s+1,c+1,f-lg[s],h+lg[s],t,w);
  if(Q[s]>=jq){cf[s]=1;look(s+1,c+1,f+lg[s],h+lg[s],t,w);}}
typedef struct{I t;int i,j,q,r,p,m,at[16];signed char k[16];I d[3];}Ev; // at: where its modes are
static void act(Ev*ev,int*Jr){ // the lock on the quanta. Done twice it is nothing.
  int*A=J+ev->at[ev->q],old=*A,z=*Jr-old;for(int s=0;s<ev->m;s++)if(s!=ev->q)J[ev->at[s]]+=z*ev->k[s];*A=*Jr;*Jr=old;}
int main(int c,char**v){N=atoi(v[1]);G=atof(v[2]);n=atoi(v[3]);K=atof(v[4]);double T=atof(v[5]);long double t0=strtold(v[6],0);double H=c>7?atof(v[7]):1;if(c>8)e1=atof(v[8]);if(c>9)S=atof(v[9]);I steps=T/dt;
  for(int k=0;k<3;k++){X[k]=calloc(N,8);V[k]=calloc(N,8);x[k]=calloc(N,8);a[k]=calloc(N,8);}
  int p=2;for(int i=0;i<N;){double y[6];for(int k=0;k<6;){if(isp(p)){long double z=t0*logl(p)/6.283185307179586L;y[k++]=2*(double)(z-floorl(z))-1;}p++;}
    if(y[0]*y[0]+y[1]*y[1]+y[2]*y[2]<1){for(int k=0;k<3;k++){X[k][i]=y[k]*ONE;V[k][i]=(I)((H*y[k]+0.1*y[k+3])*ONE);}i++;}}
  P=calloc(N*n+1,4);J=calloc(N*n+1,4);
  for(int s=0;s<N*n;s++){while(!isp(np))np++;P[s]=np++;long double z=t0*logl(P[s])/2.7L;J[s]=1+(int)(3*(z-floorl(z)));}
  size_t B=8*N;I*S0=malloc(6*B);for(int k=0;k<3;k++){memcpy(S0+k*N,X[k],B);memcpy(S0+(3+k)*N,V[k],B);}
  int*J0=malloc(4*N*n+4),*P0=malloc(4*N*n+4);memcpy(J0,J,4*N*n);memcpy(P0,P,4*N*n);
  Ev*ev=0;int*jr=0;I E=0,cap=0,tries=0;double e0=energy(),out=0,modes=0,pool=0;
  for(I s=0;s<steps;s++){drift(1);pull(1);drift(1);
    if(n)for(int i=0;i<N;i++)for(int j=0;j<i;j++){if((s+i*31+j*17)%TRY)continue;double u[3],w[3],r=0,uw=0;
      for(int k=0;k<3;k++){u[k]=(X[k][i]-X[k][j])/ONE;r+=u[k]*u[k];}if(r>4*eps*eps)continue;
      for(int k=0;k<3;k++){w[k]=(V[k][i]-V[k][j])/ONE;uw+=u[k]*w[k];}if(uw>=0)continue;
      double e=uw*uw/r/4;if(e<=2*K&&S==0)continue; // the energy at which they close, for each unit of mass of a thing
      tries++;while(!isp(np))np++;double lr=log(np);m=2*n;int at[16];for(int b=0;b<n;b++){at[b]=i*n+b;at[n+b]=j*n+b;}
      if(POOL>=m+n)for(int l=0;l<N&&m+n<=POOL;l++){if(l==i||l==j)continue; // and the modes of what touches either of the two
        double di=0,dj=0;for(int k=0;k<3;k++){double y=(X[k][l]-X[k][i])/ONE,z=(X[k][l]-X[k][j])/ONE;di+=y*y;dj+=z*z;}
        if(fmin(di,dj)<4*eps*eps)for(int b=0;b<n;b++)at[m++]=l*n+b;}
      for(int b=0;b<m;b++){lg[b]=log(P[at[b]]);Q[b]=J[at[b]];}pool+=m;
      double g=1e9;int bk[16],bq=-1;
      for(qq=0;qq<m;qq++){jq=Q[qq];if(!jq)continue;hi[m]=lo[m]=0;for(int b=m-1;b>=0;b--){hi[b]=hi[b+1]+(b==qq||Q[b]>=jq?lg[b]:0);lo[b]=lo[b+1]+(b==qq?lg[b]:-lg[b]);}
        double f=e1*jq;bestg=fmin(g/f,1e9);got=0;look(0,1,0,lr,lr-e/f,fmin(2*K*exp(-S*lr),e)/f);if(got){g=bestg*f;memcpy(bk,best,sizeof bk);bq=qq;}}
      if(bq<0)continue;
      if(E==cap){cap=cap?2*cap:1024;ev=realloc(ev,cap*sizeof(Ev));jr=realloc(jr,cap*4);}
      Ev q={s,i,j,bq,np++,0,m,{0},{0},{0}};memcpy(q.at,at,sizeof at);double cost=e-g,z=1-sqrt(fmax(0,1-cost/e));for(int b=0;b<m;b++)if(bk[b]){q.k[b]=bk[b];modes++;}
      for(int k=0;k<3;k++){q.d[k]=(I)llrint(z*uw/r*u[k]/2*ONE);V[k][i]-=q.d[k];V[k][j]+=q.d[k];}
      jr[E]=0;act(&q,jr+E);out+=cost/N; // the fresh mode takes the place of the one that is now empty, which stands by as the record
      int*pp=P+at[bq],*jj=J+at[bq];q.p=*pp;*pp=q.r;int h=*jj;*jj=jr[E];jr[E]=h;ev[E++]=q;}
    if((s+1)%(steps/8)==0){int nc,b,in;clumps(3*eps,&nc,&b,&in);printf("%s%d/%d/%d",s+1==steps/8?"":" ",nc,b,in);}}
  double ee=energy(),qe=0;for(int s=0;s<N*n;s++)qe+=J[s]*log(P[s])-J0[s]*log(P0[s]);int neg=0;for(int s=0;s<N*n;s++)neg+=J[s]<0;
  I e=E-1;for(I s=steps-1;s>=0;s--){for(;e>=0&&ev[e].t==s;e--){Ev q=ev[e];for(int k=0;k<3;k++){V[k][q.i]+=q.d[k];V[k][q.j]-=q.d[k];}
      int o=q.at[q.q];P[o]=q.p;int h=J[o];J[o]=jr[e];jr[e]=h;act(&q,jr+e);if(jr[e])neg++;}drift(-1);pull(-1);drift(-1);}
  int ok=!memcmp(J0,J,4*N*n)&&!memcmp(P0,P,4*N*n);for(int k=0;k<3;k++)ok&=!memcmp(S0+k*N,X[k],B)&&!memcmp(S0+(3+k)*N,V[k],B);
  printf("  | G %g n %d K %g S %g tries %ld locks %ld modes in each %.1f held %.4g quanta energy %.4g energy %.3g -> %.3g missing %.2g negative %d pool %.1f undone %s\n",G,n,K,S,(long)tries,(long)E,E?modes/E:0,out,qe*e1/N,e0,ee,ee+out-e0,neg,tries?pool/tries:0,ok?"yes":"NO");}
