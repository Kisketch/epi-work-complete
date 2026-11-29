// R-D adversarial search (float PRE-SCREEN only; every reported value is recomputed exactly by rd_run.py).
// State = (word b_0..b_{L-1}, defects m_n in {-1,0,1}, sign sg=+1/-1), L<=40: y_{n+L} = sg*y_n  (sg=-1 <=> beta-period 2L).
// One EVALUATION = full recomputation of x_n,v_n,theta_n,y_n and max_n dist(y_n,Z)/theta_n.  There is no cache.
// argv: seed nevals mode [PS] ; stdin: start "L sg b.. m.."
// mode 0: unrestricted; 1: taboo = words that are powers of (1,2) ; 2: need a defect at a letter>=3 ; 3: need a letter>=10 ; 4: need two
//   adjacent nonzero defects ; modes 1-4 return K=9 if the constraint fails.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
typedef unsigned long long u64; static u64 s0;
static u64 rn(void){ s0+=0x9E3779B97F4A7C15ULL; u64 z=s0; z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31);}
static double ru(void){ return (rn()>>11)*(1.0/9007199254740992.0);}
#define MX 40
typedef struct{int L,sg,b[MX],m[MX];} St;
static int mode; static u64 evals=0; static double pen; // pen = sum_n max(0,R_n-1/sqrt3), set by ev()
static double ev(const St*s){
  int L=s->L; evals++;
  int nz=0,d3=0,big=0,adj=0,pw=1;
  for(int i=0;i<L;i++){ if(s->m[i]){nz=1; if(s->b[i]>=3)d3=1; if(L>1&&s->m[(i+1)%L])adj=1;} if(s->b[i]>=10)big=1; }
  if(L%2) pw=0; else for(int i=0;i<L;i++) if(!(s->b[i]==1+((i+(s->b[0]==2))&1))) pw=0;
  if(!nz||(mode==1&&pw)||(mode==2&&!d3)||(mode==3&&!big)||(mode==4&&!adj)) return 9;
  double x[MX],v[MX],th[MX],c[MX],F[MX],H[MX]; int T=L; while(T<60)T+=L; T+=L;
  double t=0.5; for(int n=T-1;n>=0;n--){ x[n%L]=t; t=1/(s->b[n%L]+t);}  // x_n=1/[b_{n+1};..] : t before update is tail after n
  t=0.5; for(int n=0;n<T;n++){ v[n%L]=t; t=1/(s->b[n%L]+t);}
  for(int n=0;n<L;n++){ th[n]=1/(s->b[n]+x[n]+v[n]); c[n]=-s->m[n]*th[n]; }
  double f=0; int W=T/L; double sgn=1; // run W wraps; the value at wrap w is y on [wL,(w+1)L) of a sign-twisted sequence
  for(int w=0;w<W;w++){ for(int n=0;n<L;n++){ int pr=n?n-1:L-1; f=c[n]-x[pr]*f; F[n]=f;} f*=s->sg; }
  f=0; for(int w=0;w<W;w++){ for(int n=L-1;n>=0;n--){ int nx=n+1<L?n+1:0; f=c[n]+v[nx]*f; H[n]=f;} f*=s->sg; }
  (void)sgn; double K=0,md=0; pen=0;
  for(int n=0;n<L;n++){ double y=F[n]+H[n]-c[n]; y-=rint(y); y=fabs(y); if(y>md)md=y; if(y/th[n]>K)K=y/th[n]; if(y/th[n]>0.5773502691896257)pen+=y/th[n]-0.5773502691896257; }
  if(md<1e-7) return 9;   // numerically a lattice point (beta in Z alpha+Z): excluded, not a counterexample
  return K; }
static double PS=0; // probability of drawing a letter from 1..4; 0 = pure log-uniform on 1..1000 (the spec)
static int lt(void){ double r=ru(); if(r<PS) return 1+(int)(rn()%4); return (int)exp(ru()*log(1000.999)); }
static void mv(St*s){ int L=s->L,i=rn()%L,j=rn()%L; switch(rn()%10){
  case 0: s->b[i]+=(rn()&1)?1:-1; if(s->b[i]<1)s->b[i]=1; if(s->b[i]>1000)s->b[i]=1000; break;
  case 1: s->b[i]=lt(); break;
  case 2: case 3: s->m[i]=(int)(rn()%3)-1; break;
  case 4: if(L<MX){ for(int k=L;k>i;k--){s->b[k]=s->b[k-1];s->m[k]=s->m[k-1];} s->b[i]=lt(); s->m[i]=(int)(rn()%3)-1; s->L++; } break;
  case 5: if(L>1){ for(int k=i;k<L-1;k++){s->b[k]=s->b[k+1];s->m[k]=s->m[k+1];} s->L--; } break;
  case 6: { int t=s->b[i];s->b[i]=s->b[j];s->b[j]=t; } break;
  case 7: { int t=s->m[i];s->m[i]=s->m[j];s->m[j]=t; } break;
  case 8: { int l=1+rn()%4; if(L+l<=MX){ int st=rn()%L,tb[4],tm[4],f=(rn()&1)?1:-1; for(int k=0;k<l;k++){tb[k]=s->b[(st+k)%L];tm[k]=f*s->m[(st+k)%L];}
        for(int k=L-1;k>=i;k--){s->b[k+l]=s->b[k];s->m[k+l]=s->m[k];} for(int k=0;k<l;k++){s->b[i+k]=tb[k];s->m[i+k]=tm[k];} s->L+=l; } } break;
  case 9: if(rn()&1) s->sg=-s->sg; else s->m[i]=-s->m[i]; break; } }
int main(int ac,char**av){ if(ac<4) return 2; s0=strtoull(av[1],0,10)*1000003ULL+17; u64 NE=strtoull(av[2],0,10); mode=atoi(av[3]); if(ac>4) PS=atof(av[4]);
  St st,cur,best; if(scanf("%d %d",&st.L,&st.sg)!=2) return 2; for(int i=0;i<st.L;i++) if(scanf("%d",&st.b[i])!=1) return 2;
  for(int i=0;i<st.L;i++) if(scanf("%d",&st.m[i])!=1) return 2;
  if(st.L<1||st.L>MX) return 2;
  cur=st; pen=0; double kb=ev(&cur),kc=kb+0.1*pen; best=cur; u64 low=0;
  while(evals<NE){ double fr=(double)evals/NE; double T=0.15*pow(1e-3,fmod(fr*4,1.0));   // 4 reheats
    St nw=cur; mv(&nw); if(rn()%3==0) mv(&nw); pen=0; double k=ev(&nw), o=k+0.1*pen;
    if(k<1/3.0-1e-7) low++;
    if(o<=kc||ru()<exp((kc-o)/T)){cur=nw;kc=o;} if(k<kb-1e-13){kb=k;best=nw;} }
  printf("R %.12f %llu %llu | %d %d |",kb,evals,low,best.L,best.sg); for(int i=0;i<best.L;i++)printf(" %d",best.b[i]); printf(" |"); for(int i=0;i<best.L;i++)printf(" %d",best.m[i]); puts(""); puts("END"); return 0;}
