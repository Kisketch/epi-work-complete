// Algorithm A for R8-U5 (torsion-orbit enumeration).  Exact int64/__int128 only, no floats.
// stdin: one word per line "p b0 ... b_{p-1}".
// mode "N": all orbits of nonzero (s_{-1},s_0) mod N, 2<=N<=60, at phase j=0.  For every orbit the exact max of d/C_j
//   over its states.  Output: "W <word> | Delta | min: d C N x y | norb nlt13 neq13 nlt49" ; then one "E ..." line per orbit
//   with K^2 <= 1/3 (x,y = s_{n-1},s_n at phase 0).
// mode "F": for each k with kp<=16 and |det(M0^k-I)|<=2000000, enumerate ALL nonzero fixed points of M0^k on the torus;
//   output "F <word> | k D | x y" (numerators over D of (y_{n-1},y_n) at phase 0) for each with K^2<4/9, then "G <word> | k D count".
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll; typedef __int128 LL;
static int p; static ll b[64],C[64]; static ll tr,Delta;
static void mulr(ll M[4],ll a){ // M*[[a,1],[1,0]]
  ll A=M[0]*a+M[1],B=M[0],X=M[2]*a+M[3],Y=M[2]; M[0]=A;M[1]=B;M[2]=X;M[3]=Y;}
static void setup(void){
  for(int j=0;j<p;j++){ ll M[4]={1,0,0,1}; for(int i=0;i<p;i++) mulr(M,b[(j+i)%p]);
    C[j]=M[2]; if(j==0) tr=M[0]+M[3]; else if(tr!=M[0]+M[3]) {puts("TRACE-ERROR");exit(1);} }
  Delta=tr*tr-((p&1)?-4:4); }
static void pw(FILE*f){ for(int i=0;i<p;i++) fprintf(f,"%lld%s",b[i],i+1<p?",":""); }
static int cmpK(ll d,ll c,ll N,ll num,ll den){ // sign of Delta d^2/(N^2 c^2) - num/den
  LL l=(LL)Delta*d*d*den, r=(LL)N*N*c*c*num; return l<r?-1:l>r; }
static unsigned char vis[60*60];
static void modeN(void){
  ll bd=0,bc=1,bN=1,bx=0,by=0; int have=0; ll norb=0,n13=0,e13=0,n49=0; ll nchk=0,nnz=0,viol=0,n19=0;
  static ll Ex[200000][5]; int ne=0;
  for(int N=2;N<=60;N++){
    memset(vis,0,N*N); ll bm[64]; for(int j=0;j<p;j++) bm[j]=b[j]%N;
    for(int x0=0;x0<N;x0++)for(int y0=0;y0<N;y0++){ if(!x0&&!y0)continue; if(vis[x0*N+y0])continue;
      ll md=0,mc=1; int x=x0,y=y0;
      do{ vis[x*N+y]=1;
        for(int j=0;j<p;j++){ ll d=y<N-y?y:N-y; if(d*mc>md*C[j]){md=d;mc=C[j];}
          int t=(int)((bm[j]*y+x)%N); x=y;y=t; }
      }while(x!=x0||y!=y0);
      norb++;
      // P0: U0(b) on EVERY orbit, every index, every tie rounding: K*S_j >= |m|  <=>  md*(C_{j-1}+b_jC_j+C_{j+1}) >= |m|*mc*N  (sqrt(Delta) cancels)
      { int px=x0,py=y0; do{ for(int j=0;j<p;j++){ int t=(int)((bm[j]*py+px)%N);
            ll sc=C[(j+p-1)%p]+b[j]*C[j]+C[(j+1)%p];
            ll Y[3]={px,py,t}; int tie=0; for(int q=0;q<3;q++){ if(2*Y[q]>N) Y[q]-=N; else if(2*Y[q]==N) tie|=1<<q; }
            for(int c2=0;c2<8;c2++){ if(c2&~tie) continue;
              ll a0=(c2&1)?-Y[0]:Y[0],a1=(c2&2)?-Y[1]:Y[1],a2=(c2&4)?-Y[2]:Y[2];
              ll num=a2-b[j]*a1-a0; if(num%N){puts("DEFECT-ERROR");exit(1);} ll mm=llabs(num/N);
              nchk++; if(mm){ nnz++; if((LL)md*sc<(LL)mm*mc*N) viol++; } }
            px=py;py=t; } }while(px!=x0||py!=y0); }
      if(cmpK(md,mc,N,1,9)<0) n19++;
      int c=cmpK(md,mc,N,1,3); if(c<0)n13++; if(c==0)e13++; if(cmpK(md,mc,N,4,9)<0)n49++;
      if(c<=0&&ne<200000){Ex[ne][0]=md;Ex[ne][1]=mc;Ex[ne][2]=N;Ex[ne][3]=x0;Ex[ne][4]=y0;ne++;}
      if(!have||(LL)md*bc*bN<(LL)bd*mc*N){have=1;bd=md;bc=mc;bN=N;bx=x0;by=y0;}
    }}
  printf("W ");pw(stdout);printf(" | %lld | %lld %lld %lld %lld %lld | %lld %lld %lld %lld\n",Delta,bd,bc,bN,bx,by,norb,n13,e13,n49);
  printf("U ");pw(stdout);printf(" | %lld %lld %lld %lld\n",nchk,nnz,viol,n19);
  for(int i=0;i<ne;i++){printf("E ");pw(stdout);printf(" | %lld %lld %lld %lld %lld | %s\n",Ex[i][0],Ex[i][1],Ex[i][2],Ex[i][3],Ex[i][4],cmpK(Ex[i][0],Ex[i][1],Ex[i][2],1,3)<0?"LT":"EQ");}
}
static ll lim=2000000;
static void modeF(void){
  // state vector (x,y)=(y_{n-1},y_n); step (x,y)->(y, b y + x).  T = one period, T=[[T0,T1],[T2,T3]].
  ll T[4]={1,0,0,1}; for(int j=0;j<p;j++){ ll A=T[2],B=T[3],X=T[0]+b[j]*T[2],Y=T[1]+b[j]*T[3]; T[0]=A;T[1]=B;T[2]=X;T[3]=Y; }
  ll Q[4]={1,0,0,1};
  for(int k=1;k*p<=16;k++){
    LL q0=(LL)Q[0]*T[0]+(LL)Q[1]*T[2],q1=(LL)Q[0]*T[1]+(LL)Q[1]*T[3],q2=(LL)Q[2]*T[0]+(LL)Q[3]*T[2],q3=(LL)Q[2]*T[1]+(LL)Q[3]*T[3];
    LL det=((k*p)&1?-1:1)+1-(q0+q3); if(det==0){printf("Z ");pw(stdout);printf(" | %d\n",k);break;}
    LL D=det<0?-det:det; if(D>lim) break;   // D is increasing in k from k=1 on except tiny cases handled below
    Q[0]=q0;Q[1]=q1;Q[2]=q2;Q[3]=q3;
    ll D1=(ll)D, a=(ll)(q0-1),bb=(ll)q1,c=(ll)q2,d=(ll)(q3-1);   // A=T^k-I
    // z = adj(A) w / det, w over Z^2/A Z^2.  Equivalently the points z=(X,Y)/D with a X+bb Y = 0, c X+d Y = 0 mod D.
    // Enumerate w via HNF of the column lattice: gcd of first row g; reps 0<=w1<g, 0<=w2<D/g.
    ll g=llabs(a),h=llabs(bb); while(h){ll t=g%h;g=h;h=t;} if(g==0){printf("DEGEN\n");exit(1);}
    ll h2=D1/g; if(h2*g!=D1){printf("HNF-ERROR\n");exit(1);}
    ll sg=det<0?-1:1, cnt=0;
    ll dm=((sg*d)%D1+D1)%D1, bbm=((-sg*bb)%D1+D1)%D1, cm=((-sg*c)%D1+D1)%D1, am=((sg*a)%D1+D1)%D1;
    // threshold per phase: largest Y with 9 Delta Y^2 < 4 D^2 C^2
    ll th[64]; for(int j=0;j<p;j++){ ll lo=0,hi=D1; while(lo<hi){ll m=(lo+hi+1)/2; LL l=(LL)9*Delta*m; // l up to ~4e13*2e6=1e20
        // compare 9 Delta m^2 < 4 D^2 C^2 ; Delta<=~1e14? guard
        LL r=(LL)4*D1*D1*C[j]; // <=1.6e13*C
        // l*m < r*C[j] : l<=1e21,m<=2e6 ->1e27; r*C <=1e13*C^2
        if(l*m<r*C[j]) lo=m; else hi=m-1;} th[j]=lo; }
    ll LN=(ll)k*p, bmod[64]; for(int j=0;j<p;j++) bmod[j]=b[j]%D1;
    for(ll w1=0;w1<g;w1++){ ll X0=(ll)(((LL)dm*w1)%D1),Y0=(ll)(((LL)cm*w1)%D1);
      for(ll w2=0;w2<h2;w2++){
        if(w1||w2){
          ll x=X0,y=Y0; int ok=1; 
          for(ll n=0;n<LN;n++){ int j=n%p; ll dd=y<D1-y?y:D1-y; if(dd>th[j]){ok=0;break;} ll t=(bmod[j]*y+x)%D1; x=y;y=t; }
          if(ok){ if(x!=X0||y!=Y0){printf("NOTFIXED\n");exit(1);} cnt++; printf("F ");pw(stdout);printf(" | %d %lld | %lld %lld\n",k,D1,X0,Y0);} }
        X0+=bbm; if(X0>=D1)X0-=D1; Y0+=am; if(Y0>=D1)Y0-=D1; } }
    printf("G ");pw(stdout);printf(" | %d %lld %lld\n",k,D1,cnt);
  }
}
int main(int ac,char**av){ int N=ac>1&&av[1][0]=='N';
  while(scanf("%d",&p)==1){ for(int i=0;i<p;i++) if(scanf("%lld",&b[i])!=1) return 1; setup(); if(N)modeN();else modeF(); fflush(stdout);}
  puts("DONE"); return 0;}
