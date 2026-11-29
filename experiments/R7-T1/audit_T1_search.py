"""R7-T1 Step 4 审计：低值词搜索与反例搜索（类别 4）。
自带 C 源码（精确 __int128 交叉相乘），由本脚本写到临时目录并用 gcc 编译。
(1) 穷举: l<=9 的小字母表词; (2) 局部搜索（含回文与一般词），K<=400000。
每个低值词在 Python 中用 S.1 定义精确复算。输出低值词到 audit_T1_lowwords.txt（供 audit_T1_chain.py 用, K<=6000）。
运行: python3 audit_T1_search.py > audit_T1_search.out   （约数分钟；固定随机种子）"""
import os, subprocess, tempfile, random, itertools, time
from fractions import Fraction as F
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
C = r'''
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll; typedef __int128 LL;
/* 读入每行一个词；输出 m* = num/den, r, K（K<2 或 K>KM 时跳过） */
int main(int argc,char**argv){ ll KM=atoll(argv[1]); char line[4096];
 while(fgets(line,sizeof line,stdin)){ int l=0; ll w[64]; char*p=strtok(line," \n");
  while(p&&l<60){w[l++]=atoll(p);p=strtok(NULL," \n");}
  ll c[70],d[70]; c[0]=0;c[1]=1; int bad=0;
  for(int j=1;j<=l;j++){c[j+1]=w[j-1]*c[j]+c[j-1]; if(c[j+1]>KM){bad=1;break;}}
  if(bad||c[l+1]<2){puts("skip");continue;}
  ll K=c[l+1]; d[l+1]=0;d[l]=1; for(int j=l;j>=1;j--) d[j-1]=w[j-1]*d[j]+d[j+1];
  ll bn=2,bd=1,br=0;
  for(ll r=1;2*r<=K;r++){ ll n=0,e=1; int ok=1;
   for(int j=1;j<=l;j++){ ll x=(ll)((LL)c[j]*r%K); if(2*x>K)x=K-x; ll q=c[j]*d[j];
     if((LL)x*e>(LL)n*q){n=x;e=q; if((LL)n*bd>=(LL)bn*e){ok=0;break;}} }
   if(ok&&(LL)n*bd<(LL)bn*e){bn=n;bd=e;br=r;} }
  printf("%lld %lld %lld %lld\n",bn,bd,br,K); }
 return 0;}'''
_TD = tempfile.TemporaryDirectory(); TMP = _TD.name; EXE = os.path.join(TMP, 'ms')
open(EXE+'.c', 'w').write(C)
subprocess.run(['gcc', '-O2', '-o', EXE, EXE+'.c'], check=True)

def batch(args):
    ws, KM = args
    out = subprocess.run([EXE, str(KM)], input='\n'.join(' '.join(map(str, w)) for w in ws)+'\n',
                         capture_output=True, text=True, check=True).stdout.split('\n')
    res = []
    for w, o in zip(ws, out):
        if o != 'skip':
            n, d, r, K = map(int, o.split()); res.append((F(n, d), tuple(w), r, K))
    return res
def cont(x):
    a, b = 0, 1
    for w in x: a, b = b, w*b+a
    return b
def vdef(W, r):
    K = cont(W)
    return max(F(min(cont(W[:j])*r % K, -cont(W[:j])*r % K), cont(W[:j])*cont(W[j+1:])) for j in range(len(W)))
def chunks(it, n):
    it = iter(it)
    while True:
        c = list(itertools.islice(it, n))
        if not c: return
        yield c

if __name__ == '__main__':
    t0 = time.time(); allr = []; best = F(2); total = 0
    with Pool() as p:
        for l, M, KM in [(1,200,10**4),(2,40,10**4),(3,20,10**4),(4,10,10**4),(5,9,6000),(6,6,5000),(7,5,4000),(8,3,4000),(9,3,3000)]:
            cnt = 0; lb = None
            gen = ((ws, KM) for ws in chunks(itertools.product(range(1, M+1), repeat=l), 400))
            for res in p.imap_unordered(batch, gen):
                cnt += len(res)
                for x in res:
                    if lb is None or x < lb: lb = x
                    if x[0] < F(4, 5): allr.append(x)
            total += cnt
            print(f'穷举 l={l} w<={M} K<={KM}: 词数 {cnt}, 最小 m*={lb[0]} ~{float(lb[0]):.6f} W={lb[1]} r={lb[2]}', flush=True)
        rnd = random.Random(20261128); pool = {}
        for x in sorted(allr)[:300]: pool[x[1]] = x
        seen = set(pool)
        for it in range(60):
            cand = set(); top = sorted(pool.values())[:60]
            for x in top:
                for _ in range(40):
                    w = list(x[1]); op = rnd.random()
                    if op < .35:
                        j = rnd.randrange(len(w)); w[j] = max(1, w[j]+rnd.choice([-2,-1,1,2,3]))
                    elif op < .55: w.insert(rnd.randrange(len(w)+1), rnd.choice([1,1,1,2,3,4,5,8,12]))
                    elif op < .65 and len(w) > 2: w.pop(rnd.randrange(len(w)))
                    elif op < .85:
                        h = len(w)//2; w = w[:h]+[w[h]]+w[:h][::-1] if rnd.random() < .5 else w[:h]+w[:h][::-1]
                        j = rnd.randrange(len(w)); e = rnd.choice([-1,1,2]); w[j] = max(1, w[j]+e); w[-1-j] = w[j]
                    else:
                        y = rnd.choice(top)[1]; w = w[:rnd.randrange(1, len(w)+1)]+list(y[rnd.randrange(len(y)):])
                    w = tuple(w)
                    if 0 < len(w) <= 24 and w not in seen and cont(w) <= 400000: cand.add(w)
            seen |= cand; cand = sorted(cand)
            for res in p.imap_unordered(batch, (([*c], 400000) for c in chunks(cand, 25))):
                total += len(res)
                for x in res:
                    if x[0] < F(4, 5): pool[x[1]] = x; allr.append(x)
        print('局部搜索后 总词数', total)
    allr = sorted(set(allr))
    for x in allr[:15]:
        assert vdef(x[1], x[2]) == x[0]
        print('  ', x[0], f'~{float(x[0]):.7f}', 'W=', x[1], 'r=', x[2], 'K=', x[3])
    print('全部 > 2/3:', all(x[0] > F(2, 3) for x in allr), '; m*<4/5 的词数', len(allr))
    low = [x for x in allr if x[3] <= 6000][:120]
    open(os.path.join(HERE, 'audit_T1_lowwords.txt'), 'w').write('\n'.join(' '.join(map(str, x[1])) for x in low)+'\n')
    print('写出低值词', len(low), '个（K<=6000）; 用时 %.0fs' % (time.time()-t0))
