# R9-V1 盲推(Step 4 审计;写完前未打开 proofs/R9-V1.md)

写作前读过:.claude/agents/skeptic.md、AGENTS.md、proofs/R9-V1-statement.md。
写作前被动看到(未作依据):自动带入的 CLAUDE.md、两行记忆索引、git 状态(未跟踪文件
experiments/R9-V1/f2_raw_full.json)、5 条提交标题(其中说 R9-V1 Step 2 为 L1_TESTED、未找到反例)。
派发提示中的检查清单还预先透露了部分路线:相邻奇数下标估计、theta*Lambda=Lambda、2*beta_0 不在 Lambda。
所以这不是完全不知路线的盲推。下面每一步都由我自己推出,没有引用这些材料。
只用到陈述中的定义。"delta_n 就是 S.1 的 theta_n" 没有用到。

## 0. 初等引理(x -> ||x||)
(N1) 0<=||x||<=1/2;||x+m||=||x||(m 整数);||-x||=||x||;||x+y||<=||x||+||y||。
     取最近整数 m,m' 使 |x-m|=||x||,|y-m'|=||y||,则 ||x+y||<=|x+y-m-m'|<=||x||+||y||。
(N2) | ||x||-||y|| | <= |x-y|:||x|| <= ||y||+||x-y|| <= ||y||+|x-y|,再交换 x,y。
(L1) 若 x_k-y_k->0,则 | ||x_k||-||y_k|| | -> 0。有界实数列 A_k,B_k 满足 A_k-B_k->0 时,
     limsup A_k = limsup(B_k+(A_k-B_k)) = limsup B_k。所以 limsup||x_k||=limsup||y_k||。
(L2) 设 0<=A_k<=M,w_k->w(w 有限)。则 |w_kA_k-wA_k|<=M|w_k-w|->0,所以 limsup w_kA_k = limsup wA_k,
     当 w>=0 时等于 w limsup A_k。limsup A_k=0 时同样成立,不需要除以它。
(L3) limsup 不受有限项改动影响。把 (A_k)_{k>=0} 改成 (A_{k-1})_{k>=1},limsup 不变。
(L4) 有界列:limsup(A_k+B_k)<=limsup A_k+limsup B_k。
(L5) 有界列 (c_n)_{n>=0} 的 limsup 等于 limsup_k c_{2k} 与 limsup_k c_{2k+1} 中的较大者:
     每个子列极限都有一个全在某一奇偶类中的子列达到;反向显然。

## 1. 连分数与闭式
1<sqrt3<2,所以 a_0=1。令 t=sqrt3-1,则 0<t<1。1/t=(sqrt3+1)/2=1+t/2,且 0<t/2<1。
2/t=sqrt3+1=2+t。于是部分商依次为 1,1,2,1,2,...:a_0=1;k>=0 时 a_{2k+1}=1;k>=1 时 a_{2k}=2。
theta=2+sqrt3,theta^{-1}=2-sqrt3(乘积 4-3=1),theta>1。
令 A_k=p_{2k}+q_{2k}sqrt3(k>=0),B_k=p_{2k+1}+q_{2k+1}sqrt3(k>=-1)。
B_{-1}=1=theta^0,A_0=1+sqrt3。递推:B_k=A_k+B_{k-1}(k>=0),A_{k+1}=2B_k+A_k(k>=0)。
断言:对 k>=0,A_k=(1+sqrt3)theta^k,B_{k-1}=theta^k。
k=0 时成立。归纳步:B_k=((1+sqrt3)+1)theta^k=theta^{k+1};
A_{k+1}=(2theta+1+sqrt3)theta^k=(5+3sqrt3)theta^k,而 (1+sqrt3)theta=2+sqrt3+2sqrt3+3=5+3sqrt3。证毕。
共轭(p,q 是整数;共轭是环自同构,把 theta 变成 theta^{-1}):
 p_{2k+1}-q_{2k+1}sqrt3=theta^{-(k+1)}(k>=-1);p_{2k}-q_{2k}sqrt3=(1-sqrt3)theta^{-k}(k>=0)。
所以
 q_{2k+1}=(theta^{k+1}-theta^{-(k+1)})/(2sqrt3),p_{2k+1}=(theta^{k+1}+theta^{-(k+1)})/2;
 q_{2k}=((1+sqrt3)theta^k+(sqrt3-1)theta^{-k})/(2sqrt3),
 p_{2k}=((1+sqrt3)theta^k-(sqrt3-1)theta^{-k})/2。

## 2. delta
 |q_{2k+1}sqrt3-p_{2k+1}|=theta^{-(k+1)};|q_{2k}sqrt3-p_{2k}|=(sqrt3-1)theta^{-k}。
 delta_{2k+1}=(1-theta^{-2(k+1)})/(2sqrt3) -> 1/(2sqrt3)。
 delta_{2k}=((sqrt3+1)(sqrt3-1)+(sqrt3-1)^2 theta^{-2k})/(2sqrt3)
           =(2+2(2-sqrt3)theta^{-2k})/(2sqrt3)=(1+theta^{-(2k+1)})/sqrt3 -> 1/sqrt3。
 对 k>=0 都严格为正(theta>1)。所以 1/delta_{2k+1}->2sqrt3,1/delta_{2k}->sqrt3,两者都有限且非零。

## 3. phi 是双射
theta/(2sqrt3) 非零,phi 是乘以非零常数的映射,逆映射为 xi -> 2sqrt3*xi/theta。phi 还是 Q(和 R)上线性的。

## 4. (a)
固定任意 beta。xi*theta^k=beta*theta^{k+1}/(2sqrt3),所以
 q_{2k+1}beta-xi*theta^k = -beta*theta^{-(k+1)}/(2sqrt3) -> 0(固定 beta;不需要对 beta 一致)。
由 L1,limsup_k||q_{2k+1}beta||=L(xi)。由 L2(M=1/2,w_k=1/delta_{2k+1}->2sqrt3),得 2sqrt3*L(xi)。

## 5. (b)
对 k>=0,q_{2k}=q_{2k+1}-q_{2k-1}(即 B_k=A_k+B_{k-1} 的 sqrt3 系数;k=0 时为 1=1-0)。
||q_{2k}beta||<=||q_{2k+1}beta||+||q_{2k-1}beta||。k=0 时 q_{-1}=0;取 limsup 时也可以直接去掉这一项。
由 L3、L4 和第 4 节,limsup_k||q_{2k}beta||<=2L(xi)。由 L2 乘以 1/delta_{2k}->sqrt3>0,得上界 2sqrt3*L(xi)。

## 6. (c)
商列有界(分子<=1/2,1/delta 的两支都收敛)。由 L5,K=max(odd,even)。odd=2sqrt3*L,even<=2sqrt3*L,
所以 K=2sqrt3*L。又 0<=L<=1/2,所以两边都是有限非负数,不超过 sqrt3。因为 2sqrt3>0,K=0 当且仅当 L=0。
若 beta=u sqrt3+v,则 q_n beta=u(q_n sqrt3-p_n)+(u p_n+v q_n),所以
||q_n beta||<=|u||q_n sqrt3-p_n|->0。1/delta_n 有界,所以 K=0,再由等式得 L=0。
只证了这个方向;没有使用或断言逆命题。

## 7. (d)
Xi_0=Lambda/(2sqrt3)。theta(u sqrt3+v)=(2u+v)sqrt3+(3u+2v),属于 Lambda。
theta^{-1}(u sqrt3+v)=(2u-v)sqrt3+(2v-3u),属于 Lambda。所以 theta*Lambda=Lambda,
phi(Lambda)=theta*Lambda/(2sqrt3)=Xi_0。phi 是单射,所以 phi(beta) 属于 Xi_0 当且仅当 beta 属于 Lambda。

## 8. (e)
phi(beta_0)=(2+sqrt3)(3-sqrt3)/(12sqrt3)=(6-2sqrt3+3sqrt3-3)/(12sqrt3)=(3+sqrt3)/(12sqrt3)=(1+sqrt3)/12。
符号为正。对固定的 sigma,由线性得 phi(sigma*beta_0+Lambda)=sigma(1+sqrt3)/12+Xi_0=Xi_1^sigma。
由单射性得到对每个 sigma 的双向结论。对两个 sigma 取并,就得到关于 Xi_1 的结论。

## 9. (f)
sqrt3 无理,所以 a+b sqrt3(a,b 有理)的表示唯一;它属于 Lambda 当且仅当 a,b 都是整数。
beta_0=1/2-(1/6)sqrt3 不在 Lambda,-beta_0 也不在。2beta_0=1-(1/3)sqrt3 不在 Lambda。
两个陪集 x+Lambda、y+Lambda 相交当且仅当 x-y 属于 Lambda。三对的差分别是 -beta_0、beta_0、2beta_0,都不在 Lambda。
Xi 侧:单射 phi 把这三个集合分别映成 Xi_0、Xi_1^1、Xi_1^{-1},所以另外三对也不相交。

## 盲推状态
(a)-(f) 和双射性都推到了结论。sqrt3 的无理性和连分数展开的唯一性作为标准事实使用,没有另外证明。
