# 用图的双分次 Hilbert 函数证明 BSS 猜想 14(1)

**定理。** 令 $1\le d<n$，以 $\mathbb C$ 为基域。对 BSS 式 (11) 规定的任意参数环单项序，Grassmannian 的 FFLV 子式与图的输入坐标一起构成图闭包双分次坐标环的 Khovanskii 基。下文按 BSS 猜想 14(1) 的显式生成元证明这一结论。所引页码使用 arXiv 预印本页码。[BSS v2，§4，式 (11) 与猜想 14](https://arxiv.org/html/2310.15474v2#S4)

## 1. 同一双分次坐标环

令 $X=(x_{ic})_{1\le i\le d,\ d<c\le n}$。给 $d$ 元列集 $I\subset [n]$ 赋以 BSS 的 PBW 顺序。设 $D_I$ 是矩阵 $[\mathrm{Id}_d\mid X]$ 在此顺序选列的最大子式。置 $R_I=[d]\setminus I=\{i_1<\cdots<i_h\}$，$C_I=I\setminus[d]=\{c_1<\cdots<c_h\}$。单位阵列各在本行、本位，PBW 顺序把 $c_a$ 放在位置 $i_a$，所以 $D_I=\det X_{R_I,C_I}$；空子式取 1。采用升序列集的 Plücker 坐标会使某些 $D_I$ 乘以 $-1$，这是可逆的对角坐标变换。

在 $\mathbb C[t,s,X]$ 内考虑代数

$$A=\mathbb C\big[tD_I\ (|I|=d),\ s,\ sx_{ic}\ (i\in[d],\ c>d)\big].$$

以 $t,s$ 的次数分别记 $m,M$。固定 $(m,M)$ 后，每个元素都有共同因子 $t^ms^M$。坐标代入 $p_I\mapsto tD_I$，$q_0\mapsto s$，$q_{ic}\mapsto sx_{ic}$ 的核正是图理想。事实上，对每个双齐次多项式，代入所得的系数多项式在全部 $X$ 上为零当且仅当原式在开图 $([1:X],[D_I(X)]_I)$ 上为零，取闭包给出同一消失理想。两个独立的标度 $t,s$ 保留两个射影因子的全部双次。

Feigin Definition 3.1 和其后对 $H_{m,M}$ 的定义使用这两个射影因子，$m$ 是 Plücker 坐标的次数，$M$ 是输入空间坐标的次数。Construction 3.3 写出 $a\in\operatorname{Hom}(\mathbb C^d,\mathbb C^{n-d})$ 的开图：输入为 $[v+a]$，输出为 $[(\ell_1+a\ell_1)\wedge\cdots\wedge(\ell_d+a\ell_d)]$。取 $a_{c,i}=x_{ic}$，这就是上一段的参数化。于是 $A_{m,M}$ 是 Feigin 对应嵌入的坐标环分量 $H_{m,M}$。论证直接使用此商环的维数，也包括 $m=0$ 或 $M=0$。[Feigin v1，第 11–12 页](https://arxiv.org/pdf/2403.10074v1#page=11)

## 2. 两个基本次数的显式首项

令 $P=\{(i,j):1\le i\le d,\ d\le j\le n-1\}$，取逐坐标乘积序。Feigin 的矩阵单位是 $f_{ij}=E_{j+1,i}$。为了计算对角单项式在矩形中的组合形状，另用一个指数坐标置换

$$\rho(i,c)=(i,n+d-c).$$

它把 BSS 中的列 $d+1,\ldots,n$ 反向标为 $n-1,\ldots,d$。第一节识别图所用的自然矩阵坐标是 $E_{c,i}$；本节的 $\rho$ 仅重新标记指数，因而无须假设 Feigin 的表示基向量与按 BSS 项序选取的首项逐一相等。[Feigin v1，第 6 页，Remark 2.2、2.3 与 Example 2.4](https://arxiv.org/pdf/2403.10074v1#page=6)

BSS 式 (11) 规定 $\operatorname{LM}(D_I)=\prod_{a=1}^h x_{i_a c_a}$。在 $P$ 中，$i_a$ 严格递增而 $n+d-c_a$ 严格递减，故其支持集是反链。反过来，任一反链按第一坐标排序，第二坐标必严格递减，逆用 $\rho$ 得到严格递增的 $c_a$，从而唯一恢复列集 $I=([d]\setminus\{i_a\}_a)\cup\{c_a\}_a$。空反链对应 $I=[d]$。因此在指数置换后，次数 $(1,0)$ 的生成元首项正好给出所有反链指示向量，次数 $(0,1)$ 的生成元正好给出 $0$ 和所有单位向量。

对 $m,M\ge0$ 定义 Feigin 的有限集合

$$S(m,M)=\left\{u\in\mathbb Z_{\ge0}^{P}:\ \sum_{p\in U}u_p\le m\operatorname{width}(U)+M\ \text{对每个 }U\subseteq P\right\}.$$

按 Feigin 式 (1.1)、Examples 1.1–1.2，上述两组指数集正好是 $S(1,0)$ 与 $S(0,1)$。Theorem 1.3 给出整数点集的 Minkowski 等式

$$mS(1,0)+MS(0,1)=S(m,M),$$

左侧表示重复的集合加法，零次和为 $\{0\}$。令 $B$ 是这些显式生成元的首项所生成的单项式代数。删去共同因子 $t^ms^M$ 再施以上述坐标置换，$B_{m,M}$ 的所有不同单项式与 $S(m,M)$ 构成双射。因此 $\dim B_{m,M}=|S(m,M)|$。[Feigin v1，第 3–4 页，式 (1.1)、Examples 1.1–1.2、Theorem 1.3](https://arxiv.org/pdf/2403.10074v1#page=3)

## 3. 每个双度耗尽所有可能首项

Feigin Theorem 2.19 以 $S(m,M)$ 为 $L_{m,M}$ 的基的指标集。Corollary 3.18 对同一嵌入给出 $H_{m,M}\simeq L_{m,M}^*$。结合第一节得到

$$\dim A_{m,M}=|S(m,M)|=\dim B_{m,M}.$$

这里仅使用表示论基的基数。选取 $S(m,M)$ 的表示论过滤与 BSS 单项序可以分别运行。[Feigin v1，第 11 页，Theorem 2.19](https://arxiv.org/pdf/2403.10074v1#page=11) · [第 16 页，Corollary 3.18](https://arxiv.org/pdf/2403.10074v1#page=16)

为每个 $u\in S(m,M)$ 任取一个上节提供的反链与单点分解，以相应图生成元的乘积为 $F_u\in A_{m,M}$。单项序的乘法性给出

$$\operatorname{LM}(F_u)=t^ms^M X^{\rho^{-1}u}.$$

这些首项两两不同，故 $F_u$ 线性无关。由维数等式，它们构成 $A_{m,M}$ 的基。任何非零线性组合的首项，都是系数非零的基向量首项中最大的一个，因为其余基向量的全部项严格更小。因此每个 $A_{m,M}$ 的所有首项恰是 $B_{m,M}$ 的单项式。

双次数不同的分量所含单项式有不同的 $t,s$ 指数。因此对任意 $0\ne f\in A$，$\operatorname{LM}(f)$ 等于某一非零双齐次分量的首项。合并全部双度即得

$$\operatorname{in}(A)=B=\mathbb C[\operatorname{LM}(tD_I),s,sx_{ic}].$$

这正是给定 FFLV 生成元向图提升为 Khovanskii 基的断言。证明适用于每个满足式 (11) 的参数环项序。BSS 的基域为 $\mathbb C$。这些行列式及首项均在 $\mathbb Q$ 上有定义，在任意固定双度，整数系数的参数化矩阵从 $\mathbb Q$ 扩张到 $\mathbb C$ 保持秩，故同样的证明也给出 $\mathbb Q$ 上的等式。∎

## 4. 图理想的显式权初始理想

在参数上取 $w(x_{ic})=ic$、$w(s)=w(t)=0$，以最大权为初始。对每个非空子式，严格递增的 $i_a,c_a$ 与重排不等式保证其对角项是唯一最大权项。具体地，纠正一个交换逆序对会将权提高 $(i_b-i_a)(c_{\pi(a)}-c_{\pi(b)})>0$。这个权只用于实现参数环的式 (11)。在表示环 $R=\mathbb C[p_I,q_0,q_{ic}]$ 中取诱导权

$$\omega(p_I)=\sum_{a=1}^h i_ac_a,\qquad \omega(q_0)=0,\qquad \omega(q_{ic})=ic.$$

令 $I_G$ 为第一节参数化核，$I_T$ 为将各子式替换为其对角首项后的单项式参数化核。对 $f\in I_G$，代入变量后，取最高可能的参数权那一层得到 $\operatorname{in}_{\omega}(f)(\operatorname{LM}(tD_I),s,sx_{ic})=0$。故 $\operatorname{in}_{\omega}(I_G)\subseteq I_T$。图理想双齐次，在每个有限维双度分量取权初始子空间保持维数（以权分层消元）。而 $R/I_T\simeq B$ 与 $R/I_G\simeq A$ 已在每个双度有相同维数，故

$$\operatorname{in}_{\omega}(I_G)=I_T.$$

该等式还给出对任意单项序 $\prec$ 的复合项序结论 $\operatorname{in}_{(\omega,\prec)}I_G=\operatorname{in}_{\prec} I_T$：标准的权细化定理在 $\omega$ 同权时用 $\prec$ 判定。BSS 猜想 14(2) 要求在表示环所选的逆字典序下判定两理想各自的极小首项是否无平方，涉及该指定项序本身的组合信息。

## 证明与形式化边界

此处是援引文献定理的书面证明。外部输入是 Feigin 的整数点 Minkowski 定理、表示单项式基定理及双次数坐标环识别。Lean 另从实际子式验证了各双度内的维数比较，并验证了对角支撑与矩形反链的双射及两个生成次数的指数和。对一般 $(d,n)$ 的表述引用上述外部定理，未核定发表优先权。[Lean 双度比较](lean/BSSChart.lean) · [Lean 反链识别](lean/BSSAntichain.lean)
