# Grassmannian 耦合簇次数：BSS 猜想 14 的一般证明、精确计算与障碍分析

> **围绕 Borovik–Sturmfels–Sverrisdóttir（[arXiv:2310.15474v2](https://arxiv.org/abs/2310.15474v2) / *J. Symb. Comput.* 2025）猜想 14 的系统研究，包含一般 $(d,n)$ 书面证明、精确整数/有理数计算与 33 项零 `sorry` 的 Lean 4.19.0 机器核验。**
>
> * **第 (1) 款（全部 $1 \le d < n$ 已证）**：给出 FFLV Khovanskii 基向图 $\mathcal{G}(d,n)$ 提升的一般书面证明，并构造显式权向量 $\omega$ 证明 $\operatorname{in}_\omega(I_G) = I_T$。
> * **第 (2) 款存在性版本（全部 $(d,n)$ 已证）**：证明“先拉全部 $q$ 顶点、再拉全部 $p$ 顶点”给出 $\mathrm{CFFLV}(d,n)$ 的正则单模三角剖分，从而对任意 $(d,n)$ 显式给出 $I_T$ 与 $I_G$（在复合序 $(\omega,\prec)$ 下）的无平方 Gröbner 基。
> * **第 (2) 款 BSS 原指定交错逆字典序（一般情形仍开放）**：对新规模 **$(3,10)$** 与 **$(4,9)$**，在**全部合法 PBW 线性扩张与全次数**上严格验证了 $I_T$ 平方自由，在 $\mathbb{Q}$ 上验证了 $I_G$ 截至四次无含平方极小首项；同时用一条 Lean 4 认证的四列行列式恒等式证明，早在作者自己公布的 $(3,7),(3,8),(3,9)$ 项序下 $\operatorname{in}_\prec(I_G)$ 与 $\operatorname{in}_\prec(I_T)$ 就已在二次分家。

[English Overview (`README.md`)](README.md) · [第 1 款一般证明 (`PROOF_PART1_ZH.md`)](PROOF_PART1_ZH.md) · [第 2 款三角剖分与混合面分析 (`PART2_STRUCTURE_ZH.md`)](PART2_STRUCTURE_ZH.md) · [Lean 4 构建与公理日志 (`lean/build.log`)](lean/build.log) · [十份完整基核验 (`results/basis_verification.json`)](results/basis_verification.json) · [第三方源文件说明 (`sources/README.md`)](sources/README.md)

---

## 一、这个问题在研究什么？（通俗导读）

在代数几何量子化学中，单激发耦合簇理论（CCS）把电子薛定谔方程变成 Grassmannian $\mathrm{Gr}(d,n)$ 上的非线性多项式特征值方程。为了计算一般哈密顿量下的复解总数（**CC degree**）并保证 Gröbner 退化不出现重根退化，Borovik、Sturmfels 与 Sverrisdóttir（简称 BSS，[arXiv:2310.15474v2](https://arxiv.org/html/2310.15474v2#Thmtheorem13) §4）对图闭包理想 $I_G$（$\mathcal{G}(d,n)$）及其对角单项式 toric 理想 $I_T$（$\mathcal{T}(d,n)$）提出了著名的 **猜想 14（Conjecture 14）**：

1. **第 (1) 款（Khovanskii 基提升）**：Grassmannian $\mathrm{Gr}(d,n)$ 的 FFLV Khovanskii 基可以提升到图 $\mathcal{G}(d,n)$；
2. **第 (2) 款（无平方 Gröbner 基）**：在 BSS §4 指定的单项序下，$\mathcal{G}(d,n)$ 与 $\mathcal{T}(d,n)$ 的理想各自拥有无平方（squarefree，最小首项每个变量指数至多为 1）Gröbner 基；
3. **第 (3) 款（多胞体体积公式）**：Cayley 多胞体 $\mathrm{CFFLV}(d,n)$ 的归一化体积等于 $\mathrm{Gr}(d,n)$ 的 CC degree。

### 本仓库的推进与现状总表

| 命题分支 | 覆盖范围 | 当前状态 | 核心文件 |
| :--- | :--- | :--- | :--- |
| **第 (1) 款：FFLV Khovanskii 基提升** | **全部 $1 \le d < n$** | **已证**（基于 Feigin Thm 1.3 / 2.19 / Cor 3.18 的书面证明 + Lean 4 核验核心步骤） | [PROOF_PART1_ZH.md](PROOF_PART1_ZH.md)、[lean/BSSChart.lean](lean/BSSChart.lean)、[lean/BSSAntichain.lean](lean/BSSAntichain.lean) |
| **第 (2) 款（替代项序）：无平方 Gröbner 基存在性** | **全部 $1 \le d < n$** | **已证**（先拉 $q$ 再拉 $p$ 给 $I_T$ 单模三角剖分；复合序 $(\omega,\prec)$ 给 $I_G$ 同一无平方首项理想） | [PART2_STRUCTURE_ZH.md](PART2_STRUCTURE_ZH.md)（§1） |
| **第 (2) 款（BSS 交错逆字典序）：Toric 理想 $I_T$** | $(3,6)\dots(3,10)$、$(4,8)$、$(4,9)$ | **全部合法 PBW 线性扩张、全次数均验证无平方**（精确整数格高递归，零浮点） | [PART2_STRUCTURE_ZH.md](PART2_STRUCTURE_ZH.md)（§6–§8）、[results/pulling_all_3_10.json](results/pulling_all_3_10.json) |
| **第 (2) 款（BSS 交错逆字典序）：图理想 $I_G$** | $(3,6)\dots(3,9)$、$(4,8)$ 全次数；$(3,10)$、$(4,9)$ 截至四次 | **$\mathbb{Q}$ 上零含平方极小首项**；**一般 $(d,n)$ 仍未解决** | [results/basis_verification.json](results/basis_verification.json)、[results/slices_3_10.json](results/slices_3_10.json) |
| **第 (3) 款：体积 = CC degree** | 全部 $1 \le d < n$ | 文献已解决（Feigin 2024；Feigin–Makhlin 2026） | [arXiv:2403.10074](https://arxiv.org/pdf/2403.10074v1) |

> **文献范围说明**：$d=2$ 任意 $n$ 已由 BSS 第 3 节在 GT/CGT 坐标下证明；对 $d \ge 3$，BSS Remark 15 完整验证了 $(3,6),(3,7),(3,8),(3,9),(4,8)$ 五例，但 $(3,10),(4,9)$ 原文仅计算了 toric 次数。截至 2026 年 7 月，Borovik–Briand（[arXiv:2607.17966](https://arxiv.org/abs/2607.17966) 例 6.3）仍以 *"Assuming [BSS25, Conjecture 14]"* 引用该猜想。

---

## 二、四项核心数学发现

### 1. 第 (1) 款的一般证明与显式权退化 $\operatorname{in}_\omega(I_G) = I_T$
图的双分次坐标代数为 $A = \mathbb{C}[t D_I \ (|I|=d),\ s,\ s x_{ic}]$，其中 $D_I$ 是 $[\mathrm{Id}_d \mid X]$ 按 PBW 列序选取的最大子式，其对角首项由 BSS 式 (11) 指定：

1. **反链双射**：将外部列指数反射 $\rho(i,c) = (i, n+d-c)$ 后，全部 $\operatorname{LM}(D_I)$ 与 $d \times (n-d)$ 矩形偏序 $P$ 的所有反链指示向量一一对应（构成 $S(1,0)$），$\{1, x_{ic}\}$ 对应零向量与单位向量（构成 $S(0,1)$）。
2. **维数锁死**：由 Feigin Theorem 1.3 的格点 Minkowski 等式 $m S(1,0) + M S(0,1) = S(m,M)$，首项生成的单项式代数 $B$ 满足 $\dim B_{m,M} = |S(m,M)|$；而 Feigin Theorem 2.19 与 Corollary 3.18 给出 $\dim A_{m,M} = \dim L_{m,M}^* = |S(m,M)|$。对每个不同首项取一个生成元乘积 $F_u \in A_{m,M}$，它们线性无关且维数打满，从而穷尽该双度全部可能首项，即 $\operatorname{in}(A) = B$（**证毕第 1 款**）。
3. **显式权退化**：在参数环取 $w(x_{ic}) = ic$、$w(s) = w(t) = 0$（由重排不等式唯一选出对角项），在表示环诱导权 $\omega(p_I) = \sum i_a c_a$、$\omega(q_{ic}) = ic$、$\omega(q_0) = 0$，立即给出 **$\operatorname{in}_\omega(I_G) = I_T$**。

### 2. 一般 $(d,n)$ 的替代项序：先拉 $q$ 再拉 $p$ 必得单模三角剖分
Cayley 多胞体 $Q = \mathrm{CFFLV}(d,n)$ 由 $0 \le \tau \le 1$、$x_a \ge 0$ 与 $x(U) \le (1-\tau)w(U) + \tau$ 描述：
* **任意 $q$ 顶点在每一条不等式上的整数松弛只可能为 $0$ 或 $1$**，因此先拉任何 $q$ 顶点距避开它的任意刻面的原始相对格高必为 $1$；
* 拉完所有 $q$ 顶点后，余下的面全部落在链多胞体 $C(P)$ 中，其任意拉点三角剖分均单模。
* 由此对**任意 $(d,n)$** 推出：在“先拉 $q$ 后拉 $p$”的显式逆字典序下，$I_T$ 拥有无平方 Gröbner 基；再以第 1 款的权 $\omega$ 为主权、以此逆字典序破平，**$I_G$ 在复合序 $(\omega,\prec)$ 下也拥有完全相同的无平方初始理想**。

### 3. 四列行列式证书：为什么在作者原序下 $\operatorname{in}_\prec(I_G)$ 与 $\operatorname{in}_\prec(I_T)$ 早已分家？
BSS Example 13 报告 $(3,6)$ 处两个初始理想相等，但我们发现**从 $(3,7)$ 开始，在作者自己发布的变量顺序下两个初始理想就已在二次分家**（对称差依次为 **2、12、36**）。记 $q_j = s x_{1j}$、$p_{ijk} = t\det X_{[3],\{i,j,k\}}$（$a<b<c<e$），重复第一行的行列式展开给出图理想中的精确关系：
$$q_c p_{abe} - q_b p_{ace} + q_a p_{bce} - q_e p_{abc} = 0.$$

| $(d,n)$ | $(a,b,c,e)$ | $q_c p_{abe}$（位置） | $q_b p_{ace}$ | $q_a p_{bce}$ | $q_e p_{abc}$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| $(3,7)$ | $(4,5,6,7)$ | **9, 16**（首项） | 25, 12 | 40, 7 | 2, 23 |
| $(3,8)$ | $(4,6,7,8)$ | **9, 21**（首项） | 26, 16 | 64, 7 | 2, 31 |
| $(3,9)$ | $(6,7,8,9)$ | **9, 16**（首项） | 27, 11 | 52, 7 | 2, 25 |

在 GRevLex 下 $q_c p_{abe}$ 具有严格最小的最大变量下标，因而必为首项；但在对角 toric 模型中其参数单项式**只有一个原像**，故 $q_c p_{abe} \in \operatorname{in}_\prec(I_G) \setminus \operatorname{in}_\prec(I_T)$（已在 [lean/BSSFourColumns.lean](lean/BSSFourColumns.lean) 形式化）。进一步由新增外部列的非负分次限制引理（[lean/BSSRestriction.lean](lean/BSSRestriction.lean)），任何保留作者 $(3,9)$ 相对顺序的 $(3,10)$ 扩张，都至少继承全部 36 个二次差异。

### 4. 精确计算结果与原交错序的剩余两堵墙

#### (a) 作者已公布五例的完整 $\mathbb{Q}$-Gröbner 基复现（10 份基共 14,402 条关系经 FLINT 独立代回验证）

| $(d,n)$ | $I_G$ 极小首项分布（二至最高次） | $I_T$ 极小首项分布（二至最高次） | 极小生成元对称差 | 含平方项 |
| :---: | :--- | :--- | :---: | :---: |
| $(3,6)$ | `106 / 21 / 5` | `106 / 21 / 5` | 0 | **0** |
| $(3,7)$ | `295 / 70 / 42 / 5` | `295 / 71 / 41 / 5` | 10 | **0** |
| $(3,8)$ | `715 / 188 / 196 / 61 / 14` | `715 / 195 / 193 / 61 / 14` | 78 | **0** |
| $(3,9)$ | `1561 / 445 / 681 / 402 / 224 / 42` | `1561 / 469 / 695 / 412 / 224 / 42` | 376 | **0** |
| $(4,8)$ | `1100 / 323 / 463 / 224` | `1100 / 335 / 436 / 223` | 210 | **0** |

#### (b) 两个新规模 $(3,10)$ 与 $(4,9)$ 的全次数 Toric 验证与四次有理数图扫描

| $(d,n)$ | 归一化体积 | $I_T$ 全 PBW 扩张全次数检验 | $I_T$ 基线序全部极小首项（二至八次） | $I_G$ 截至四次精确 $\mathbb{Q}$ 极小首项 | 含平方项 |
| :---: | :---: | :---: | :--- | :--- | :---: |
| **$(3,10)$** | `9,239,646` | **全通过**（45,339 次格高检验） | `3136 / 1022 / 2130 / 2054 / 1916 / 834 / 132`（共 11,224 项，**最高 8 次**） | 基线序：`3136 / 1028 / 2089`<br>延续原序：`3136 / 979 / 2018` | **0** |
| **$(4,9)$** | `10,907,231` | **全通过**（110,626 次格高检验） | `3508 / 1264 / 2773 / 3094 / 834`（共 11,473 项，**最高 6 次**） | 基线序：`3508 / 1191 / 2984`<br>延续原序：`3508 / 1168 / 2936` | **0** |

> 另对 16 组跨秩换位的随机合法 PBW 扩张扫描图理想至四次（[PART2_STRUCTURE_ZH.md](PART2_STRUCTURE_ZH.md) §9），全部零含平方极小首项；而 $(3,10)$ 出现 132 个八次极小首项（如 $q_{1,4,3}q_{1,2,10}p_{1,5,10}p_{4,6,10}p_{5,7,10}p_{6,8,10}p_{7,9,10}p_{8,10,3}$），表明即使固定 $d=3$，覆盖这族基线交错序的统一次数上界也至少为 8。

#### (c) 为什么 BSS 指定的交错逆字典序一般情形仍未完全攻破？
1. **Toric 侧瓶颈（先拉 $p_A$ 的混合面格高）**：交错顺序递归到先拉 $p_A$ 且上下层方向相交（$V_p \cap V_q \ne 0$）的混合面 $F$ 时，宽度刻面松弛为 $\delta_U(A) = w(U) - |A\cap U|$（在 $d=3$ 时可为 2 或 3），尚须一般地证明每个真实相对刻面上 $\delta_U(A)/\gcd\{\ell_U(v) : v \in F\} = 1$。
2. **图理想侧瓶颈（初始理想已分家）**：由于在无权交错逆字典序下 $\operatorname{in}_\prec(I_G) \ne \operatorname{in}_\prec(I_T)$（$(3,10)$ 四次对称差已超过 13 万个单项式），即使完成 toric 侧的单模三角剖分证明，也无法直接搬移到 $I_G$，仍需独立控制图理想的高次非线性直化关系。

---

## 三、诚实核验边界对照表

全部 **6 个 Lean 4 源文件（33 处 `#print axioms` 声明）**均已在 `Lean 4.19.0` + 锁定版本 `mathlib` 下以 `lake --wfail build` 零警告、零 `sorry` 通过，仅依赖标准三公理（`propext`, `Classical.choice`, `Quot.sound`），无 `native_decide` 或自定义公理。完整构建与公理日志见 [lean/build.log](lean/build.log)。

| 结论 / 模块 | 核验方式 | 适用范围与诚实边界 |
| :--- | :--- | :--- |
| **第 1 款一般 Khovanskii 提升及 $\operatorname{in}_\omega(I_G)=I_T$** | 书面证明 | 引用 Feigin（`arXiv:2403.10074`）Thm 1.3、2.19、Cor 3.18 作为外部定理，未在 Lean 重证这三条外部定理 |
| **双次数分量的首指数穷尽（`chart_piece_leads`）** | **Lean 4**（`BSSLeading.lean`, `BSSChart.lean`） | 从通用矩阵真实子式出发，显式假设该项序取对角项与双次维数等式 |
| **子式对角指数 $\leftrightarrow$ 反链双射与集合和** | **Lean 4**（`BSSAntichain.lean`） | 覆盖任意 $d \times (n-d)$ 矩形网格 |
| **Toric 初始理想根性 $\iff$ 纤维最小代表翻倍稳定** | **Lean 4**（`BSSToric.lean`） | 从单项式映射核严格证明（含 BSS 参数配置）；交错原序下一般翻倍稳定性仍开放 |
| **四列恒等式、第一行唯一原像与外部列限制引理** | **Lean 4** + 书面核对 | 代数恒等式、行分配与投影保持旧首项由 Lean 证明（`BSSFourColumns.lean`, `BSSRestriction.lean`）；变量位置按 `sources/chart_orders.json` 核对 |
| **一般 $(d,n)$ 的 $q$ 层先拉单模剖分与复合序无平方基** | 书面证明 | 覆盖全部 $(d,n)$ 与全次数（针对 $q$-first 逆字典序与复合序 $(\omega,\prec)$） |
| **七个有限规模的全 PBW 扩张全次数 toric 检验与 10 份完整基** | 精确整数 / $\mathbb{Q}$ 脚本 | 纯整数位集与 GCD 递归（无浮点凸包）；Julia (`Nemo`/`Groebner.jl`) + FLINT 独立代回校验 |
| **一般 $(d,n)$ 或 $d=3$ 全部 $n$ 在 BSS 交错逆字典序下的平方自由性** | **尚待解决** | 未发现反例；精确瓶颈记录于 [PART2_STRUCTURE_ZH.md](PART2_STRUCTURE_ZH.md) |

---

## 四、目录导航

```text
.
├── README.md / README_ZH.md     # 英文与中文项目总览
├── PROOF_PART1_ZH.md            # Conjecture 14(1) 一般书面证明与显式权 ω
├── PART2_STRUCTURE_ZH.md        # q 先拉单模定理、混合面分析、ZDD 极小非面与剩余瓶颈
├── requirements.txt             # Python 3.10 依赖清单
├── lean/                        # 自包含 Lean 4.19.0 工程（6 个源文件，33 项公理审计）
│   ├── BSSLeading.lean          # 首项线性无关与维数穷尽引理
│   ├── BSSChart.lean            # 实际矩阵子式与双次数分量
│   ├── BSSAntichain.lean        # 对角指数与矩形反链双射
│   ├── BSSToric.lean            # Toric 核根性与翻倍稳定性等价
│   ├── BSSRestriction.lean      # 外部列非负分次与初始理想限制引理
│   ├── BSSFourColumns.lean      # 四列行列式恒等式与第一行唯一分配
│   └── build.log                # `lake --wfail build` 与 33 项公理输出日志
├── probes/                      # Python (SymPy/FLINT) 与 Julia (Nemo/Groebner) 精确脚本
├── results/                     # 10 份完整 Q-Gröbner 基、ZDD 极小非面清单与扫描 JSON
├── baseline/                    # 前期基线探针与原始报告
├── julia/                       # 独立 Julia 1.11.9 Project.toml 与 Manifest.toml
└── sources/                     # BSS v2 HTML 快照、作者 MathRepo 脚本及 SHA-256 哈希
```

---

## 五、一键复现

**运行环境**：Python 3.10（见 `requirements.txt`）、Julia 1.11.9（见 `julia/`）与 Lean 4.19.0（`elan` / `lake`）。在仓库根目录执行：

```powershell
# 1. 安装 Python 与 Julia 依赖
python -m pip install -r requirements.txt
julia --project=julia -e "using Pkg; Pkg.instantiate()"

# 2. 编译 Lean 4 工程并运行 33 项公理审计（零警告、零 sorry）
Push-Location lean
lake --wfail build
Pop-Location

# 3. 复现精确有理数探针与全 PBW 扩张整数单模检验
python probes/graded_probe_exact.py --n 9 --degree 3 --p 0 --order bss-notebook
python probes/slices.py 3 10 --degree 4
python probes/slices.py 4 9 --degree 4 --extend-published
python probes/pulling_fixed.py 4 9 --order all-pbw

# 4. 复现 (3,7) 作者序完整 Q-Gröbner 基并用 FLINT 独立代回验证
python probes/quadrics.py 3 7 published "$env:TEMP/bss14_inputs"
julia --project=julia probes/full_gb.jl "$env:TEMP/bss14_inputs/3_7_published_G.txt" results/3_7_published_G.heads 0
python probes/verify_basis.py results/3_7_published_G.basis
```

> 提示：完整 Gröbner 基（特别是 $(3,9)$ 与 $(4,8)$）耗时较长；所有已生成的完整基与 FLINT 独立代回审计日志均已保存在 `results/` 目录中。

---

## 六、参考文献、AI 辅助声明与许可说明

* **核心参考文献**：
  * V. Borovik, B. Sturmfels, S. Sverrisdóttir, *Coupled Cluster Degree of the Grassmannian*, *J. Symb. Comput.* **126**, 102396 (2025), [arXiv:2310.15474v2](https://arxiv.org/abs/2310.15474v2) · [作者 MathRepo 附件](https://mathrepo.mis.mpg.de/CCdegreeGrassmannian/)。
  * E. Feigin, *Birational maps to Grassmannians, representations and poset polytopes*, [arXiv:2403.10074](https://arxiv.org/abs/2403.10074)。
  * V. Borovik, E. Briand, *Degenerating Discriminants*, [arXiv:2607.17966](https://arxiv.org/abs/2607.17966)（例 6.3）。
  * E. Feigin, I. Makhlin, [arXiv:2610.40891](https://arxiv.org/abs/2610.40891)。
* **AI 辅助研究声明**：联系邮箱：`CAOXIANYUE2020@gmail.com`。本项目是继 [four-electron-ccd-conjectures](https://github.com/CXY-one/four-electron-ccd-conjectures) 之后在代数几何量子化学方向的 AI 辅助定理证明探索。大语言模型参与了证明推导、精确计算脚本编写、Lean 4 形式化与文档整理；本项目尚未经过独立同行评议。
* **许可证说明**：本仓库原创证明、Lean 4 代码及 Python/Julia 脚本采用 [MIT License](LICENSE) 开源；`sources/` 目录中保留的 BSS 原文快照及作者 MathRepo 脚本归属原作者并保留原版权与条款，不在 MIT 授权范围内，详见 [NOTICE.md](NOTICE.md) 与 [sources/README.md](sources/README.md)。
