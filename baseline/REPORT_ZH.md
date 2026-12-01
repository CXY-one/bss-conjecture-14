# 赛道 C 的原文核对与首项计算

## 猜想版本与检索范围

Borovik、Sturmfels 与 Sverrisdóttir 的预印本 v2 在第 11–12 页、例 13 之后写出了猜想 14 的三款。第 1 款是指定 FFLV Khovanskii 基从 Grassmannian 提升至图，第 2 款是图理想与对应 toric 理想在指定项序下各有平方自由首项，第 3 款是 CFFLV 归一化体积等于 CC degree。平方自由指最小首项单项式的每个变量指数至多一。例 13 使用 PBW 偏序的一个线性扩张读 chart 变量，并在这些变量上使用分次反字典序。Remark 15 列出完整计算验证的 $(3,6),(3,7),(3,8),(3,9),(4,8)$。$(3,10),(4,9)$ 仅算 toric 次数。作者代码网页小节称 “Verifications of Theorem 14”，判定数学陈述时采用论文中 14 的原文。[预印本 v2](https://arxiv.org/pdf/2310.15474v2) · [期刊 DOI](https://doi.org/10.1016/j.jsc.2024.102396) · [作者附件](https://mathrepo.mis.mpg.de/CCdegreeGrassmannian/)

Feigin 的定理 0.3、0.4、推论 3.18、3.19 及和 Samotij 合作的附录给出了按双次数 $(m,M)$ 分量的单项式基、格点 Minkowski 分解与平坦 toric 退化。特别地 $X(1,0)$ 是链多胞体，$X(0,1)$ 是单纯形，混合格点计数给出图的双分次 Hilbert 函数。将固定总次数 $m+M$ 的分量相加可得到 Cayley 多胞体的 Ehrhart 计数。指定 chart 项序下的平方自由性还需要分析初始理想。预印本结尾明确提出与 BSS 描述相比较的问题。[Feigin 原文](https://arxiv.org/pdf/2403.10074v1)

截至 2026-11-30，按这两篇工作的 Semantic Scholar 引用列表作前向核对。Feigin 后续工作把 toric 退化扩展至 PBW 退化旗，2026 年 4 月论文证明图闭包作为 blow-up 的结构，Feigin–Makhlin 2026 年 10 月的定理 B、C、D 给出表示的单项式基、到 GT 子多胞体的分片线性双射及图的高截断模型。Betti–Borovik 的 SagbiHomotopy 文中表 3 报告若干 $(d,n)$ 的 CC 求解时间。Borovik–Briand 2026 年论文例 6.3 在讨论一般 $k$ 时仍使用 “Assuming [BSS25, Conjecture 14]”。这些证据直接追踪了原命题及其后续应用，文献检索本身无法排除未索引稿件。[2024 年旗扩展](https://arxiv.org/abs/2407.07568) · [2025 年计算](https://arxiv.org/abs/2506.06264) · [2026 年 4 月工作](https://arxiv.org/abs/2604.00751) · [2026 年 7 月例 6.3](https://arxiv.org/abs/2607.17966) · [2026 年 10 月工作](https://arxiv.org/abs/2610.40891)

## 实际计算

`probe_example13.jl` 按例 13 **原样使用 30 个 chart 变量的排列**，求两个参数理想的完整消元。用 Nemo 构造精确系数和多项式，在 Groebner.jl 中采用「参数块优先，chart 块 degrevlex」，剔除含参数的多项式。$\mathbb Q$ 及 $\mathbb F_{32003}$ 的结果相同。两理想的首项集相等，最小生成元有 106 个二次、21 个三次、5 个四次，全部平方自由。

`graded_probe.py` 将 PBW 元组对应到 $3\times(n-3)$ 有向网格中的反链。读变量时按所生成下理想的大小逆序，再按元组字典逆序，同一元组 $p$ 在 $q$ 前。此规则给出一个完全可复现的线性扩张。分别以实际小行列式及其对角单项式作参数映射。同次数的候选单项式按 **从小到大** 的 degrevlex 顺序送入映射。若新列线性依赖于先前列，则相应单项式是核理想的首项。逐一检查直接因子区分最小生成元。参数环具有由各行、各列以及 $p/q$ 次数给出的多分次，故列消元可按小块独立进行。对 toric 参数映射，列独立性等价于先前是否已有同一参数单项式。

|参数和系数域|最高检验次数|G 二次/三次/四次最小首项数|T 二次/三次/四次最小首项数|含平方的最小首项|
|---|---:|---|---|---:|
|$(3,6)$，$\mathbb F_{32003}$，逐次扫描|4|106 / 21 / 5|106 / 21 / 5|0|
|$(3,10)$，$\mathbb F_{32003}$，逐次扫描|3|3136 / 1028 / 未扫描|3136 / 1022 / 未扫描|0|
|$(3,10)$，$\mathbb Q$，逐次扫描|3|3136 / 1028 / 未扫描|3136 / 1022 / 未扫描|0|

$(3,10)$ 的有理数域计算覆盖 142 个 chart 变量在次数不超过 3 的所有单项式。二次与三次的两边首项集对称差分别有 102、5474 个元素。猜想第 2 款分述两个理想的平方自由性，故这种差异与截至三次平方自由的结果相容。全次数及无限族仍需证明。本次探测没有得到该款的反例或无限族证明。

## 复现

从本目录执行下列命令。使用用户指定的 Julia 1.11.9；本机 Python 3.10，`graded_probe.py` 仅额外使用 SymPy 的素性检验。两个 Julia 日志均通过基首项数与次数分布断言。`sources.json` 列出了所核对原文与作者代码的公开下载地址及 SHA-256。

```powershell
julia --project=../julia probe_example13.jl 0
julia --project=../julia probe_example13.jl 32003
python graded_probe.py --n 6 --degree 4 --p 32003
python graded_probe.py --n 10 --degree 3 --p 32003
python graded_probe.py --n 10 --degree 3 --p 0
```
