# Coupled Cluster Degree of the Grassmannian: Progress on BSS Conjecture 14

> **Analysis, general proofs, exact computations, and Lean 4.19.0 certificates for Conjecture 14 of Borovik–Sturmfels–Sverrisdóttir ([arXiv:2310.15474v2](https://arxiv.org/abs/2310.15474v2) / *J. Symb. Comput.* 2025).**
>
> * **Part (1) — Proved for all $1 \le d < n$:** Written proof that the FFLV Khovanskii basis lifts to the graph $\mathcal{G}(d,n)$, together with an explicit weight vector $\omega$ giving $\operatorname{in}_\omega(I_G) = I_T$.
> * **Part (2) — Existence version proved for all $(d,n)$:** Pulling all $q$-vertices before all $p$-vertices yields a regular unimodular triangulation of $\mathrm{CFFLV}(d,n)$, giving explicit squarefree Gröbner bases for both $I_T$ and $I_G$ (under the composite order $(\omega,\prec)$).
> * **Part (2) — Exact BSS interleaved grevlex order (still open in general):** Verified squarefree to **all degrees across all valid PBW linear extensions** for $I_T$ at $(3,10)$ and $(4,9)$ (and through degree 4 over $\mathbb{Q}$ for $I_G$, zero counterexamples), while proving with a Lean-certified four-column determinant identity that $\operatorname{in}_\prec(I_G) \ne \operatorname{in}_\prec(I_T)$ already in the authors' published orders starting at $(3,7)$.

[中文完整指南 (`README_ZH.md`)](README_ZH.md) · [General Proof of Part 1 (`PROOF_PART1_ZH.md`)](PROOF_PART1_ZH.md) · [Pulling Triangulations & Obstructions (`PART2_STRUCTURE_ZH.md`)](PART2_STRUCTURE_ZH.md) · [Lean 4 Build & Axiom Log (`lean/build.log`)](lean/build.log) · [10-Basis Verification Log (`results/basis_verification.json`)](results/basis_verification.json) · [Third-Party Sources (`sources/README.md`)](sources/README.md)

---

## 1. Background & Status Overview

In algebraic quantum chemistry, single-excitation Coupled Cluster theory (CCS) leads to a nonlinear eigenvalue problem on the Grassmannian $\mathrm{Gr}(d,n)$. To count its generic complex solutions (the **CC degree**) and guarantee non-degenerate Gröbner degenerations, Borovik, Sturmfels, and Sverrisdóttir (BSS, [arXiv:2310.15474v2](https://arxiv.org/html/2310.15474v2#Thmtheorem13), §4) formulated **Conjecture 14** for the graph ideal $I_G$ of $\mathcal{G}(d,n)$ and its diagonal toric ideal $I_T$ of $\mathcal{T}(d,n)$:

1. **Part (1) — Khovanskii Lift:** The FFLV Khovanskii basis of $\mathrm{Gr}(d,n)$ lifts to the graph $\mathcal{G}(d,n)$.
2. **Part (2) — Squarefree Gröbner Bases:** Under the fixed monomial orders in BSS §4, the ideals of $\mathcal{G}(d,n)$ and $\mathcal{T}(d,n)$ each have squarefree Gröbner bases.
3. **Part (3) — Volume Formula:** The normalized volume of the Cayley polytope $\mathrm{CFFLV}(d,n)$ equals $\operatorname{CCdeg}(\mathrm{Gr}(d,n))$.

### Current Resolution Map

| Component | Scope | Status in This Repository | Primary Evidence |
| :--- | :--- | :--- | :--- |
| **Part (1): FFLV Khovanskii lift** | All $1 \le d < n$ | **Proved** (written proof via Feigin's Thm 1.3, Thm 2.19, Cor 3.18; Lean-checked chart/antichain steps) | [PROOF_PART1_ZH.md](PROOF_PART1_ZH.md), [lean/BSSChart.lean](lean/BSSChart.lean), [lean/BSSAntichain.lean](lean/BSSAntichain.lean) |
| **Part (2) (alternative order): Squarefree GB existence** | All $1 \le d < n$ | **Proved** ($q$-first grevlex gives unimodular triangulation for $I_T$; composite order $(\omega,\prec)$ gives the same squarefree initial ideal for $I_G$) | [PART2_STRUCTURE_ZH.md](PART2_STRUCTURE_ZH.md) (§1) |
| **Part (2) (BSS interleaved grevlex): Toric $I_T$** | $(3,6)\dots(3,10)$, $(4,8)$, $(4,9)$ | **Verified to all degrees & all valid PBW orders** (exact integer lattice-height recursion; zero non-unit heights) | [PART2_STRUCTURE_ZH.md](PART2_STRUCTURE_ZH.md) (§6–§8), [results/pulling_all_3_10.json](results/pulling_all_3_10.json) |
| **Part (2) (BSS interleaved grevlex): Graph $I_G$** | $(3,6)\dots(3,9)$, $(4,8)$ full; $(3,10)$, $(4,9)$ deg $\le 4$ | **Verified over $\mathbb{Q}$** (zero squared minimal generators; **general $(d,n)$ remains open**) | [results/basis_verification.json](results/basis_verification.json), [results/slices_3_10.json](results/slices_3_10.json) |
| **Part (3): Volume = CC degree** | All $1 \le d < n$ | Settled earlier in the literature (Feigin 2024; Feigin–Makhlin 2026) | [arXiv:2403.10074](https://arxiv.org/pdf/2403.10074v1) |

> **Scope note:** For $d=2$ and arbitrary $n$, BSS §3 already proved the analogous results in GT/CGT coordinates. For $d \ge 3$, Remark 15 of BSS verified $(3,6)$, $(3,7)$, $(3,8)$, $(3,9)$, and $(4,8)$, leaving $(3,10)$, $(4,9)$, and general $(d,n)$ open.

---

## 2. Key Mathematical Findings

### 2.1 General Proof of Conjecture 14(1) & Explicit Weight Degeneration
Consider the bigraded coordinate algebra of the graph closure
$$A = \mathbb{C}\bigl[t D_I \ (|I|=d),\ s,\ s x_{ic}\bigr],$$
where $D_I$ are the PBW-ordered maximal minors of $[\mathrm{Id}_d \mid X]$ with diagonal leading monomials $\operatorname{LM}(D_I)$ as in BSS Eq. (11).

1. Reflecting the external column indices via $\rho(i,c) = (i, n+d-c)$ bijects all $\operatorname{LM}(D_I)$ onto indicator vectors of antichains in the $d \times (n-d)$ rectangle poset $P$ ($S(1,0)$), and $\{1, x_{ic}\}$ onto $\{0\}$ and standard basis vectors ($S(0,1)$).
2. By Feigin's integer Minkowski sum theorem (`arXiv:2403.10074`, Thm 1.3), the monomial algebra $B = \mathbb{C}[\operatorname{LM}(tD_I), s, sx_{ic}]$ satisfies $\dim B_{m,M} = |S(m,M)|$.
3. Identifying $A_{m,M}$ with Feigin's coordinate ring $H_{m,M} \simeq L_{m,M}^*$ (Thm 2.19, Cor 3.18) yields $\dim A_{m,M} = |S(m,M)| = \dim B_{m,M}$. Picking one generator product $F_u \in A_{m,M}$ per distinct leading exponent $u \in S(m,M)$ forms a basis of $A_{m,M}$, exhausting all possible leading monomials. Hence $\operatorname{in}(A) = B$, proving **Conjecture 14(1)** for all $1 \le d < n$.
4. Setting $w(x_{ic}) = ic$, $w(s)=w(t)=0$ selects the diagonal term uniquely by the rearrangement inequality, inducing the ambient weight $\omega(p_I)=\sum i_a c_a$, $\omega(q_{ic})=ic$, $\omega(q_0)=0$ with **$\operatorname{in}_\omega(I_G) = I_T$**.

### 2.2 All-$(d,n)$ Squarefree Gröbner Bases Under the $q$-First Order
In the Cayley polytope $Q = \mathrm{CFFLV}(d,n)$ described by $0 \le \tau \le 1$, $x_a \ge 0$, and $x(U) \le (1-\tau)w(U) + \tau$:
* Every $q$-vertex has slack $0$ or $1$ on **every** defining inequality, so pulling any $q$-vertex in any face $F$ gives relative primitive lattice height $1$.
* Once all $q$-vertices are pulled, every remaining face lies in the chain polytope $C(P)$, whose pulling triangulations are all unimodular.
* Consequently, **for every $(d,n)$**, pulling all $q$-vertices before all $p$-vertices produces a regular unimodular triangulation: $I_T$ has a squarefree grevlex Gröbner basis, and $I_G$ has the **exact same** squarefree initial ideal under the composite order $(\omega, \prec)$.

### 2.3 Why $\operatorname{in}_\prec(I_G) \ne \operatorname{in}_\prec(I_T)$ Already in BSS's Published Orders
While Example 13 of BSS observed $\operatorname{in}_\prec(I_G) = \operatorname{in}_\prec(I_T)$ at $(3,6)$, this equality **fails starting at $(3,7)$ even under the authors' own published variable orders**. Writing $q_j = s x_{1j}$ and $p_{ijk} = t\det X_{[3],\{i,j,k\}}$ for $a < b < c < e$, repeating row 1 yields the exact graph syzygy
$$q_c p_{abe} - q_b p_{ace} + q_a p_{bce} - q_e p_{abc} = 0.$$
In the authors' published orders for $(3,7)$, $(3,8)$, and $(3,9)$, the term $q_c p_{abe}$ is the grevlex leading monomial (strictly smallest maximum index), yet its diagonal parameter monomial has a **unique preimage** in the toric parameterization—forcing $q_c p_{abe} \in \operatorname{in}_\prec(I_G) \setminus \operatorname{in}_\prec(I_T)$ (verified in [lean/BSSFourColumns.lean](lean/BSSFourColumns.lean)). By non-negative grading in newly added external columns ([lean/BSSRestriction.lean](lean/BSSRestriction.lean)), any $(3,10)$ extension preserving the authors' $(3,9)$ order inherits at least all 36 degree-2 differences.

### 2.4 Full-Degree Computations & Exact Remaining Obstructions

#### A. Complete Gröbner Bases Under Published Orders (10 bases, 14,402 relations verified over $\mathbb{Q}$ via FLINT)

| $(d,n)$ | $I_G$ minimal heads (deg $2, 3, \dots$) | $I_T$ minimal heads (deg $2, 3, \dots$) | Minimal-generator symmetric diff. | Squared heads |
| :---: | :--- | :--- | :---: | :---: |
| $(3,6)$ | `106 / 21 / 5` | `106 / 21 / 5` | 0 | **0** |
| $(3,7)$ | `295 / 70 / 42 / 5` | `295 / 71 / 41 / 5` | 10 | **0** |
| $(3,8)$ | `715 / 188 / 196 / 61 / 14` | `715 / 195 / 193 / 61 / 14` | 78 | **0** |
| $(3,9)$ | `1561 / 445 / 681 / 402 / 224 / 42` | `1561 / 469 / 695 / 412 / 224 / 42` | 376 | **0** |
| $(4,8)$ | `1100 / 323 / 463 / 224` | `1100 / 335 / 436 / 223` | 210 | **0** |

#### B. Two New Benchmark Cases: $(3,10)$ and $(4,9)$

| $(d,n)$ | Normalized volume | $I_T$ all-PBW-order check (all deg) | $I_T$ minimal heads (baseline, deg $2\dots 8$) | $I_G$ exact $\mathbb{Q}$ scan (deg $2,3,4$) | Squared heads |
| :---: | :---: | :---: | :--- | :--- | :---: |
| **$(3,10)$** | `9,239,646` | **Pass** (45,339 lattice-height checks) | `3136 / 1022 / 2130 / 2054 / 1916 / 834 / 132` (total 11,224; **max deg 8**) | `3136 / 1028 / 2089` (baseline)<br>`3136 / 979 / 2018` (extends pub.) | **0** |
| **$(4,9)$** | `10,907,231` | **Pass** (110,626 lattice-height checks) | `3508 / 1264 / 2773 / 3094 / 834` (total 11,473; **max deg 6**) | `3508 / 1191 / 2984` (baseline)<br>`3508 / 1168 / 2936` (extends pub.) | **0** |

#### C. Why BSS's Interleaved Grevlex Order Remains Open in General (Two Structural Walls)
1. **Toric wall (mixed-face lattice height):** When $p$ and $q$ are interleaved, recursive mixed faces $F$ where a $p_A$ is pulled first (with overlapping layer direction spaces $V_p \cap V_q \ne 0$) have facet slack $\delta_U(A) = w(U) - |A \cap U|$, which can equal $2, 3, \dots, d$. One must prove $\delta_U(A) / g(F, \ell_U) = 1$ on every true relative facet—and at $(3,10)$, minimal generators already reach **degree 8**, ruling out a small uniform degree bound even at $d=3$.
2. **Graph wall (initial-ideal divergence):** Because $\operatorname{in}_\prec(I_G) \ne \operatorname{in}_\prec(I_T)$ under the unweighted interleaved grevlex order (symmetric difference $> 10^5$ monomials in degree 4 at $(3,10)$), even a complete proof of toric squarefreeness in the interleaved order does **not** transfer to $I_G$ without independent control of high-degree nonlinear determinant straightening relations.

---

## 3. Honest Verification Boundary

All **6 Lean 4 files (33 audited declarations)** build with zero warnings and zero `sorry` under `Lean 4.19.0` + pinned `mathlib` (`lake --wfail build`), using only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). See [lean/build.log](lean/build.log).

| Claim / Artifact | Verification Method | Exact Scope & Caveats |
| :--- | :--- | :--- |
| **Part (1): General Khovanskii lift & $\operatorname{in}_\omega(I_G) = I_T$** | Written proof | Uses Feigin's published Thm 1.3, Thm 2.19, Cor 3.18 (`arXiv:2403.10074`) as external inputs; not formalized end-to-end in Lean |
| **Chart leading-exponent dimension lemma (`chart_piece_leads`)** | **Lean 4** (`BSSLeading.lean`, `BSSChart.lean`) | Proved from actual matrix minors under explicit diagonal-term and bigraded Hilbert-dimension hypotheses |
| **Diagonal support $\leftrightarrow$ antichain bijection & set sums** | **Lean 4** (`BSSAntichain.lean`) | Formalized for arbitrary $d \times (n-d)$ grids |
| **Toric radicality $\iff$ standard-representative doubling stability** | **Lean 4** (`BSSToric.lean`) | Exact equivalence for monomial kernels including BSS exponents; general interleaved doubling stability remains open |
| **Four-column identity, unique row-1 preimage, restriction lemma** | **Lean 4** + written | Algebraic identity, unique row-1 assignment, and non-negative-grading restriction proved in Lean (`BSSFourColumns.lean`, `BSSRestriction.lean`); order indices checked against `sources/chart_orders.json` |
| **All-$(d,n)$ $q$-first unimodular triangulation & composite order** | Written proof | Proves squarefree GB existence for $I_T$ (grevlex) and $I_G$ ($(\omega,\prec)$) for all $(d,n)$ |
| **All-PBW-order, all-degree toric checks (7 cases) & full GBs** | Exact integer / $\mathbb{Q}$ scripts | Exact Python integer bitset/GCD recursion + Julia (`Nemo`/`Groebner.jl`) + FLINT substitution checks; no floating-point convex hulls |
| **General $(d,n)$ / $d=3$ in BSS's interleaved grevlex order** | **Open** | Remaining bottleneck documented explicitly in [PART2_STRUCTURE_ZH.md](PART2_STRUCTURE_ZH.md); no counterexample found |

---

## 4. Repository Layout

```text
.
├── README.md / README_ZH.md     # English & Chinese project guides
├── PROOF_PART1_ZH.md            # General written proof of Conjecture 14(1) & weight ω
├── PART2_STRUCTURE_ZH.md        # q-first theorem, mixed-face analysis, ZDD nonfaces & obstructions
├── requirements.txt             # Pinned Python 3.10 dependencies
├── lean/                        # Self-contained Lean 4.19.0 project (6 files, 33 audited axioms)
│   ├── BSSLeading.lean          # Leading-exponent independence & dimension exhaustion
│   ├── BSSChart.lean            # Actual matrix minors & chart bigraded pieces
│   ├── BSSAntichain.lean        # Diagonal exponent ↔ antichain bijection
│   ├── BSSToric.lean            # Toric kernel radicality ↔ doubling stability
│   ├── BSSRestriction.lean      # External-column grading & initial-ideal restriction
│   ├── BSSFourColumns.lean      # Four-column determinant syzygy & unique row-1 preimage
│   └── build.log                # Captured `lake --wfail build` & axiom audit output
├── probes/                      # Exact Python (SymPy/FLINT) & Julia (Nemo/Groebner) scripts
├── results/                     # 10 full Q-Gröbner bases, ZDD minimal nonfaces, scan JSONs
├── baseline/                    # Earlier Track C probes and baseline report
├── julia/                       # Standalone Julia 1.11.9 Project.toml & Manifest.toml
└── sources/                     # BSS v2 HTML snapshot, MathRepo M2/ipynb scripts & SHA-256 hashes
```

---

## 5. Quick Reproduction

**Prerequisites:** Python 3.10 (`requirements.txt`), Julia 1.11.9 (`julia/`), and Lean 4.19.0 (`elan` / `lake`).

```powershell
# 1. Install Python & Julia dependencies
python -m pip install -r requirements.txt
julia --project=julia -e "using Pkg; Pkg.instantiate()"

# 2. Verify Lean 4 proofs & 33 axiom audits (zero warnings, zero sorry)
Push-Location lean
lake --wfail build
Pop-Location

# 3. Reproduce exact rational probes & all-PBW-order integer triangulation checks
python probes/graded_probe_exact.py --n 9 --degree 3 --p 0 --order bss-notebook
python probes/slices.py 3 10 --degree 4
python probes/slices.py 4 9 --degree 4 --extend-published
python probes/pulling_fixed.py 4 9 --order all-pbw

# 4. Reproduce full Gröbner basis over Q for (3,7) and independently verify via FLINT
python probes/quadrics.py 3 7 published "$env:TEMP/bss14_inputs"
julia --project=julia probes/full_gb.jl "$env:TEMP/bss14_inputs/3_7_published_G.txt" results/3_7_published_G.heads 0
python probes/verify_basis.py results/3_7_published_G.basis
```

> Note: Full Gröbner basis runs for $(3,9)$ and $(4,8)$ require substantial CPU time; precomputed bases and their independent FLINT verification log are archived in `results/`.

---

## 6. Sources, AI Disclosure, and Licensing

* **Primary literature:**
  * V. Borovik, B. Sturmfels, and S. Sverrisdóttir, *Coupled Cluster Degree of the Grassmannian*, *J. Symb. Comput.* **126**, 102396 (2025), [arXiv:2310.15474v2](https://arxiv.org/abs/2310.15474v2) · [MathRepo archive](https://mathrepo.mis.mpg.de/CCdegreeGrassmannian/).
  * E. Feigin, *Birational maps to Grassmannians, representations and poset polytopes*, [arXiv:2403.10074](https://arxiv.org/abs/2403.10074).
  * V. Borovik and E. Briand, *Degenerating Discriminants*, [arXiv:2607.17966](https://arxiv.org/abs/2607.17966) (Example 6.3).
  * E. Feigin and I. Makhlin, [arXiv:2610.40891](https://arxiv.org/abs/2610.40891).
* **AI-assisted research note:** Contact: `CAOXIANYUE2020@gmail.com`. Part of an ongoing exploration of AI-assisted theorem proving in algebraic quantum chemistry, following [four-electron-ccd-conjectures](https://github.com/CXY-one/four-electron-ccd-conjectures). Large language models assisted with proof drafting, exact computation scripting, Lean 4 formalization, and documentation; independent human peer review has not yet been performed.
* **Licensing note:** Original proofs, Lean 4 code, and Python/Julia scripts are released under the [MIT License](LICENSE). Third-party article snapshots and author-provided Macaulay2/Jupyter files under `sources/` retain their original copyright and licensing terms and are excluded from MIT relicensing; see [NOTICE.md](NOTICE.md) and [sources/README.md](sources/README.md).
