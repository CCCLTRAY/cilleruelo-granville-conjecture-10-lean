# 短区间同余与等差数列中的平方数

[English](README.md) · [最佳间隙](Squares/Gap.lean) · [证明导读](LEAN.md) · [最新核验](verification-split.txt) · [相关文献](RELATED.md) · [早期短稿](paper/crt-agreement.pdf)

| 研究稿 | 文件 | 范围 |
|---|---|---|
| 第一篇 · 等差数列中的平方数最大值 | [PDF](paper/squares-in-arithmetic-progressions.pdf) · [TeX](paper/squares-in-arithmetic-progressions.tex) | 两层极值、全部取等情况、最佳间隙、加权同余定理和双向高度比较。第 5 节说明 Lean 覆盖范围。 |
| 第二篇 · 分圆多项式、等矩与短区间同余 | [PDF](paper/cyclotomic-polynomials-and-congruences.pdf) · [TeX](paper/cyclotomic-polynomials-and-congruences.tex) | 统一常数的增长、矩向量计数和固定素因子数的估计。第 9 节区分纸面证明与形式化结果。 |
| 原合稿 | [PDF](paper/congruences-and-squares.pdf) · [TeX](paper/congruences-and-squares.tex) | 保留 [d21cece](https://github.com/CCCLTRAY/cilleruelo-granville-conjecture-10-lean/tree/d21cece6ca40a63f0129cc8c8783a5b339c98ebe) 版本及[当时的核验记录](verification-combined.txt)。第二篇讨论了原合稿第 7 节提出的上界问题。 |

2026 年 12 月 15 日 · 研究稿

## BGP 猜想与双向定量等价

[主定理](Squares/BGP.lean)给出 [Bombieri、Granville 和 Pintz 1992 年猜想](https://dms.umontreal.ca/~andrew/PDF/SquaresinAPs.pdf)的充分大长度版本，包含所有正公差和任意整数首项，并且分类全部极值数列。Lean 证明了起点存在。对每一个 $N\ge6$ 都成立的版本仍未解决。选取 $h_k<N\le h_{k+1}$，其中 $h_{2b}=b(3b+1)/2$，$h_{2b+1}=(b+1)(3b+2)/2$。最大值是 $k+1$。所有取等情形为 $(q,a)=z^2(24,1+24r)$，$z$ 为正整数，且 $h_k-N+1\le r\le0$，或 $r=1$ 且 $N=h_{k+1}$。

**排除第一族后的最大值**

考虑所有不属于 $\mathcal F=\{z^2(24,1+24r):z,r\in\mathbb Z,\ z\ne0\}$ 的数列。这里排除了整族，包括在当前长度下未取到最大值的平移。合稿定理 3 给出对充分大的 $N$ 成立的精确公式。

$$
\max_{(q,a)\notin\mathcal F} Q(N;q,a)
=\max\{Q(N;120,1),Q(N;120,49)\}
=\frac{16}{\sqrt{120}}\sqrt N+O(1).
$$

这里的误差绝对值至多为 1。这两项分别在无穷多个长度上严格超过另一项。[Lean 总定理](Squares/Second.lean) `Squares.Second.exact` 包含最大值及其可达性、全部等号条件、误差界和这两组无穷多个长度。第 4 节用同一个窗口论证处理公差 24 和 120，列出所有取等情形。[整数检查](examples/check_extrema.py)核对了有限范围内的同余根数和窗口端点。

**最佳比例与端点。** 记全部数列的最大值为 $Q(N)$，排除整族后的最大值为 $Q_2(N)$。[最佳间隙证明](Squares/Gap.lean)直接使用两个计数集合的上确界，得到

$$
\lim_{N\to\infty}\frac{Q_2(N)}{Q(N)}=\frac{2}{\sqrt5}.
$$

对固定实数 $\theta$，当且仅当 $\theta>2/\sqrt5$ 时，所有充分大的 $N$ 都满足以下断言。若某数列含有超过 $\theta Q(N)$ 个平方数，它必属于 $\mathcal F$。在端点上，取 $N=(15s^2+s)/2+1$，对每个充分大的正整数 $s$，数列 $1+120n$ 都是反例。对应声明为 `Squares.Gap.threshold_iff` 和 `Squares.Gap.endpoint`。

[Nilsson 的同期工作](https://certxiv.org/abs/certxiv:2612.00101v2)在高度假设下也得到了最终平方数最大值及跳点处模平方倍数的唯一性，并处理了其他固定次幂。第一篇第 1.2 节说明了结果的交集。

记 $C_2(\varepsilon)$ 为第 10 号猜想中每个素数幂允许两个余数时的最优常数。定理 1 和定理 3 的充分起点分别为 $\max\{2^{60},4C_2(1/4)^2\}$ 和 $\max\{2^{72},4C_2(1/4)^2\}$。第二篇第 8 节证明 $C_2(1/4)\le D_9(1/3)+9$，其中 $D_k(\tau)$ 是不含加法常数的线性形式估计 (LF) 中例外多项式的最低次数。这个次数还没有实用的数值上界。定理 3 及其充分起点均已形式化。定理 1 的具体起点和第 7 节的次数归约仍是纸笔证明。

[正向估计](Squares/Forward.lean)把本原数列中的平方根平移到短区间。[反向构造](Squares/Reverse.lean)从任意双余数例子中保留至少十六分之一的点，构造首项和公差同时很大的本原数列。[常数定理](Squares/Threshold.lean)同时证明两个猜想在二次情形下的最佳常数相等。[增长率](Squares/Rates.lean)给出上下极限的精确比例与高度门槛的渐近下界。见[最新核验记录](verification-split.txt)。

## 统一常数的上下界

第二篇定理 1 给出了更强的下界，其中 $U_d$ 可以取余数表常数 $C_d$ 或多项式常数 $P_d$。式中 $\gamma$ 为欧拉常数。

$$
\liminf_{\varepsilon\downarrow 0}
\frac{\varepsilon^2\log(1/\varepsilon)}{\log\log(1/\varepsilon)}
\log U_d(\varepsilon)\ \ge\ \frac{\mathrm e^\gamma}{4}(\log d)^2.
$$

这份证明若成立，原合稿第 (19) 式询问的上界即使在 $d=2$ 时也不成立。新的分圆论证尚未形式化，也未经过独立评审。[有限检查脚本](examples/check_cyclotomic.py)使用 Python 和 SymPy 检查行列式、图权重和同余实例。

第二篇定理 4 限制模数恰有 $n$ 个不同素因子，允许任意素数幂。对 $d\ge 2$ 和 $0<\varepsilon<1$，余数表问题和多项式问题都满足下表。

| 范围 | 最大值或量级 |
|---|---|
| $n\varepsilon<1$ | $d^n$ |
| $n\varepsilon=1$ | $d^{n-1}$ |
| $1<n\varepsilon\le2$ | $\asymp_d d^n/\sqrt{1+n-1/\varepsilon}$ |

对于第二篇第 7.3 节中用等差素数构造的特定余数表，固定正整数 $r$，在 $r<n\varepsilon<r+1$ 时，最大聚集数的量级为 $d^n n^{-r^2/2}$。这个结论限于该构造。允许任意模数时，统一常数的最优增长阶仍未确定。

这些细化估计目前只有纸笔证明。第二篇第 9 节逐项说明 Lean 覆盖范围。[整数枚举脚本](examples/check_moments.py)在六个素数的例子中核对了实际区间和矩分组。[双向构造检查](examples/check_transfer.py)核对了第 3 节的数值例子和小参数情形。

## 结论与依赖

第 10 号猜想有一个不带未证数论假设的 Lean 证明。完整入口是 [CG10Full.lean](CG10Full.lean) 中的 `CG10.prescribed_residues`。这是我们把同余计数归约到已有线性形式估计，再把估计的证明接回去的结果。它解决的是 [Cilleruelo 和 Granville 的 2006 年预印本第 8 页](https://arxiv.org/pdf/math/0608109#page=8) 的原题。这项工作尚未经过同行评审。截至 2026 年 12 月 15 日，公开检索中未发现更早的完整证明，优先权尚无法确定。

具体来说，先给定正整数 $d$ 和实数 $\varepsilon>0$。存在一个整数 $N$，使以下结论对一切正整数 $M$ 同时成立。对于每个恰好整除 $M$ 的素数幂 $q=p^{v_p(M)}$，任选至多 $d$ 个允许的余数。则
$$
        0\le x < M^{1-\varepsilon}
$$
内满足所有要求的整数不超过 $N$ 个。即使允许余数表随 $M$ 变化，结论也成立。Lean 用自然数 $x<\lceil M^{1-\varepsilon}\rceil$ 精确表示半开区间，包含零。每张表取自然数表示的标准余数即可。实际定理也允许填入不可能命中的超范围数值。

第一篇只需 [公开的线性形式估计](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L19-L21) 的有理数情形。它在同一批工作中有自己的证明，[接口](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/UniformBound.lean#L45-L62)允许各个素数独立地选择整数基。我们的最终定理没有把 Vojta、GRH、普通 abc 或这个估计列为假设。此处也不作普通 abc 足以推出本题的断言。

## 第 11 号猜想与加强版

[原文第 9 页](https://arxiv.org/pdf/math/0608109#page=9) 的第 11 号猜想沿用前文的次数约定。对任意次数为 $d\ge2$ 的首一整系数多项式 $f$，统一控制上面区间内满足 $M\mid f(x)$ 的整数个数。只有 $p^2\mid M$ 时，才要求 $p\nmid\operatorname{disc}(f)$。[最终定理](CG11.lean) 保留了这个范围。原作者已指出从第 10 号猜想推导第 11 号猜想的办法。[局部证明](CG11Local.lean) 用结式的贝祖等式证明单根性，再证明同一模 $p$ 的根至多有一个提升。

两个推广也已形式化。

- [加权部分符合定理](AgreementFull.lean) 允许每个整数 $x$ 选择不同的约数 $W(x)\mid M$。在模 $p^j$ 这一层，只统计满足 $p^j\mid W(x)$ 的点所占据的余数个数 $r_{p,j}$。若 $\sum_{p,j}r_{p,j}\log p\le d\log M$，那么任意连续 $H$ 个整数里满足 $W(x)\ge H M^\eta$ 的点数只依赖于 $d,\eta$。这里 $\eta>0$。
- [允许任意分歧的多项式定理](Ramified.lean) 允许判别式与模数有公因子，也允许判别式为零。令 $e=v_p(M)$，把每个 $p^e$ 换成 $p^{\lceil\max(e/d,\,e-v_p(\operatorname{disc}f)/2)\rceil}$，所得乘积记为 $B$。任意平移后的半开区间 $[a,a+B^{1-\varepsilon})$ 中，原同余式的解数有统一上界。证明利用 [代数闭包中的 $p$ 进距离](RamifiedLocal.lean)。

## 统一常数至少有多大

记第 10、11 号猜想的最优常数分别为 $C_d(\varepsilon)$ 和 $P_d(\varepsilon)$，用 $U_d(\varepsilon)$ 代表其中任一个。当 $d\ge 2$ 时，两者都满足

$$
\liminf_{\varepsilon\downarrow0}\varepsilon^2\log(1/\varepsilon)\log U_d(\varepsilon)
\ \ge\ \tfrac12(\log d)^2 .
$$

[最优常数的定义与两个极限下界](Optimal.lean) 对应合稿定理 6 的第一部分。[有限构造](LowerBound.lean) 证明，只要 $n\varepsilon<r+1$，就能选到任意大的无平方因子模数，解数至少为

$$
\frac{d^n}{\prod_{j=1}^{r}\left(1+(d-1)\binom{n}{j}\right)} .
$$

[多项式构造](PolynomialLower.lean) 还保证可以取在整数上完全分裂的首一多项式，其判别式与整个模数互素。[渐近估计](Growth.lean) 和构造本身只依赖 Mathlib。[初等筛法](SquarefreeBlocks.lean) 保证模数无平方因子，构造时的 $n$ 个互素因子块可以是合数。合稿命题 10 进一步要求模数恰有 $n$ 个素因子，这项附加条件仍由论文引用的 Tao–Ziegler 定理处理。

## 为什么能得到常数界

1. 设区间中有很多解，取 $k$ 个不同正解。把常数 $1$、各个解和所有有向差列在一起。线性形式估计只允许在某个非零齐次多项式的零集之外使用。先将第一坐标置为 $1$，再乘上排除重复和零的因子，所得多项式仍然非零。只要解集足够大，笛卡尔积上总能找到一个使它不为零的点。
2. 每个 $p^e\parallel M$ 下，每个非空剩余类选一个代表。保留代表的数值，其他数改成代表减去自身。这个整数变换做两次就回到原状。至少 $k-d$ 个差都被 $p^e$ 整除，贡献至少 $(k-d)e\log p$。
3. 线性形式估计的右边还含有根基项，每个相关素数计一次。对不整除 $M$ 的素数，只要它整除某个坐标或某个差，就选一个含该形式的基，恰能抵消这笔费用。整除 $M$ 的部分合计至多 $\log M$。
4. Lean 中保留较宽松的估计
$$
 (k-d-1)\log M \le (k+2)(1-\varepsilon)\log M+C_k .
$$
取 $k\varepsilon\ge d+4$。两边移项后，$\log M$ 的系数至少为 1，故 $M$ 有界。于是要么供选择的解原本就很少，要么整个模数有界。两种情形都给出只依赖于 $d,\varepsilon$ 的上界。

## 构造与数值例子

取大小相近的两两互素整数 $q_i=A+iR$，令 $M=\prod q_i$。考察所有数字 $a_i\in\{0,\ldots,d-1\}$ 给出的和 $\sum_i a_i M/q_i$。在模 $q_i$ 时只有第 $i$ 项还可能非零。固定数字向量的前几阶矩，展开 $1/(A+iR)$ 后对应低阶项全部抵消，许多不同的和就落在一个短区间里。若指定 $M$ 恰有 $n$ 个不同素因子，使用 [Tao 和 Ziegler 的定理 5](https://arxiv.org/pdf/1409.1327#page=5)。只求无平方因子时，合稿第 5.1 节给出了初等选法。这里给出必要的增长速度，最佳上界的数量级仍未确定。

原作者记载 Poonen 在 1995 年问过 $d=4,\varepsilon=1/2$ 的情形。验证上述构造的例子取 $q_i=100000081213+30i$，$0\le i\le4$，以及 $\sum a_i=7,\sum i a_i=15$。15 个向量给出 15 个不同的解，每个素数上恰好四个余数。

另一个通过有限搜索得到的例子把下界提高到 **$C_4(1/2)\ge31$**。取 $M=1141140$，允许下表中的余数。

| 模数 | 允许的余数 |
|---|---|
| 4 和 3 | 全部 |
| 5 | 0、1、2、3 |
| 7 | 0、2、3、5 |
| 11 | 0、4、5、10 |
| 13 | 0、1、2、3 |
| 19 | 0、9、10、18 |

在 $0\le x<\sqrt M$ 内，恰有 31 个整数符合这组要求。[Example31.lean](Example31.lean) 列出了它们，并证明任何适用于所有模数和余数表的统一上界至少为 31。这里没有声称 31 最优。

## 核验与归属

2026 年 12 月 15 日，Lean 4.35.0-rc2 编译通过。`leanchecker --fresh CG10Full` 从空环境重放了主定理及其导入的声明，退出码为 0，耗时约 1233 秒。独立检查器 `lean4lean` 分别重放了两个主证明模块和线性形式定理入口的 68 个声明、具体数值例子的 12 个声明。后者使用既有的导入环境。最终定理、数值下界和外部定理的公理检查均只列出 `propext`、`Classical.choice`、`Quot.sound`。

- [CG10.lean](CG10.lean) 证明从线性形式估计到原题的推导。[CG10Full.lean](CG10Full.lean) 引入该估计的证明，得到两条不带额外数论假设的定理。[核验记录](verification.txt) 含实际类型和依赖检查。
- 外部代码来自 OpenAI 数学库，采用 [Max Guillabert 为 Erdős 第 886 题移植的版本](https://github.com/max-otc/crx-erdos-886/tree/31d5dd97c997752523aa71c154dc4436db5a9fa8)。沿用了其中的线性形式定理，改写了基变换、选点、范数处理的若干步骤。第 886 题的结论没有作为输入。依赖的版本、许可证、来源与移植说明见 [NOTICE](NOTICE) 和 [OAI/PATCHES.md](OAI/PATCHES.md)。
- [检查脚本](examples/check_agreement.py) 使用 Python 标准库，执行 `python examples/check_agreement.py` 即可核验 [两个整数例子](examples/crt-certificates.json)、31 个解的例子及 84,296 组森林计算。它不承担一般定理的证明。
- [最新核验记录](verification-split.txt) 包含各模块哈希、编译结果、定理类型、公理清单和重放记录。本次 `leanchecker -v` 在各模块的导入环境中重放。另附的 `leanchecker --fresh Squares.BGP` 记录来自早期版本。上界证明给出常数的存在性，目前没有实用的上界数值。
