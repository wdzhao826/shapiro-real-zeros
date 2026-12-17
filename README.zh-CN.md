# Shapiro 指数多项式实零点问题的 Lean 4 形式化

[**中文修订稿（4 页）**](Shapiro-real-zeros-ZH.pdf) · [英文论文（7 页）](Shapiro-real-zeros-EN.pdf) · [中文原稿（7 页）](Shapiro-real-zeros-ZH-original.pdf) · [交互图与项目主页](https://wdzhao826.github.io/shapiro-real-zeros/zh.html) · [English](README.md)

## 中文修订稿

为什么五项反例中会出现 $1/2$ 和 $-1/4$？第 2 节从一个带两个参数的乘积出发，推导消项条件。在这一族乘积中，恰有两组参数能使所有非零项的指数实部互异。四项的情形仅在原点有一个二重零点，五项的情形则允许在同一个区间内出现任意多个单零点。

[下载修订稿与证明材料（ZIP）](Shapiro-ZH-20261217.zip) · [LaTeX 源文件](Shapiro-real-zeros-ZH.tex) · [修订版 Lean 源码](ShapiroRevised.lean) · [逐条核对说明](Verification.zh-CN.md) · [验证日志](verification/revised.log)

修订版的 [参数分类](ShapiroRevised.lean#L1051)、[四项乘积的零点重数](ShapiroRevised.lean#L1139)、[五项乘积与原反例的等式](ShapiroRevised.lean#L2849) 和 [定理 2 的区间计数](ShapiroRevised.lean#L2869) 均可直接查看。文献中的一般谱长上界和 Schmidt 递推序列零项界未在项目内重证。两条主定理都不依赖这两个外部结果。

本项目核验复系数常系数线性微分方程的实零点问题。解的自变量为实数，函数值为复数，零点要求整个复数值为零。不同特征根的实部互异。主反例所用的特征根还全部是单根。

**主反例与无界性结论均已无条件形式化。** 项目验证的是数学命题和证明。它不验证文献归属、优先权或人类审稿意见。四项外部数学结果在扩展版中列为显式前提，详见下文。

## 从哪里读起

- [ShapiroCore.lean](ShapiroCore.lean) 为 810 行的独立核心版。建议首先看第 761 行的 `explicit_counterexample`。这一定理展开了单根条件、方程、导数、区间及计数的全部量词。
- [ShapiroRevised.lean](ShapiroRevised.lean) 对应四页中文修订稿，包含开篇的两项扰动例子、两组参数的分类与主定理的证明。
- [ShapiroAll.lean](ShapiroAll.lean) 对应七页长稿，包含核心证明、各项加强及末尾的公理审计。三个单文件都只导入 Lean 和 Mathlib，含有同名声明，应分别编译。
- [Shapiro/](Shapiro/) 包含 24 个分模块源文件。[Shapiro.lean](Shapiro.lean) 汇总模块，[Audit.lean](Audit.lean) 供工程方式核验。源码包不分发编译后的证明对象。

## 命题与证明

核心版第 749 行给出修订稿式 (3) 的展开，对应长稿式 (2)。对于每个正整数 N 取 B = 5N。实部固定为 0、−1、1、−2、2，五个系数固定为 1、1、1/2、−1、−1/4。区间 [0, π/5] 内全部实零点与 Fin N 一一对应，且各点的实变量复值导数均非零。

| 在命名空间 Shapiro 内的名称 | 检验内容 |
| --- | --- |
| `factor`, `zero_iff`, `simple_iff` | 五项分解、第二因子非零及单根性的传递 |
| `exact_count`, `exact_simple_zeros` | 半周期内存在、唯一、单根，覆盖整个固定区间 |
| `ode`, `waveSum_minimal`, `ode_witness_simple` | 多项式系数与真实迭代导数构成的微分算子、最小阶和升阶 |
| `five_term_counterexample` | 核心版第 696 行，最低阶恰为五及精确计数 |
| `UniformBound`, `no_uniform_bound` | 核心版第 710、715 行，对每个 k ≥ 5 否定统一上界 |
| `shapiro_conjecture_false` | 核心版第 728 行，否定对一切正阶数成立的原命题 |
| `explicit_counterexample` | 对每个 k ≥ 5、N ≥ 1 同时给出合格方程、非零光滑解、全部 N 个单根 |

`UniformBound` 明确要求零点集有限且基数不超过给定上界，避免把无限集合的 `Set.ncard` 值误用为实际个数。`explicit_counterexample` 直接用从 `Fin N` 出发的单射和双向等价给出准确计数，无需基数约定。

## 复核

已核验的版本为 Lean 4.24.0、Mathlib v4.24.0，Mathlib 提交为 `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`。项目包含 `lean-toolchain`、`lakefile.toml`、`lake-manifest.json`。

### Windows

在项目根目录用 PowerShell 分别运行以下命令。脚本优先查找 D 盘已有的独立工具链和 Mathlib 缓存。首次使用建议先按下一节的命令准备 Lake 环境。

```powershell
.\Verify.ps1 -Mode Revised
.\Verify.ps1 -Mode Core
.\Verify.ps1 -Mode All
```

脚本仅对所选单文件执行 Lean。可以用 `-LibraryRoot` 另行指定相同结构的目录。若本地独立环境不存在，会尝试使用当前项目的 Lake 环境。另一台机器首次运行须先安装 Elan 并准备依赖。

### 其他机器或全新目录

安装 [Elan](https://github.com/leanprover/elan) 和 Git，在解压后的项目根目录运行。首次准备 Mathlib 及依赖需要网络。

```sh
lake exe cache get
lake env lean -t0 -j4 -DwarningAsError=true ShapiroRevised.lean
lake env lean -t0 -j4 -DwarningAsError=true ShapiroCore.lean
lake env lean -t0 -j4 -DwarningAsError=true ShapiroAll.lean
```

如需验证分模块构建，继续运行以下命令。

```sh
lake build Shapiro
lake env lean -DwarningAsError=true Audit.lean
```

请以进程退出码 0 和最后的 `AUDIT PASS` 共同判定成功。三个单文件均用 `-t0` 编译，并将警告视作错误。核验模块使用 Lean 的 `CollectAxioms` 遍历命名空间下声明所依赖的公理，仅允许 `propext`、`Classical.choice`、`Quot.sound`。另外用 `#print axioms` 单列主要定理。显式前提是定理类型的一部分，不能用公理清单代替检查定理类型。

## 扩展版覆盖范围

本节和下节的公式、定理编号沿用七页长稿。四页修订稿另有[逐条核对说明](Verification.zh-CN.md)。

| 论文位置 | Lean 声明 | 已核验的内容 |
| --- | --- | --- |
| 命题 2.1 | `exactly_s_terms` | 对每个 s ≥ 5，先固定非零有理系数和整数实部，再选择整数频率，得到任意多个互异零点。指数为高斯整数，最小阶为 s |
| 定理 3.1 | `interval_estimate_f`, `rootOrder_spec`, `interval_estimate_mult` | 任意序凸实集上的计数误差至多 5/2。计重由最先非零的迭代导数阶数定义并核实，只有一阶或二阶 |
| 推论 3.2 | `distribution_bound`, `distribution_limit` 及其 `_mult` 版 | 归一化计数在任意区间上的一致误差上界与极限。未单独调用概率测度弱收敛的接口 |
| 误差下界 | `sharp_error_closed` | 任意小于 2 的常数在任意大的频率范围内都有闭区间反例，未声称 5/2 为最佳值 |
| 命题 4.1 | `spectralLength_bounds`, `leastRealGap_eq_one`, `zero_spectral_limit` 及其计重版 | 最短遍历折线的长度界、实部间距与零点数的谱长度比极限 |
| 推论 4.2 | `length_budget_witness`, `extremal_limits` | 显式下界见证不依赖外部估计。完整极值不等式使用下列条带假设 |
| 定理 5.1 | `multiple_zero_identity`, `EnvelopeAux.elimination`, `arithmetic_f`, `many_arithmetic` | 重根消元及其代数推理无条件。超越性推论使用下列经典定理 |
| 格点采样 | `Lattice.sampling_recurrence`, `Lattice.grid_zero_bound` | 取样非零、阶数界及非退化性无条件。零项的一致上界使用下列递推定理 |
| 第 6 节 | `M_one`, `M_two`, `one_term_bound`, `two_term_bound`, `third_order_example`, `third_order_exact` | 前两阶精确界、两项时的 2k−3 界、三阶实例在整条实轴恰有三个根。未判定一般三阶、四阶的一致有界性 |

有两处构造作了等价调整。命题 2.1 先做 5、6、7 项三个初始例，随后在与既有实部不相交的位置每次加入三项。推论 4.2 选用 B = (L−9)/3 和较粗的线性路径上界，得到同一渐近下界。

## 四项显式数学前提

这些前提均为普通 `Prop` 定义，项目没有将其声明为公理，也没有在项目内证明它们。它们均不进入 `ShapiroCore.lean`。在扩展版中搜索下表中的定义和使用处，即可检查每个条件结论的确切前提。

| 显式前提 | 使用它的结论 |
| --- | --- |
| `Shapiro.StripBoundFive` | Novikov–Shapiro 估计在五个指定实部时的特例，用于极值上界及完整的式 (12) |
| `Shapiro.LindemannWeierstrass` | 代数频率下实零点本身的超越性 |
| `Shapiro.GelfondSchneider` | 代数频率下实零点的指数值超越及单根性 |
| `Shapiro.Lattice.SchmidtBound` | 非退化线性递推序列的零项界，用于等距格点计数 |

## 可复查的构建记录

[修订版日志](verification/revised.log)、[核心版日志](verification/core.log)、[扩展版日志](verification/all.log)、[Lake 构建记录](verification/lake-build.log) 和 [模块审计](verification/modular.log) 来自本机实际运行。分模块复核使用 Lake 的本地路径覆盖，指向已核对版本的依赖源码和缓存，源码包中的清单仍指向正式的 Git 依赖。单文件复核的搜索路径仅含标准库和外部依赖。各版本覆盖范围和辅助声明不同，声明数不等于定理数。

[SHA256SUMS.txt](SHA256SUMS.txt) 列出除校验表自身外各文件的 SHA-256。换行符变化也会改变摘要。校验表仅用于比较文件是否一致，数学核验以 Lean 检查为准。
