# 四页中文修订稿的 Lean 核对说明

对应《指数多项式的实零点——Boris Shapiro 猜想的一个五项反例》，2026 年 12 月 17 日。

## 核对结论

就本文的两条主定理及构造比较而言，没有发现还须补证的数学结论。第 4 节保留的是等距格点结果，未作稠密集推广。定理 1 中的“非零有理数”指五个固定系数，与零点所在的集合无关。

[修订版单文件](ShapiroRevised.lean) 从[原项目固定版本](https://github.com/wdzhao826/shapiro-real-zeros/tree/5028f763acdcf0ced540f8100ead44b5fc5fb83f)选取与短稿有关的 15 个模块，补入下表所标的新证明。只需运行这个文件，不要与旧版同时导入。下表的行号对应本包中的文件，声明名省略了最外层的 `Shapiro.`。

| 中文稿位置 | 可在源码中搜索的名称与起始行 | 核对结果 |
| --- | --- | --- |
| 第 1 节两项扰动 | `Opening.pair_unperturbed` 57，`pair_simple` 74，`pair_perturbed` 91 | 新增。未扰动时，零点满足 $Bx=n\pi$，$B>0$ 时均为单零点。非零实扰动后只剩原点。 |
| 定理 1 | `five_term_counterexample` 773，`no_uniform_bound` 792，`formula` 826，`explicit_counterexample` 838 | 已有。固定五项、最低阶五、固定区间上的精确单零点数和对每个 $k\ge5$ 否定统一界。方程可随频率改变。 |
| 第 2 节实因子 | `Construction.many_G_zeros` 2840 | 新增。对 $0<c<1$，原有连续包络振荡引理给出任意多个互异零点。 |
| 式 (2) 与消项 | `Construction.expansion` 974，`cancellation` 993，`exponential_expansion` 1028，`root_injective` 1041，`real_part_classification` 1051，`branch_sizes` 1164 | 新增。把乘积展开为七个候选指数项。正频率下七个候选指数互异，非零项的指数实部互异当且仅当参数为 $(1,0)$ 或 $(1/2,1/2)$，项数分别为四和五。 |
| 四项情形 | `Construction.four_zero_iff` 1085，`four_G_second` 1095，`four_derivatives` 1113，`four_order` 1139 | 新增。整个复值乘积只在原点为零，首个非零迭代导数是二阶导数。此结论只涉及所试乘积族。 |
| 式 (3) 与精确零点数 | `Construction.trial_five_eq` 2849，`trial_exact_count` 2855 | 新增。证明第二组参数给出的乘积恒等于主定理中的 $f_B$，再应用原有的精确计数定理。 |
| 定理 2 与式 (5) | `window_eq` 1234，`rootOrder_spec` 1964，`interval_chain` 2869，`distribution_bound` 1818，`distribution_bound_mult` 2098 | 新增 `interval_chain`，把已有计重和不计重估计合成正文的链式不等式。覆盖空区间、退化区间及各种端点，不要求区间有界。 |
| 误差常数 | `sharp_error_closed` 2226 | 已有。任何小于 2 的误差常数都不行。没有断定 $5/2$ 是最佳常数。 |
| 谱长 | `spectralLength_bounds` 1695，`zero_spectral_limit` 1839，`zero_spectral_limit_mult` 2124 | 已有。本文五个特征根的折线长度双边界及零点数与谱长之比的极限均不依赖外部上界。 |
| 等距格点 | `Lattice.sampling_recurrence` 2530，`Lattice.grid_zero_bound` 2562 | 已有。对式 (1) 的指数多项式，从取样到非零、非退化递推序列的归约已证明。格点上界使用外部结果，见下文。 |
| 一阶与二阶 | `M_one` 2788，`M_two` 2804 | 已有。分别给出完整上界和达到上界的例子。三、四阶一般情形未由本文解决。 |

## 形式化的边界

- 第 1 节中，一般常系数方程的通解表示、两端占优与解析性推出有限性属于背景论证。未把任意阶方程的通解分类和这条一般有限性结论整体形式化。主反例直接构造方程和解并计算其导数，不以这些背景结论为前提。
- [Novikov 与 Shapiro 的条带上界](https://staff.math.su.se/shapiro/Articles/Non-oscillation.pdf#page=6)是文献引用。精确的五项例子给出正的谱长比极限，由此可知线性增长阶无法降低。文中没有主张证明了上界的最佳常数。
- [Schmidt 的递推序列零项界](https://projecteuclid.org/journals/acta-mathematica/volume-182/issue-2/The-zero-multiplicity-of-linear-recurrence-sequences/10.1007/BF02392575.pdf#page=2)写成 `Lattice.SchmidtBound`，是 `grid_zero_bound` 的显式参数。Lean 已检查从这个前提推出格点上界的证明，未在项目内重证 Schmidt 定理。两条主定理均不使用它。
- 数学结论相同，个别证明路径不同。例如半周期唯一性在正文用严格凹性，在 Lean 中用 Rolle 定理和导数估计。误差下界在正文取靠近右端点的波峰，在 Lean 中先选靠近右端点的点，再调节频率。
- 形式化检查不判断文献归属、首创性和期刊接收条件。

## 实测与复现

本机使用 Lean 4.24.0 及 Mathlib 提交 `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`，直接调用 Lean 并指向已安装的对应版本依赖。重新运行的原核心版、原扩展版和修订版均退出 0。[修订版日志](verification/revised.log)列出 34 个重点声明的类型和所依赖的公理，并对 `Shapiro` 命名空间的 307 个声明进行传递公理审计。只出现 `propext`、`Classical.choice` 和 `Quot.sound`。声明总数含辅助声明，不等于独立定理数。审计通过也不意味着已证明所有显式前提。

在装有 Elan 和 Git 的环境中，解压后在含 `lakefile.toml` 的目录执行以下命令。首次运行须下载固定版本的依赖和 Mathlib 缓存。

```sh
lake exe cache get
lake env lean -t0 -j4 -DwarningAsError=true ShapiroRevised.lean
```

确认检查命令退出码为 0，并在控制台末尾找到 `AUDIT PASS`。日志中的 `LEAN EXIT 0` 为本次记录脚本追加的进程退出信息。
