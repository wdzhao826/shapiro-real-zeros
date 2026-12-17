# A five-term counterexample to Shapiro’s conjecture on real zeros of exponential polynomials

[**English paper**](Shapiro-real-zeros-EN.pdf) · [**中文修订稿**](Shapiro-real-zeros-ZH.pdf) · [Interactive figure](https://wdzhao826.github.io/shapiro-real-zeros/) · [中文验证说明](README.zh-CN.md) · [Lean theorem](ShapiroCore.lean#L761)

Can the order of a constant-coefficient linear differential equation bound the number of real zeros of every nonzero solution if distinct characteristic roots have distinct real parts? [Boris Shapiro asked this question in 2015](https://arxiv.org/pdf/1503.05295#page=2).

**The answer is negative for every order $k\ge 5$.** For each integer $N\ge 1$, set $B=5N$. The function

$$
f_B(x)=e^{2iBx}+e^{(-1-iB)x}+\tfrac12e^{(1-iB)x}-e^{-2x}-\tfrac14e^{2x}
$$

has exactly $N$ simple zeros on $[0,\pi/5]$. A zero means the full complex value vanishes. The coefficients are fixed rationals and the real parts of the exponents remain $-2,-1,0,1,2$. Each individual example has finitely many real zeros on the whole line.

## The construction

Put $T(x)=e^{-x}+\tfrac12e^x$. The identity

$$
f_B(x)=(2\cos(Bx)-T(x))(e^{iBx}+T(x))
$$

preserves the zeros of an oscillating real function because $T(x)\ge\sqrt2>1$. The terms with coincident real parts cancel in the expansion. On the fixed interval, $T(x)\le 3/2$, so the first factor changes sign between consecutive points $j\pi/B$ for $0\le j\le N$. Each of these half-periods contains exactly one simple zero.

The five exponents are distinct and all five coefficients are nonzero. Thus the minimal annihilating operator has order five. Adjoining further distinct real characteristic roots realizes the same solution in each higher order. Proposition 2.1 in the English paper also gives examples with exactly $s$ active terms for each $s\ge5$. The general cases of orders three and four are left open by this construction.

The [four-page Chinese revision](Shapiro-real-zeros-ZH.pdf) derives the coefficients by cancelling terms with repeated real parts. Within the product family of Section 2, exactly two parameter choices work. One gives four terms and only a double zero at the origin. The other gives the five-term counterexample above.

[Download the Chinese revision with its Lean proof and log](Shapiro-ZH-20261217.zip) · [LaTeX source](Shapiro-real-zeros-ZH.tex) · [Verification notes in Chinese](Verification.zh-CN.md)

## Inspect the proofs

| Result | Source |
| --- | --- |
| Parameter choices in Section 2 of the Chinese revision | [Classification](ShapiroRevised.lean#L1051) and [term counts](ShapiroRevised.lean#L1164) |
| The four-term and five-term products | [Double zero](ShapiroRevised.lean#L1139) and [identification with the original example](ShapiroRevised.lean#L2849) |
| Interval count with and without multiplicity | [Theorem 2 of the revision](ShapiroRevised.lean#L2869) |
| Factorization and preservation of zeros | [ShapiroCore.lean, line 165](ShapiroCore.lean#L165) |
| Exact count, including simplicity | [Line 361](ShapiroCore.lean#L361) |
| Minimal order five | [Line 696](ShapiroCore.lean#L696) |
| Negation of the uniform bound | [Lines 710–729](ShapiroCore.lean#L710-L729) |
| Full theorem with all quantifiers expanded | [Line 761](ShapiroCore.lean#L761) |
| Extended results | [Standalone file](ShapiroAll.lean) or [24 source modules](Shapiro/) |

## Reproduce the Lean checks

The project pins Lean 4.24.0 and [Mathlib at f897ebc](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). With Git and [Elan](https://github.com/leanprover/elan) installed, run the following commands from a terminal.

~~~sh
git clone https://github.com/wdzhao826/shapiro-real-zeros.git
cd shapiro-real-zeros
lake exe cache get
lake env lean -t0 -j4 -DwarningAsError=true ShapiroCore.lean
~~~

For the Chinese revision, the extended standalone proof and the modular check, run

~~~sh
lake env lean -t0 -j4 -DwarningAsError=true ShapiroRevised.lean
lake env lean -t0 -j4 -DwarningAsError=true ShapiroAll.lean
lake build Shapiro
lake env lean -DwarningAsError=true Audit.lean
~~~

Each audit should print **AUDIT PASS** and exit with code 0. The three standalone files include overlapping declarations. Compile them separately.

The audit checks the transitive axiom dependencies of declarations in the Shapiro namespace. The only permitted axioms are propext, Classical.choice and Quot.sound. The main counterexample and the failure of the uniform bound require **no external mathematical hypotheses**.

Some extended theorems take explicit hypotheses. The upper bound in Corollary 4.2 uses StripBoundFive. The arithmetic results use LindemannWeierstrass and GelfondSchneider. The uniform lattice bound uses Lattice.SchmidtBound. These inputs are visible in the theorem statements. See the [audit](Audit.lean) and [extended proof log](verification/all.log).

[Revised proof log](verification/revised.log) · [Core log](verification/core.log) · [Modular audit](verification/modular.log) · [Lake build](verification/lake-build.log) · [SHA-256 checksums](SHA256SUMS.txt)

## Manuscripts

The [English paper](Shapiro-real-zeros-EN.pdf) and [original Chinese paper](Shapiro-real-zeros-ZH-original.pdf) are seven pages long. Their section numbers match the extended results above. The [Chinese revision](Shapiro-real-zeros-ZH.pdf) focuses on the construction, interval counts, spectral length, lattice sampling and low orders. The methodology note describes the human contribution and the use of OpenAI Codex (GPT-6) on page 1 of the revision and page 2 of the longer papers.
