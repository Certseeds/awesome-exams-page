module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p5

open scoped BigOperators

@[expose] public section

/-!
# MA117 2020 秋 期末 第 5 题（计算题）的给定对象

原题面：求下列极限：
- 5-1：
$$\lim_{n\to+\infty}\sum_{k=1}^{n}\frac{n}{2n^2+3nk+k^2};$$
- 5-2：
$$\lim_{x\to0}\left(\frac{\ln(1+x)}x\right)^{\frac1{e^x-1}}.$$

（题面 5-1 中首项为 $k=1$、末项为 $k=n$，一般项分母为
$2n^2+3nk+k^2$；当 $k=n$ 时 $3nk=3n^2$、$k^2=n^2$，即末项分母为
$2n^2+3n^2+n^2$，与一般项完全一致。）

答案：
- 5-1：$\ln\frac43=2\ln2-\ln3$。
  因为
  $$\sum_{k=1}^n\frac{n}{2n^2+3nk+k^2}
  =\frac1n\sum_{k=1}^n\frac1{2+3(k/n)+(k/n)^2}$$
  是 $\int_0^1\frac{dx}{(x+1)(x+2)}
  =\ln\frac43$ 的右端点黎曼和。
- 5-2：$e^{-1/2}$。
  因为
  $$\ln\left(\frac{\ln(1+x)}x\right)^{\frac1{e^x-1}}
  =\frac{\ln(\ln(1+x)/x)}{e^x-1}\longrightarrow-\frac12.$$
-/

/-- 5-1 的黎曼和 $\sum_{k=1}^{n}\frac{n}{2n^2+3nk+k^2}$。 -/
noncomputable def sum5_1 (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    (n : ℝ) / (2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) * (k : ℝ) + (k : ℝ) ^ 2)

/-- 5-2 的表达式 $\left(\frac{\ln(1+x)}x\right)^{1/(e^x-1)}$。 -/
noncomputable def expr5_2 (x : ℝ) : ℝ :=
  Real.rpow (Real.log (1 + x) / x) (1 / (Real.exp x - 1))

end

end awesome_exams.ma117.final.y2020_fall.p5
