module

public import awesome_exams.ma117.final.y2020_fall.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p5

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2020 秋 期末 第 5 题（计算题）

原题面：求下列极限：
- 5-1：
$$\lim_{n\to+\infty}\left(\frac{n}{2n^2+3n+1^2}
+\frac{n}{2n^2+6n+2^2}+\cdots
+\frac{n}{2n^2+3nk+k^2}+\cdots
+\frac{n}{2n^2+3n^2+n^2}\right);$$
- 5-2：
$$\lim_{x\to0}\left(\frac{\ln(1+x)}x\right)^{\frac1{e^x-1}}.$$

答案与形式化口径：
- 5-1：和式一般项为 $\frac{n}{2n^2+3nk+k^2}$（$k=1,\dots,n$）。提出 $n^2$ 后
  为 $\frac1n\cdot\frac1{2+3(k/n)+(k/n)^2}$，是
  $\int_0^1\frac{dx}{2+3x+x^2}=\ln\frac43$ 的右端点黎曼和，
  故极限为 $\ln\frac43$。
- 5-2：当 $x\to0$ 时，$\ln(\ln(1+x)/x)/(e^x-1)\to-\frac12$，
  故极限为 $e^{-1/2}$。由于表达式在 $x=0$ 处分母为 $0$（Lean 中约定
  $0/0=0$、`Real.rpow 0 0 = 1`），极限使用去心邻域滤子 `𝓝[≠] 0`。
-/

/-- 第 5-1 题：黎曼和极限为 $\ln\frac43$。 -/
abbrev p5_1_stmt : Prop :=
  Tendsto sum5_1 atTop (𝓝 (Real.log (4 / 3)))

/-- 第 5-2 题：$\lim_{x\to0}\left(\frac{\ln(1+x)}x\right)^{1/(e^x-1)}=e^{-1/2}$。 -/
abbrev p5_2_stmt : Prop :=
  Tendsto expr5_2 (𝓝[≠] (0 : ℝ)) (𝓝 (Real.exp (-(1 / 2 : ℝ))))

/-- 第 5 题总命题：5-1 与 5-2 的合取。 -/
abbrev p5_stmt : Prop :=
  p5_1_stmt ∧ p5_2_stmt

end

end awesome_exams.ma117.final.y2020_fall.p5
