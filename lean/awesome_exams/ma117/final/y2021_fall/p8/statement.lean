module

public import awesome_exams.ma117.final.y2021_fall.p8.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p8

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2021 秋 期末 第 8 题（计算题）

原题面：计算下列极限：
- 8-1：$\lim\limits_{x\to0}\dfrac{(1+x)^{1/x}-e}{x}$；
- 8-2：$\lim\limits_{x\to0}\dfrac{3\sin x+x^2\cos\frac1x}{(1+\cos x)\ln(1+x)}$。

答案：
- 8-1：$-\dfrac e2$；
- 8-2：$\dfrac32$。

命题 `p8_1_stmt`、`p8_2_stmt` 分别用沿去心邻域 `𝓝[≠] 0` 的 `Tendsto`
断言上述极限值；`p8_stmt` 为二者合取。
-/

/-- 第 8-1 题：$\lim_{x\to0}\dfrac{(1+x)^{1/x}-e}{x}=-\dfrac e2$。 -/
abbrev p8_1_stmt : Prop :=
  Tendsto expr8_1 (𝓝[≠] (0 : ℝ)) (𝓝 (-(Real.exp 1 / 2)))

/-- 第 8-2 题：$\lim_{x\to0}\dfrac{3\sin x+x^2\cos(1/x)}
{(1+\cos x)\ln(1+x)}=\dfrac32$。 -/
abbrev p8_2_stmt : Prop :=
  Tendsto expr8_2 (𝓝[≠] (0 : ℝ)) (𝓝 ((3 : ℝ) / 2))

/-- 第 8 题总命题：8-1 与 8-2 的合取。 -/
abbrev p8_stmt : Prop :=
  p8_1_stmt ∧ p8_2_stmt

end

end awesome_exams.ma117.final.y2021_fall.p8
