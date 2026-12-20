module

public import awesome_exams.ma117.final.y2022_fall.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p6

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2022 秋 期末 第 6 题（计算题）

原题面：计算下列极限：
- 6-1：$\displaystyle\lim_{x\to0^+}\frac{\ln\tan 7x}{\ln\tan 2x}$；
- 6-2：$\displaystyle\lim_{n\to\infty}\sum_{k=1}^n\frac{k}{n^2}
  \sin^2\left(1+\frac{k}{n}\right)$。

答案：
- 6-1：$1$；
- 6-2：$\displaystyle\frac14-\frac14\sin4-\frac18\cos4+\frac18\cos2$。

说明：6-1 用右极限滤子 `𝓝[>] 0`；6-2 按黎曼和
$\frac1n\sum_{k=1}^n g(k/n)$（$g(x)=x\sin^2(1+x)$）化为
$\int_0^1x\sin^2(1+x)\,dx$ 后求出闭式（推导见 `defs.lean`）。
-/

/-- 第 6-1 题：$\lim_{x\to0^+}\dfrac{\ln\tan7x}{\ln\tan2x}=1$。 -/
abbrev p6_1_stmt : Prop :=
  Tendsto ratio6_1 (𝓝[>] (0 : ℝ)) (𝓝 1)

/-- 第 6-2 题：$\lim_{n\to\infty}\sum_{k=1}^n\frac{k}{n^2}
\sin^2(1+\frac{k}{n})=\frac14-\frac14\sin4-\frac18\cos4+\frac18\cos2$。 -/
abbrev p6_2_stmt : Prop :=
  Tendsto sum6_2 atTop
    (𝓝 (1 / 4 - Real.sin 4 / 4 - Real.cos 4 / 8 + Real.cos 2 / 8))

/-- 第 6 题总命题：6-1 与 6-2 的合取。 -/
abbrev p6_stmt : Prop :=
  p6_1_stmt ∧ p6_2_stmt

end

end awesome_exams.ma117.final.y2022_fall.p6
