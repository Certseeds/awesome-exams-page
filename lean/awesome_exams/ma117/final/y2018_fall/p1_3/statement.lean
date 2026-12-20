module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p1_3

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2018 秋 期末 判断题 1-3

原题面：If $h(x)\le f(x)\le g(x)$ and
$\lim_{x\to+\infty}(g(x)-h(x))=0$, then $\lim_{x\to+\infty} f(x)$ exists.

答案：**错**。$g(x)-h(x)\to0$ 并不保证 $g,h$ 各自有极限，夹逼定理的
前提（$g,h$ 收敛到同一极限）不满足。反例：取
$$h(x)=f(x)=g(x)=\sin x,$$
则 $h\le f\le g$ 且 $g-h\equiv0\to0$，但 $\sin x$ 当 $x\to+\infty$ 时没有极限。

形式化约定：

- $x\to+\infty$ 用 `Filter.atTop` 编码；
- 命题取原全称断言的否定：不存在“对任意 $h,f,g$，若 $h\le f\le g$ 且
  $g-h\to0$，则 $f$ 在 $+\infty$ 有有限极限”这一全称断言。
-/

/-- 第 1-3 题（判断为错）：全称断言“$h\le f\le g$ 且 $g-h\to0$ 蕴含
$f$ 在 $+\infty$ 有有限极限”的否定。 -/
abbrev p1_3_stmt : Prop :=
  ¬ (∀ h f g : ℝ → ℝ,
      (∀ x : ℝ, h x ≤ f x ∧ f x ≤ g x) →
      Tendsto (fun x : ℝ => g x - h x) atTop (𝓝 0) →
      ∃ L : ℝ, Tendsto f atTop (𝓝 L))

end

end awesome_exams.ma117.final.y2018_fall.p1_3
