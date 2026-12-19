module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p1_4

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 1-4 题（判断题）

原题面：$f'$ 在 $(a,b)$ 有界，则 $f$ 在 $(a,b)$ 一致连续。

该命题为**真**：$f$ 在 $(a,b)$ 上可导（前提中导数存在），且导数有界 $|f'|\le M$。
由拉格朗日中值定理，对任意 $x,y\in(a,b)$ 有
$|f(x)-f(y)|\le M|x-y|$，即 $f$ 在 $(a,b)$ 上 Lipschitz，从而一致连续。

形式化约定：
- “$f'$ 在 $(a,b)$ 存在” 写为 `∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x`；
- “$f'$ 在 $(a,b)$ 有界” 写为 `∃ M : ℝ, ∀ x ∈ Set.Ioo a b, |deriv f x| ≤ M`；
- “$f$ 在 $(a,b)$ 一致连续” 写为 `UniformContinuousOn f (Set.Ioo a b)`；
- 显式假设 `a < b`（原题区间非退化）；若 $a\ge b$ 区间为空，结论空洞成立。
-/

/-- 第 1-4 题（判断题，结论为真）：若 $f$ 在 $(a,b)$ 上可导且导数有界，
则 $f$ 在 $(a,b)$ 上一致连续。 -/
abbrev p1_4_stmt : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ),
    a < b →
    (∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x) →
    (∃ M : ℝ, ∀ x ∈ Set.Ioo a b, |deriv f x| ≤ M) →
    UniformContinuousOn f (Set.Ioo a b)

end

end awesome_exams.ma101a.final.y2020_fall.p1_4
