module

public import awesome_exams.ma101a.final.y2025_fall.p6.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2025_fall.p6

open MeasureTheory

@[expose] public section

/-!
# MA101a 2025 秋 期末 第 6 题（证明题）

原题面：设 $f(x)$ 单调增且 $f(1)=1$，$f(3)=3$，设 $g(x)$ 为 $f(x)$ 的反函数，
若 $f(x)$，$g(x)$ 都可积，求证：
1. 对 $\forall x\in[1,3]$, $[f(x)-x][g(x)-x]\le0$；
2. $\int_1^3 [f(x)+g(x)]dx=8$；
3. $\int_1^3 \frac{f(x)g(x)}{x}dx\le4$。

- 第 2 小问按题面写成两个积分之和
  `(∫ x in 1..3, f x) + (∫ x in 1..3, g x) = 8`。
- 第 3 小问中 `f x * g x / x` 的可积性由 $f,g$ 在 $[1,3]$ 上有界且
  单调可测自动得到（证明中给出），不额外增加假设。
-/

/-- 第 6(1) 题命题：$\forall x\in[1,3]$, $(f(x)-x)(g(x)-x)\le0$。 -/
abbrev p6_1_stmt : Prop :=
  ∀ (f g : ℝ → ℝ),
    StrictMonoOn f (Set.Icc (1 : ℝ) 3) →
    f 1 = 1 → f 3 = 3 →
    IsInverseOn f g →
    IntervalIntegrable f MeasureTheory.volume 1 3 →
    IntervalIntegrable g MeasureTheory.volume 1 3 →
    ∀ x ∈ Set.Icc (1 : ℝ) 3, (f x - x) * (g x - x) ≤ 0

/-- 第 6(2) 题命题：$\int_1^3 f(x)\,dx+\int_1^3 g(x)\,dx=8$。 -/
abbrev p6_2_stmt : Prop :=
  ∀ (f g : ℝ → ℝ),
    StrictMonoOn f (Set.Icc (1 : ℝ) 3) →
    f 1 = 1 → f 3 = 3 →
    IsInverseOn f g →
    IntervalIntegrable f MeasureTheory.volume 1 3 →
    IntervalIntegrable g MeasureTheory.volume 1 3 →
    (∫ x in (1 : ℝ)..3, f x) + (∫ x in (1 : ℝ)..3, g x) = 8

/-- 第 6(3) 题命题：$\int_1^3 \frac{f(x)g(x)}{x}\,dx\le4$。 -/
abbrev p6_3_stmt : Prop :=
  ∀ (f g : ℝ → ℝ),
    StrictMonoOn f (Set.Icc (1 : ℝ) 3) →
    f 1 = 1 → f 3 = 3 →
    IsInverseOn f g →
    IntervalIntegrable f MeasureTheory.volume 1 3 →
    IntervalIntegrable g MeasureTheory.volume 1 3 →
    (∫ x in (1 : ℝ)..3, f x * g x / x) ≤ 4

/-- 第 6 题：三个小问同时成立。 -/
abbrev p6_stmt : Prop :=
  p6_1_stmt ∧ p6_2_stmt ∧ p6_3_stmt

end

end awesome_exams.ma101a.final.y2025_fall.p6
