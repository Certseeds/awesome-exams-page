module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2025_fall.p6

@[expose] public section

/-!
# MA101a 2025 秋 期末 第 6 题（证明题：反函数积分）的给定概念

原题面：设 $f(x)$ 单调增且 $f(1)=1$，$f(3)=3$，设 $g(x)$ 为 $f(x)$ 的反函数，
若 $f(x)$，$g(x)$ 都可积，求证：
1. $\forall x\in[1,3]$, $[f(x)-x][g(x)-x]\le0$；
2. $\int_1^3 [f(x)+g(x)]dx=8$；
3. $\int_1^3 \frac{f(x)g(x)}{x}dx\le4$。

形式化约定：
- “单调增”取严格单调 `StrictMonoOn f (Set.Icc 1 3)`（反函数存在需要严格单调）；
- `IsInverseOn f g` 描述 $g$ 是 $f$ 在 $[1,3]$ 上的反函数：两者都把 $[1,3]$
  映入 $[1,3]$，且在 $[1,3]$ 上左右互逆；
- 可积性用 `IntervalIntegrable f MeasureTheory.volume 1 3` 与
  `IntervalIntegrable g MeasureTheory.volume 1 3`。
-/

/-- `IsInverseOn f g`：$f,g$ 都将 $[1,3]$ 映入 $[1,3]$，且在 $[1,3]$ 上互为反函数。 -/
def IsInverseOn (f g : ℝ → ℝ) : Prop :=
  Set.MapsTo f (Set.Icc (1 : ℝ) 3) (Set.Icc (1 : ℝ) 3) ∧
    Set.MapsTo g (Set.Icc (1 : ℝ) 3) (Set.Icc (1 : ℝ) 3) ∧
    (∀ x ∈ Set.Icc (1 : ℝ) 3, g (f x) = x) ∧
    (∀ y ∈ Set.Icc (1 : ℝ) 3, f (g y) = y)

end

end awesome_exams.ma101a.final.y2025_fall.p6
