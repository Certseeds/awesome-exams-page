module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p3_2

@[expose] public section

/-!
# MA102a 2024 春 期中 3-2 小题的给定对象与 Darboux 可积定义

题面：设 $f(x)=(x-\frac{1}{2})^2D(x)$，
其中 $D(x)$ 为 Dirichlet 函数，当 $x$ 为有理数时取 $1$，无理数时取 $0$。
问 $f$ 在 $[0,1]$ 上是否可积？

注意：这里的“可积”指经典的常义黎曼（Darboux）可积，
而非 Lebesgue 可积。
本函数几乎处处为 $0$，故 Lebesgue 可积且积分为 $0$，
但在 $[0,1]$ 上不是黎曼可积的。
-/

open Classical in
/-- Dirichlet 函数 $D(x)$：有理数处为 $1$，无理数处为 $0$。 -/
noncomputable def dirichletFun (x : ℝ) : ℝ :=
  if (∃ q : ℚ, (q : ℝ) = x) then 1 else 0

/-- 第 3-2 题的函数 $f(x)=(x-\frac{1}{2})^2D(x)$。 -/
noncomputable def f32 (x : ℝ) : ℝ :=
  (x - 1 / 2) ^ 2 * dirichletFun x

/-- 闭区间 $[a,b]$ 上函数的 Darboux 振幅和（上达布和与下达布和之差）。 -/
noncomputable def darbouxOscSum (f : ℝ → ℝ) {n : ℕ}
    (s : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n,
    (sSup (f '' Set.Icc (s i.castSucc) (s i.succ)) -
      sInf (f '' Set.Icc (s i.castSucc) (s i.succ))) *
      (s i.succ - s i.castSucc)

/-- 经典 Darboux（常义黎曼）可积：
$a < b$、$f$ 在 $[a,b]$ 上有界，且对任意 $\varepsilon > 0$，
存在 $[a,b]$ 的有限严格递增划分，
使其振幅和（上下 Darboux 和之差）小于 $\varepsilon$。
对闭区间有界函数，这与上下 Darboux 积分相等严格等价
（Darboux 判别准则）。 -/
def IsDarbouxIntegrable (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧
  (∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (s : Fin (n + 1) → ℝ),
      StrictMono s ∧ s 0 = a ∧ s (Fin.last n) = b ∧
      darbouxOscSum f s < ε

end

end awesome_exams.ma102a.midterm.y2024_spring.p3_2
