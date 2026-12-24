module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p1_3

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 1-3 题（判断题）的给定对象

原题面：在 $[a,b]$ 有界的函数在 $[a,b]$ 可积。

该断言为**假**：例如 $[0,1]$ 上的 Dirichlet 函数在有理点取 $1$、无理点取 $0$，
有界但在每个非退化子区间上振幅恒为 $1$，从而不是 Riemann（Darboux）可积的。

形式化约定（关于“可积”）：
- `BoundedOnInterval f s` 定义为存在常数 $M$ 使 $|f(x)|\le M$ 对所有 $x\in s$ 成立。
- `IsPartition a b n P` 定义闭区间 $[a,b]$ 的严格递增分割 $a = P_0 < P_1 < \cdots < P_n = b$。
- `RiemannIntegrableOn f a b` 直接采用经典的 **Darboux 振幅和定义**：$f$ 在 $[a,b]$ 上有界，
  且当 $a < b$ 时，对任意 $\varepsilon > 0$ 存在分割 $P$ 使 Darboux 上下和之差
  $$\sum_{i=0}^{n-1}
    \left(\sup_{[P_i,P_{i+1}]} f - \inf_{[P_i,P_{i+1}]} f\right)(P_{i+1}-P_i) < \varepsilon.$$
-/

/-- 函数 $f$ 在集合 $s$ 上（上下）有界：存在常数 $M$ 使 $|f(x)|\le M$。 -/
def BoundedOnInterval (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∃ M : ℝ, ∀ x ∈ s, |f x| ≤ M

/-- 闭区间 $[a,b]$ 的 $n$ 段严格递增分割 $a = P_0 < P_1 < \cdots < P_n = b$。 -/
def IsPartition (a b : ℝ) (n : ℕ) (P : Fin (n + 1) → ℝ) : Prop :=
  P 0 = a ∧ P (Fin.last n) = b ∧ StrictMono P

/-- 闭区间 $[a,b]$ 上的经典 Riemann（Darboux）可积性：有界且存在振幅和任意小的分割。 -/
def RiemannIntegrableOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  BoundedOnInterval f (Set.Icc a b) ∧
    (a < b → ∀ ε > 0, ∃ (n : ℕ) (P : Fin (n + 1) → ℝ), IsPartition a b n P ∧
      ∑ i : Fin n,
        (sSup (f '' Set.Icc (P i.castSucc) (P i.succ)) -
          sInf (f '' Set.Icc (P i.castSucc) (P i.succ))) *
        (P i.succ - P i.castSucc) < ε)

end

end awesome_exams.ma101a.final.y2020_fall.p1_3
