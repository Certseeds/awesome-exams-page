module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p7

@[expose] public section

/-!
# MA203a 2022 秋 期末 B 卷 第七大题的定义

题面：设函数列 $\{f_n(x)\}$ 在 $[a, b]$ 上均可微，且收敛于 $f(x)$。
已知 $\{f_n'(x)\}$ 在 $[a, b]$ 上一致有界，证明 $\{f_n(x)\}$ 在 $[a, b]$ 上一致收敛于 $f(x)$。
-/

/-- 函数列 $F$ 的导函数列 $\{F_n'\}$ 在集合 $s$ 上一致有界：存在公共常数 $M \ge 0$（取范数自动非负）
使得对一切 $n$ 与一切 $x \in s$ 都有 $\|\mathrm{deriv}\,F_n(x)\| \le M$。 -/
def DerivUniformlyBoundedOn (F : ℕ → ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ x ∈ s, ‖deriv (F n) x‖ ≤ M

end

end awesome_exams.ma203a.final.y2022_fall_b.p7
