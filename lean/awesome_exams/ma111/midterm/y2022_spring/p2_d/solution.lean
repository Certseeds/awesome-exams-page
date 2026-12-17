module

public import awesome_exams.ma111.midterm.y2022_spring.p2_d.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2022_spring.p2_d

public section

/-!
# 2022 春 高等代数 II 期中 第 2-D 题：解答

记候选通项 `y n = ((n : ℝ) - 1) ^ 2`。直接验证 `y` 满足三阶递推
`y (k + 4) = 3 * y (k + 3) - 3 * y (k + 2) + y (k + 1)`（两边均为 `k` 的二次多项式，
`ring` 恒等），且初值 `y 1 = 0`、`y 2 = 1`、`y 3 = 4`。

对满足 `IsSolution` 的数列 `x`，归纳证明三元组 `x (k + 1) = y (k + 1)`、
`x (k + 2) = y (k + 2)`、`x (k + 3) = y (k + 3)` 对一切 `k` 成立：`k = 0` 即初值；
若对 `k` 成立，则递推关系给出 `x (k + 4) = 3 y (k + 3) - 3 y (k + 2) + y (k + 1) = y (k + 4)`，
与 `x (k + 2) = y (k + 2)`、`x (k + 3) = y (k + 3)` 组成 `k + 1` 的三元组。取 `k = n - 1`
（`n ≥ 1`）即得 `x n = y n = ((n : ℝ) - 1) ^ 2`。
-/

/-- 候选通项 `y n = ((n : ℝ) - 1) ^ 2`。 -/
private def y (n : ℕ) : ℝ := ((n : ℝ) - 1) ^ 2

/-- 候选通项在 `n = 1` 处取值 `0`。 -/
private lemma y_one : y 1 = 0 := by
  norm_num [y]

/-- 候选通项在 `n = 2` 处取值 `1`。 -/
private lemma y_two : y 2 = 1 := by
  norm_num [y]

/-- 候选通项在 `n = 3` 处取值 `4`。 -/
private lemma y_three : y 3 = 4 := by
  norm_num [y]

/-- 候选通项满足题面给出的三阶递推关系。 -/
private lemma y_rec (k : ℕ) :
    y (k + 4) = 3 * y (k + 3) - 3 * y (k + 2) + y (k + 1) := by
  unfold y
  push_cast
  ring

theorem p2_d : p2_d_stmt := by
  refine ⟨?_, ?_⟩
  · refine ⟨y_one, y_two, y_three, ?_⟩
    intro n _
    push_cast
    ring
  intro x hx n hn
  obtain ⟨hx1, hx2, hx3, hrec⟩ := hx
  have htriple : ∀ k : ℕ,
      x (k + 1) = y (k + 1) ∧ x (k + 2) = y (k + 2) ∧ x (k + 3) = y (k + 3) := by
    intro k
    induction k with
    | zero =>
        exact ⟨by rw [hx1, y_one], by rw [hx2, y_two], by rw [hx3, y_three]⟩
    | succ k ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        have hrec' : x (k + 4) = 3 * x (k + 3) - 3 * x (k + 2) + x (k + 1) :=
          hrec (k + 1) (by omega)
        have h4 : x (k + 4) = y (k + 4) := by
          rw [hrec', h3, h2, h1, y_rec k]
        exact ⟨h2, h3, h4⟩
  have hk : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hxn : x n = y n := by
    simpa [hk] using (htriple (n - 1)).1
  rw [hxn]
  rfl

end

end awesome_exams.ma111.midterm.y2022_spring.p2_d
