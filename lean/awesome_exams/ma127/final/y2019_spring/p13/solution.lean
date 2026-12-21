module

public import awesome_exams.ma127.final.y2019_spring.p13.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p13

open Filter
open scoped Topology

public section

private lemma lt_of_cos_lt_cos {a b : ℝ} (_ha0 : 0 < a) (ha2 : a < Real.pi / 2)
    (hb0 : 0 < b) (_hb2 : b < Real.pi / 2)
    (hcos : Real.cos b < Real.cos a) : a < b := by
  by_contra hnot
  have hle : b ≤ a := le_of_not_gt hnot
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hclt : Real.cos a < Real.cos b :=
      Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (le_of_lt hb0) (le_of_lt ha2) hlt
    linarith
  · rw [heq] at hcos
    exact lt_irrefl _ hcos

theorem p13 : p13_stmt := by
  intro a b hbound hrel hsum
  have ha_pos : ∀ n : ℕ, 0 < a (n + 1) := fun n => (hbound n).1
  have ha_lt_b : ∀ n : ℕ, a (n + 1) < b (n + 1) := by
    intro n
    obtain ⟨ha0, ha2, hb0, hb2⟩ := hbound n
    have hcos : Real.cos (b (n + 1)) < Real.cos (a (n + 1)) := by
      have h := hrel n
      linarith
    exact lt_of_cos_lt_cos ha0 ha2 hb0 hb2 hcos
  have hb_zero : Tendsto (fun n : ℕ => b (n + 1)) atTop (𝓝 (0 : ℝ)) :=
    hsum.tendsto_atTop_zero
  have h0le : (fun _ : ℕ => (0 : ℝ)) ≤ fun n : ℕ => a (n + 1) :=
    fun n => le_of_lt (ha_pos n)
  have hle : (fun n : ℕ => a (n + 1)) ≤ fun n : ℕ => b (n + 1) :=
    fun n => le_of_lt (ha_lt_b n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ))) hb_zero h0le hle

end

end awesome_exams.ma127.final.y2019_spring.p13
