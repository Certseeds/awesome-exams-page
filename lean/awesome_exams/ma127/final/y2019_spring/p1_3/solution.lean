module

public import awesome_exams.ma127.final.y2019_spring.p1_3.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p1_3

open Filter
open scoped Topology

public section

private lemma tendsto_one_div_add_two :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1).comp
    (tendsto_add_atTop_nat 2)
  simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h

private lemma one_div_add_two_pos (n : ℕ) :
    0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity

/-- 反例函数 $f(x,y)=-x^2$。 -/
private def counterFn1_3 : ℝ × ℝ → ℝ := fun p => -(p.1) ^ 2

private lemma counterFn1_3_localMax (p : ℝ × ℝ) (hp : p.1 = 0) :
    IsLocalMax counterFn1_3 p := by
  unfold IsLocalMax IsMaxFilter
  apply Filter.Eventually.of_forall
  intro z
  unfold counterFn1_3
  rw [hp]
  nlinarith [sq_nonneg (z.1 : ℝ)]

private lemma counterFn1_3_not_localMin (r : ℝ × ℝ) :
    ¬ IsLocalMin counterFn1_3 r := by
  intro h
  unfold IsLocalMin IsMinFilter at h
  let s : ℝ := if 0 ≤ r.1 then 1 else -1
  let q : ℕ → ℝ × ℝ := fun n => (r.1 + s * ((1 : ℝ) / ((n : ℝ) + 2)), r.2)
  have hq : Tendsto q atTop (𝓝 r) := by
    have hfirst : Tendsto (fun n : ℕ => r.1 + s * ((1 : ℝ) / ((n : ℝ) + 2)))
        atTop (𝓝 (r.1 + s * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_two)
    have hp := hfirst.prodMk_nhds (tendsto_const_nhds (x := r.2))
    simpa [q] using hp
  have hev : ∀ᶠ n : ℕ in atTop, counterFn1_3 r ≤ counterFn1_3 (q n) := hq.eventually h
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hN' := hN N le_rfl
  set t : ℝ := (1 : ℝ) / ((N : ℝ) + 2) with htdef
  have ht0 : 0 < t := one_div_add_two_pos N
  have hstrict : counterFn1_3 (q N) < counterFn1_3 r := by
    unfold counterFn1_3
    simp only [q]
    have hsq : r.1 ^ 2 < (r.1 + s * t) ^ 2 := by
      dsimp [s]
      split_ifs with ha
      · have ha' : 0 ≤ r.1 := ha
        nlinarith [sq_nonneg t, mul_nonneg ha' ht0.le, ht0]
      · have ha' : r.1 < 0 := lt_of_not_ge ha
        nlinarith [sq_nonneg t, mul_pos (neg_pos.mpr ha') ht0, ht0]
    linarith
  linarith

theorem p1_3 : p1_3_stmt := by
  intro H
  have hmax : ∃ p q : ℝ × ℝ, p ≠ q ∧ IsLocalMax counterFn1_3 p ∧
      IsLocalMax counterFn1_3 q := by
    refine ⟨((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ)), ?_, ?_, ?_⟩
    · norm_num
    · exact counterFn1_3_localMax ((0 : ℝ), (0 : ℝ)) rfl
    · exact counterFn1_3_localMax ((0 : ℝ), (1 : ℝ)) rfl
  obtain ⟨r, hr⟩ := H counterFn1_3 hmax
  exact counterFn1_3_not_localMin r hr

end

end awesome_exams.ma127.final.y2019_spring.p1_3
