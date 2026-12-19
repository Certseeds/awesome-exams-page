module

public import awesome_exams.ma101a.final.y2023_fall.p8.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Lemma
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2023_fall.p8

public section

/-! # 第 8 题解答：Rolle 定理的两次应用 -/

lemma p8_proof :
    ∀ f : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ (deriv f) →
      f (-1) = 2 → f 0 = 0 → f 1 = 4 →
      ∃ ξ ∈ Set.Ioo (-1 : ℝ) 1, deriv (deriv f) ξ = 6 := by
  intro f hf hfd hfm1 hf0 hf1
  let g : ℝ → ℝ := fun x => f x - (3 * x ^ 2 + x)
  have hpg_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 3 * y ^ 2 + y) (6 * x + 1) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have h2 := (h1.const_mul 3).add (hasDerivAt_id x)
    convert h2 using 1
    · ext y; simp
    · ring
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (deriv f x - (6 * x + 1)) x := by
    intro x
    have hfx : HasDerivAt f (deriv f x) x := (hf x).hasDerivAt
    have hp := hpg_deriv x
    have hsub := hfx.sub hp
    convert hsub using 1
  have hg_diff : Differentiable ℝ g := fun x => (hg_deriv x).differentiableAt
  have hderiv_g_eq : ∀ x : ℝ, deriv g x = deriv f x - (6 * x + 1) := by
    intro x
    exact (hg_deriv x).deriv
  have hdg_deriv : ∀ x : ℝ, HasDerivAt (deriv g) (deriv (deriv f) x - 6) x := by
    intro x
    have hfx' : HasDerivAt (deriv f) (deriv (deriv f) x) x := (hfd x).hasDerivAt
    have hlin : HasDerivAt (fun y : ℝ => 6 * y + 1) 6 x := by
      have h := (hasDerivAt_id x).const_mul 6
      have h2 := h.add_const 1
      convert h2 using 1
      · ext y; simp
      · ring
    have hsub := hfx'.sub hlin
    have hfun : deriv g = fun y : ℝ => deriv f y - (6 * y + 1) := by
      ext y
      exact hderiv_g_eq y
    rw [hfun]
    convert hsub using 1
  have hdg_diff : Differentiable ℝ (deriv g) := fun x => (hdg_deriv x).differentiableAt
  have hg_m1 : g (-1) = 0 := by
    dsimp [g]
    rw [hfm1]
    norm_num
  have hg_0 : g 0 = 0 := by
    dsimp [g]
    rw [hf0]
    norm_num
  have hg_1 : g 1 = 0 := by
    dsimp [g]
    rw [hf1]
    norm_num
  have hcontg : ContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
    hg_diff.continuous.continuousOn
  obtain ⟨c1, hc1, hc1_zero⟩ := exists_deriv_eq_zero
    (f := g) (a := (-1 : ℝ)) (b := 0) (by norm_num) (hcontg.mono (by
      intro x hx
      constructor <;> linarith [hx.1, hx.2])) (by rw [hg_m1, hg_0])
  obtain ⟨c2, hc2, hc2_zero⟩ := exists_deriv_eq_zero
    (f := g) (a := (0 : ℝ)) (b := 1) (by norm_num) (hcontg.mono (by
      intro x hx
      constructor <;> linarith [hx.1, hx.2])) (by rw [hg_0, hg_1])
  have hc12 : c1 < c2 := by linarith [hc1.2, hc2.1]
  have hcont_dg : ContinuousOn (deriv g) (Set.Icc c1 c2) :=
    hdg_diff.continuous.continuousOn
  obtain ⟨ξ, hξ, hξ_zero⟩ := exists_deriv_eq_zero
    (f := deriv g) (a := c1) (b := c2) hc12 hcont_dg (by rw [hc1_zero, hc2_zero])
  refine ⟨ξ, ⟨by linarith [hc1.1, hξ.1], by linarith [hξ.2, hc2.2]⟩, ?_⟩
  have hξ_formula : deriv (deriv g) ξ = deriv (deriv f) ξ - 6 :=
    (hdg_deriv ξ).deriv
  linarith

theorem p8 : p8_stmt := p8_proof

end

end awesome_exams.ma101a.final.y2023_fall.p8
