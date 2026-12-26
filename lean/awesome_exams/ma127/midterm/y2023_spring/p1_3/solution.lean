module

public import awesome_exams.ma127.midterm.y2023_spring.p1_3.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2023_spring.p1_3

open Filter
open scoped Topology

@[expose] public section

private noncomputable def g13 : ℝ → ℝ :=
  Function.update (fun u : ℝ => Real.log (1 + u) / u) (0 : ℝ) (1 : ℝ)

private lemma tendsto_log_one_add_div_nhdsNE :
    Tendsto (fun u : ℝ => Real.log (1 + u) / u) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hd : HasDerivAt Real.log ((1 : ℝ)⁻¹) 1 :=
    Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)
  have hlogderiv : Tendsto (fun v : ℝ => Real.log v / (v - 1)) (𝓝[≠] (1 : ℝ)) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hd
    have hfun : slope Real.log (1 : ℝ) = fun v : ℝ => Real.log v / (v - 1) := by
      funext v
      rw [slope_def_field, Real.log_one, sub_zero]
    rw [hfun] at h
    simpa using h
  have hmap : Tendsto (fun u : ℝ => 1 + u) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous (fun u : ℝ => 1 + u) := by fun_prop
      have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      simpa using h
    · refine eventually_nhdsWithin_of_forall (fun u hu => ?_)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu ⊢
      intro h
      exact hu (by linarith)
  have hcomp := hlogderiv.comp hmap
  refine Filter.Tendsto.congr (fun u => ?_) hcomp
  dsimp [Function.comp]
  rw [show 1 + u - 1 = u by ring]

private lemma continuousAt_g13 : ContinuousAt g13 0 := by
  have hratio := tendsto_log_one_add_div_nhdsNE
  simpa [g13] using
    (continuousAt_update_same (f := fun u : ℝ => Real.log (1 + u) / u)
      (x := (0 : ℝ)) (y := (1 : ℝ))).mpr hratio

private lemma f13_eq (p : ℝ × ℝ) :
    f13 1 p = if p.1 = 0 then (1 : ℝ) else p.2 * g13 (p.1 * p.2) := by
  by_cases hx : p.1 = 0
  · simp [f13, hx]
  · dsimp [f13]
    simp only [hx, ite_false]
    by_cases hxy : p.1 * p.2 = 0
    · have hy : p.2 = 0 := by
        rcases mul_eq_zero.mp hxy with h | h
        · exact absurd h hx
        · exact h
      rw [hxy, hy]
      simp [g13, Function.update]
    · have hy : p.2 ≠ 0 := by
        intro hy
        exact hxy (by simp [hy])
      have hg : g13 (p.1 * p.2) = Real.log (1 + p.1 * p.2) / (p.1 * p.2) := by
        simp [g13, Function.update, hxy]
      rw [hg]
      field_simp [hx, hy, hxy]

theorem p1_3 : p1_3_stmt := by
  unfold p1_3_stmt
  have hfun : f13 1 = fun p : ℝ × ℝ =>
      if p.1 = 0 then (1 : ℝ) else p.2 * g13 (p.1 * p.2) := by
    funext p
    exact f13_eq p
  rw [hfun]
  have hpiece : Tendsto
      (fun p : ℝ × ℝ => if p.1 = 0 then (1 : ℝ) else p.2 * g13 (p.1 * p.2))
      (𝓝 ((0 : ℝ), (1 : ℝ))) (𝓝 1) := by
    have h1 : Tendsto (fun _ : ℝ × ℝ => (1 : ℝ))
        (𝓝[Set.univ ∩ {p : ℝ × ℝ | p.1 = 0}] ((0 : ℝ), (1 : ℝ))) (𝓝 1) :=
      tendsto_const_nhds
    have h2 : Tendsto (fun p : ℝ × ℝ => p.2 * g13 (p.1 * p.2))
        (𝓝[Set.univ ∩ {p : ℝ × ℝ | ¬ p.1 = 0}] ((0 : ℝ), (1 : ℝ))) (𝓝 1) := by
      have hprod : ContinuousAt (fun p : ℝ × ℝ => p.1 * p.2) ((0 : ℝ), (1 : ℝ)) := by
        fun_prop
      have hcomp : ContinuousAt (fun p : ℝ × ℝ => g13 (p.1 * p.2)) ((0 : ℝ), (1 : ℝ)) := by
        have hg0 : ContinuousAt g13
            (((0 : ℝ), (1 : ℝ)).1 * ((0 : ℝ), (1 : ℝ)).2) := by
          simpa using continuousAt_g13
        have h := ContinuousAt.comp (x := ((0 : ℝ), (1 : ℝ)))
          (f := fun p : ℝ × ℝ => p.1 * p.2) (g := g13) hg0 hprod
        simpa [Function.comp_def] using h
      have hcont : ContinuousAt (fun p : ℝ × ℝ => p.2 * g13 (p.1 * p.2)) ((0 : ℝ), (1 : ℝ)) :=
        (continuous_snd.continuousAt).mul hcomp
      have h := hcont.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.univ ∩ {p : ℝ × ℝ | ¬ p.1 = 0}))
      simpa [g13, Function.update] using h
    have h := Filter.Tendsto.if_nhdsWithin (s := Set.univ)
      (a := ((0 : ℝ), (1 : ℝ))) (l := 𝓝 (1 : ℝ))
      (f := fun _ : ℝ × ℝ => (1 : ℝ))
      (g := fun p : ℝ × ℝ => p.2 * g13 (p.1 * p.2))
      (p := fun p : ℝ × ℝ => p.1 = 0) h1 h2
    simpa using h
  change Tendsto
    (fun p : ℝ × ℝ => if p.1 = 0 then (1 : ℝ) else p.2 * g13 (p.1 * p.2))
    (𝓝 ((0 : ℝ), (1 : ℝ)))
    (𝓝 ((fun p : ℝ × ℝ => if p.1 = 0 then (1 : ℝ) else p.2 * g13 (p.1 * p.2))
      ((0 : ℝ), (1 : ℝ))))
  simpa using hpiece

end

end awesome_exams.ma127.midterm.y2023_spring.p1_3
