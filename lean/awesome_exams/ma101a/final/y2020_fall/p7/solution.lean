module

public import awesome_exams.ma101a.final.y2020_fall.p7.statement
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2020_fall.p7

open MeasureTheory Set Filter
open scoped Topology

public section

private noncomputable def f7 (x : ℝ) : ℝ := Real.rpow (2 - Real.cos x) (1 / 3 : ℝ)

private noncomputable def P7 (x : ℝ) : ℝ := 1 + x ^ 2 / 6 - x ^ 4 / 24

private noncomputable def g7 (t : ℝ) : ℝ := Real.rpow (1 + t) (1 / 3 : ℝ)

private noncomputable def Q7 (t : ℝ) : ℝ := 1 + t / 3 - t ^ 2 / 9

private noncomputable def u7 (x : ℝ) : ℝ := 1 - Real.cos x

private noncomputable def v7 (x : ℝ) : ℝ := x ^ 2 / 2 - x ^ 4 / 24

private noncomputable def r7 (x : ℝ) : ℝ := Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)

private lemma cos_taylor_poly (x : ℝ) :
    taylorWithinEval Real.cos 4 Set.univ 0 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h0 : iteratedDeriv 0 Real.cos 0 = 1 := by simp
  have h1 : iteratedDeriv 1 Real.cos 0 = 0 := by
    rw [show 1 = 2 * 0 + 1 by norm_num, Real.iteratedDeriv_odd_cos]
    simp
  have h2 : iteratedDeriv 2 Real.cos 0 = -1 := by
    rw [show 2 = 2 * 1 by norm_num, Real.iteratedDeriv_even_cos]
    simp
  have h3 : iteratedDeriv 3 Real.cos 0 = 0 := by
    rw [show 3 = 2 * 1 + 1 by norm_num, Real.iteratedDeriv_odd_cos]
    simp
  have h4 : iteratedDeriv 4 Real.cos 0 = 1 := by
    rw [show 4 = 2 * 2 by norm_num, Real.iteratedDeriv_even_cos]
    simp
  rw [taylor_within_apply]
  norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4]
  ring

private lemma r7_limit :
    Tendsto (fun x : ℝ => r7 x / x ^ 4) (𝓝 0) (𝓝 0) := by
  have h := Real.taylor_tendsto (f := Real.cos) (x₀ := 0) (n := 4) (s := Set.univ)
    convex_univ (mem_univ 0) Real.contDiff_cos.contDiffOn
  have h' : Tendsto
      (fun x : ℝ => (Real.cos x - taylorWithinEval Real.cos 4 Set.univ 0 x) / (x - 0) ^ 4)
      (𝓝 0) (𝓝 0) := by
    simpa using h
  have hp : taylorWithinEval Real.cos 4 Set.univ 0
      = fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    funext x
    exact cos_taylor_poly x
  have hfun :
      (fun x : ℝ => (Real.cos x - taylorWithinEval Real.cos 4 Set.univ 0 x) / (x - 0) ^ 4)
        =ᶠ[𝓝 0] fun x : ℝ => r7 x / x ^ 4 := by
    filter_upwards with x
    rw [sub_zero, hp]
    rfl
  exact h'.congr' hfun

private lemma g7_hasDeriv_at_zero : HasDerivAt g7 (1 / 3) 0 := by
  have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have h := hlin.rpow_const (p := (1 / 3 : ℝ)) (Or.inl (by norm_num : (1 + (0 : ℝ)) ≠ 0))
  have h' : HasDerivAt (fun y : ℝ => (1 + y) ^ (1 / 3 : ℝ))
      ((1 / 3 : ℝ) * (1 + (0 : ℝ)) ^ ((1 / 3 : ℝ) - 1)) 0 := by
    convert h using 1
    ring
  unfold g7
  convert h' using 1
  simp [Real.one_rpow]

private lemma g7_deriv_formula (t : ℝ) (ht : -1 < t) :
    HasDerivAt g7 ((1 / 3 : ℝ) * (1 + t) ^ (-2 / 3 : ℝ)) t := by
  have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 t := by
    simpa using (hasDerivAt_id t).const_add 1
  have hne : (1 + t) ≠ 0 := by linarith
  have h := hlin.rpow_const (p := (1 / 3 : ℝ)) (Or.inl hne)
  have h' : HasDerivAt (fun y : ℝ => (1 + y) ^ (1 / 3 : ℝ))
      ((1 / 3 : ℝ) * (1 + t) ^ ((1 / 3 : ℝ) - 1)) t := by
    convert h using 1
    ring
  unfold g7
  convert h' using 1
  rw [show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num]

private lemma g7_iteratedDeriv_two : iteratedDeriv 2 g7 0 = -2 / 9 := by
  have hev : deriv g7 =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => (1 / 3 : ℝ) * (1 + t) ^ (-2 / 3 : ℝ) := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    exact (g7_deriv_formula t ht).deriv
  have hA : HasDerivAt (fun t : ℝ => (1 / 3 : ℝ) * (1 + t) ^ (-2 / 3 : ℝ)) (-2 / 9) 0 := by
    have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have h := hlin.rpow_const (p := (-2 / 3 : ℝ)) (Or.inl (by norm_num : (1 + (0 : ℝ)) ≠ 0))
    have h' : HasDerivAt (fun y : ℝ => (1 + y) ^ (-2 / 3 : ℝ))
        (1 * (-2 / 3 : ℝ) * (1 + (0 : ℝ)) ^ ((-2 / 3 : ℝ) - 1)) 0 := by
      convert h using 1
    have h'' : HasDerivAt (fun y : ℝ => (1 + y) ^ (-2 / 3 : ℝ)) (-2 / 3) 0 := by
      simpa [Real.one_rpow] using h'
    have h3 := h''.const_mul (1 / 3 : ℝ)
    convert h3 using 1
    norm_num
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one,
    hev.deriv_eq, hA.deriv]

private lemma g7_taylor_poly (t : ℝ) :
    taylorWithinEval g7 2 (Set.Ioi (-1)) 0 t = Q7 t := by
  have h0 : iteratedDeriv 0 g7 0 = 1 := by
    simp [iteratedDeriv_zero, g7, Real.one_rpow]
  have h1 : iteratedDeriv 1 g7 0 = 1 / 3 := by
    rw [iteratedDeriv_one]
    exact g7_hasDeriv_at_zero.deriv
  have h2 : iteratedDeriv 2 g7 0 = -2 / 9 := g7_iteratedDeriv_two
  have hw0 : iteratedDerivWithin 0 g7 (Set.Ioi (-1)) 0 = iteratedDeriv 0 g7 0 := by
    have h := (iteratedDerivWithin_of_isOpen (n := 0) (f := g7) isOpen_Ioi)
      (show (0 : ℝ) ∈ Set.Ioi (-1) by norm_num)
    exact h
  have hw1 : iteratedDerivWithin 1 g7 (Set.Ioi (-1)) 0 = iteratedDeriv 1 g7 0 := by
    have h := (iteratedDerivWithin_of_isOpen (n := 1) (f := g7) isOpen_Ioi)
      (show (0 : ℝ) ∈ Set.Ioi (-1) by norm_num)
    simpa using h
  have hw2 : iteratedDerivWithin 2 g7 (Set.Ioi (-1)) 0 = iteratedDeriv 2 g7 0 := by
    have h := (iteratedDerivWithin_of_isOpen (n := 2) (f := g7) isOpen_Ioi)
      (show (0 : ℝ) ∈ Set.Ioi (-1) by norm_num)
    simpa using h
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hw0, hw1, hw2, h0, h1, h2]
  norm_num [Q7]
  ring

private lemma g7_taylor_limit :
    Tendsto (fun t : ℝ => (g7 t - Q7 t) / t ^ 2) (𝓝 0) (𝓝 0) := by
  have hcont : ContDiffOn ℝ 2 g7 (Set.Ioi (-1)) := by
    unfold g7
    apply ContDiffOn.rpow_const_of_ne
    · exact (contDiff_const.add contDiff_id).contDiffOn
    · intro t ht
      have ht' : -1 < t := ht
      have : 0 < 1 + t := by linarith
      exact this.ne'
  have h := Real.taylor_tendsto (f := g7) (x₀ := 0) (n := 2) (s := Set.Ioi (-1))
    (convex_Ioi (-1)) (show (0 : ℝ) ∈ Set.Ioi (-1) by norm_num) hcont
  have hIoi : Set.Ioi (-1 : ℝ) ∈ 𝓝 (0 : ℝ) := Ioi_mem_nhds (by norm_num)
  rw [nhdsWithin_eq_nhds.mpr hIoi] at h
  have hfun :
      (fun x : ℝ => (g7 x - taylorWithinEval g7 2 (Set.Ioi (-1)) 0 x) / (x - 0) ^ 2)
        =ᶠ[𝓝 0] fun t : ℝ => (g7 t - Q7 t) / t ^ 2 := by
    filter_upwards with t
    rw [sub_zero, g7_taylor_poly t]
  exact h.congr' hfun

/-- 第 7 题：$\sqrt[3]{2-\cos x}$ 展开到 $x^4$ 的 Peano 余项形式。 -/
theorem p7 : p7_stmt := by
  unfold p7_stmt
  have hr0 : Tendsto (fun x : ℝ => r7 x / x ^ 4) (𝓝 0) (𝓝 0) := r7_limit
  have hr0NE : Tendsto (fun x : ℝ => r7 x / x ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    hr0.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hx : Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    exact h
  have hx2 : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using hx.pow 2
  have hx4 : Tendsto (fun x : ℝ => x ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using hx.pow 4
  have hvx2 : Tendsto (fun x : ℝ => v7 x / x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
    have heq : (fun x : ℝ => v7 x / x ^ 2)
        =ᶠ[𝓝[≠] (0 : ℝ)] fun x : ℝ => (1 : ℝ) / 2 - x ^ 2 / 24 := by
      filter_upwards [self_mem_nhdsWithin] with x hxne
      have hx0 : x ≠ 0 := by simpa using hxne
      simp only [v7]
      field_simp [hx0]
    have hlim : Tendsto (fun x : ℝ => (1 : ℝ) / 2 - x ^ 2 / 24) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
      have h := (tendsto_const_nhds (x := ((1 : ℝ) / 2))).sub (hx2.div_const 24)
      simpa using h
    exact hlim.congr' heq.symm
  have hrx2 : Tendsto (fun x : ℝ => r7 x / x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hprod : Tendsto (fun x : ℝ => (r7 x / x ^ 4) * x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h := hr0NE.mul hx2
      simpa using h
    have heq : (fun x : ℝ => (r7 x / x ^ 4) * x ^ 2)
        =ᶠ[𝓝[≠] (0 : ℝ)] fun x : ℝ => r7 x / x ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with x hxne
      have hx0 : x ≠ 0 := by simpa using hxne
      field_simp [hx0]
    exact hprod.congr' heq
  have hu_over_x2 : Tendsto (fun x : ℝ => u7 x / x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
    have hlim : Tendsto (fun x : ℝ => v7 x / x ^ 2 - r7 x / x ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
      have h := hvx2.sub hrx2
      simpa using h
    have heq : (fun x : ℝ => u7 x / x ^ 2)
        =ᶠ[𝓝[≠] (0 : ℝ)] fun x : ℝ => v7 x / x ^ 2 - r7 x / x ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with x hxne
      have hx0 : x ≠ 0 := by simpa using hxne
      have hu_eq : u7 x = v7 x - r7 x := by
        simp only [u7, v7, r7]
        ring
      rw [hu_eq]
      field_simp [hx0]
    exact hlim.congr' heq.symm
  have hu_ne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), u7 x ≠ 0 := by
    have hne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), u7 x / x ^ 2 ≠ 0 :=
      hu_over_x2.eventually_ne (by norm_num : (1 / 2 : ℝ) ≠ 0)
    filter_upwards [hne] with x hx
    intro hu0
    apply hx
    rw [hu0]
    simp
  have hu0 : Tendsto u7 (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have huc : Continuous u7 := by
      unfold u7
      fun_prop
    have h := huc.continuousAt (x := (0 : ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [u7] using h
  have hu_nhd : Tendsto u7 (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hu0, ?_⟩
    filter_upwards [hu_ne] with x hx
    simpa using hx
  have hqNE : Tendsto (fun t : ℝ => (g7 t - Q7 t) / t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    g7_taylor_limit.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have halpha : Tendsto
      (fun x : ℝ => (g7 (u7 x) - Q7 (u7 x)) / (u7 x) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := hqNE.comp hu_nhd
    simpa [Function.comp_def] using h
  have hbeta : Tendsto (fun x : ℝ => (u7 x) ^ 2 / x ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 4)) := by
    have h' : Tendsto (fun x : ℝ => (u7 x / x ^ 2) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 4)) := by
      have hpow := hu_over_x2.pow 2
      convert hpow using 1
      norm_num
    have heq : (fun x : ℝ => (u7 x / x ^ 2) ^ 2)
        =ᶠ[𝓝[≠] (0 : ℝ)] fun x : ℝ => (u7 x) ^ 2 / x ^ 4 := by
      filter_upwards [self_mem_nhdsWithin] with x hxne
      have hx0 : x ≠ 0 := by simpa using hxne
      field_simp [hx0]
    exact h'.congr' heq
  -- $Q(u)-P$ 的展开极限
  have hxterm : Tendsto (fun x : ℝ => x ^ 2 / 216 - x ^ 4 / 5184) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := (hx2.div_const 216).sub (hx4.div_const 5184)
    simpa using h
  have hgamma_poly : Tendsto
      (fun x : ℝ =>
        (x ^ 2 / 216 - x ^ 4 / 5184) - (1 / 3 : ℝ) * (r7 x / x ^ 4)
          + (2 / 9 : ℝ) * ((v7 x / x ^ 2) * (r7 x / x ^ 2))
          - (1 / 9 : ℝ) * ((r7 x / x ^ 2) ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (1 / 3 : ℝ) * (r7 x / x ^ 4))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using hr0NE.const_mul (1 / 3 : ℝ)
    have h2 : Tendsto
        (fun x : ℝ => (2 / 9 : ℝ) * ((v7 x / x ^ 2) * (r7 x / x ^ 2)))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (hvx2.mul hrx2).const_mul (2 / 9 : ℝ)
    have h3 : Tendsto (fun x : ℝ => (1 / 9 : ℝ) * ((r7 x / x ^ 2) ^ 2))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (hrx2.pow 2).const_mul (1 / 9 : ℝ)
    have hsub := ((hxterm.sub h1).add h2).sub h3
    simpa using hsub
  have hgamma_eq : (fun x : ℝ => (Q7 (u7 x) - P7 x) / x ^ 4)
      =ᶠ[𝓝[≠] (0 : ℝ)]
      fun x : ℝ =>
        (x ^ 2 / 216 - x ^ 4 / 5184) - (1 / 3 : ℝ) * (r7 x / x ^ 4)
          + (2 / 9 : ℝ) * ((v7 x / x ^ 2) * (r7 x / x ^ 2))
          - (1 / 9 : ℝ) * ((r7 x / x ^ 2) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with x hxne
    have hx0 : x ≠ 0 := by simpa using hxne
    simp only [Q7, P7, u7, v7, r7]
    field_simp [hx0]
    ring
  have hgamma : Tendsto (fun x : ℝ => (Q7 (u7 x) - P7 x) / x ^ 4)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    hgamma_poly.congr' hgamma_eq.symm
  have hf_eq_g : ∀ x : ℝ, f7 x = g7 (u7 x) := by
    intro x
    simp only [f7, g7, u7]
    have harg : 2 - Real.cos x = 1 + (1 - Real.cos x) := by ring
    rw [harg]
  have hdecomp : (fun x : ℝ => (f7 x - P7 x) / x ^ 4)
      =ᶠ[𝓝[≠] (0 : ℝ)]
      fun x : ℝ =>
        (g7 (u7 x) - Q7 (u7 x)) / (u7 x) ^ 2 * ((u7 x) ^ 2 / x ^ 4)
          + (Q7 (u7 x) - P7 x) / x ^ 4 := by
    filter_upwards [hu_ne, self_mem_nhdsWithin] with x hux hxne
    have hx0 : x ≠ 0 := by simpa using hxne
    rw [hf_eq_g x]
    field_simp [hux, hx0]
    ring
  have hsum_lim : Tendsto
      (fun x : ℝ =>
        (g7 (u7 x) - Q7 (u7 x)) / (u7 x) ^ 2 * ((u7 x) ^ 2 / x ^ 4)
          + (Q7 (u7 x) - P7 x) / x ^ 4)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := (halpha.mul hbeta).add hgamma
    simpa using h
  have h_punct : Tendsto (fun x : ℝ => (f7 x - P7 x) / x ^ 4)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    hsum_lim.congr' hdecomp.symm
  have h_at0 : (f7 0 - P7 0) / (0 : ℝ) ^ 4 = 0 := by
    have hf0 : f7 0 = 1 := by
      norm_num [f7, Real.cos_zero, Real.one_rpow]
    have hP0 : P7 0 = 1 := by norm_num [P7]
    simp [hf0, hP0]
  have h_pure : Tendsto (fun x : ℝ => (f7 x - P7 x) / x ^ 4) (pure (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_pure_nhds (fun x : ℝ => (f7 x - P7 x) / x ^ 4) (0 : ℝ)
    rwa [h_at0] at h
  have h_full : Tendsto (fun x : ℝ => (f7 x - P7 x) / x ^ 4)
      (pure (0 : ℝ) ⊔ 𝓝[≠] (0 : ℝ)) (𝓝 0) := h_pure.sup h_punct
  have h_final : Tendsto (fun x : ℝ => (f7 x - P7 x) / x ^ 4) (𝓝 0) (𝓝 0) := by
    rw [pure_sup_nhdsNE (0 : ℝ)] at h_full
    exact h_full
  simpa [f7, P7] using h_final

end

end awesome_exams.ma101a.final.y2020_fall.p7
