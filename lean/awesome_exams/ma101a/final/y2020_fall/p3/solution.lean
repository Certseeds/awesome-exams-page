module

public import awesome_exams.ma101a.final.y2020_fall.p3.statement
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2020_fall.p3

open Filter MeasureTheory Set
open scoped Topology BigOperators

public section

/-- 3-1：$\lim_{x\to0}\frac{e^x+e^{-x}-2}{1-\cos x}=2$（两次洛必达法则）。 -/
theorem p3_1 : p3_1_stmt := by
  have hexp : Tendsto (fun x : ℝ => Real.exp x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using h
  have hexpneg : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hcont : Continuous fun y : ℝ => Real.exp (-y) := by fun_prop
    have h := hcont.continuousAt (x := (0 : ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using h
  have hsin : Tendsto (fun x : ℝ => Real.sin x) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuous_sin.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using h
  have hcos : Tendsto (fun x : ℝ => Real.cos x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using h
  -- 内层极限：$\lim_{x\to0}(e^x+e^{-x})/\cos x=2$
  have hinner :
      Tendsto (fun x : ℝ => (Real.exp x + Real.exp (-x)) / Real.cos x)
        (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
    have hnum : Tendsto (fun x : ℝ => Real.exp x + Real.exp (-x))
        (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
      have h := hexp.add hexpneg
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h
    have h := hnum.div hcos (by norm_num : (1 : ℝ) ≠ 0)
    have heq : ((fun x : ℝ => Real.exp x + Real.exp (-x)) / fun x : ℝ => Real.cos x)
        =ᶠ[𝓝[≠] (0 : ℝ)]
        fun x : ℝ => (Real.exp x + Real.exp (-x)) / Real.cos x := by
      filter_upwards with x
      rw [Pi.div_apply]
    have h' := h.congr' heq
    simpa [show (2 : ℝ) / 1 = 2 by norm_num] using h'
  -- $\sin x\neq 0$、$\cos x\neq 0$ 在 $0$ 附近（去心）成立
  have hnear : ∀ᶠ x in 𝓝[≠] (0 : ℝ), -Real.pi < x ∧ x < Real.pi := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), -Real.pi < x :=
      Ioi_mem_nhds (by linarith [Real.pi_pos])
    have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), x < Real.pi :=
      Iio_mem_nhds (by linarith [Real.pi_pos])
    exact h1.and h2
  have hsin_ne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), Real.sin x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, hnear] with x hx0 hxint
    have hx0' : x ≠ 0 := by simpa using hx0
    intro hsin0
    exact hx0' ((Real.sin_eq_zero_iff_of_lt_of_lt hxint.1 hxint.2).mp hsin0)
  have hcos_ne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), Real.cos x ≠ 0 := by
    have h := (Real.continuous_cos.continuousAt (x := (0 : ℝ))).eventually_ne
      (by simp : Real.cos 0 ≠ 0)
    exact h.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  -- 第一次洛必达：$(e^x-e^{-x})/\sin x \to 2$
  have hdiv :
      Tendsto (fun x : ℝ => (Real.exp x - Real.exp (-x)) / Real.sin x)
        (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
    have hnum0 : Tendsto (fun x : ℝ => Real.exp x - Real.exp (-x))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h := hexp.sub hexpneg
      simpa using h
    have hderiv_num : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
        HasDerivAt (fun y : ℝ => Real.exp y - Real.exp (-y))
          (Real.exp x + Real.exp (-x)) x := by
      filter_upwards with x
      have hneg : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
        have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
        simpa [Function.comp_def, mul_neg_one] using h
      have h := (Real.hasDerivAt_exp x).sub hneg
      convert h using 1
      ring
    have hderiv_den : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
        HasDerivAt (fun y : ℝ => Real.sin y) (Real.cos x) x :=
      Eventually.of_forall fun x => Real.hasDerivAt_sin x
    exact HasDerivAt.lhopital_zero_nhdsNE (a := (0 : ℝ))
      (f := fun y : ℝ => Real.exp y - Real.exp (-y))
      (f' := fun x : ℝ => Real.exp x + Real.exp (-x))
      (g := fun y : ℝ => Real.sin y)
      (g' := fun x : ℝ => Real.cos x)
      hderiv_num hderiv_den hcos_ne hnum0 hsin hinner
  -- 第二次洛必达：$(e^x+e^{-x}-2)/(1-\cos x)\to2$
  have hnum0 : Tendsto (fun x : ℝ => Real.exp x + Real.exp (-x) - 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := hexp.add hexpneg
    have heq : ((fun x : ℝ => Real.exp x) + fun x : ℝ => Real.exp (-x))
        =ᶠ[𝓝[≠] (0 : ℝ)] fun x : ℝ => Real.exp x + Real.exp (-x) := by
      filter_upwards with x
      rw [Pi.add_apply]
    have hsum := h.congr' heq
    have hsub := hsum.sub_const 2
    simpa [show (1 : ℝ) + 1 - 2 = 0 by norm_num] using hsub
  have hden0 : Tendsto (fun x : ℝ => 1 - Real.cos x)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hcos
    have heq : ((fun _ : ℝ => (1 : ℝ)) - fun x : ℝ => Real.cos x)
        =ᶠ[𝓝[≠] (0 : ℝ)] fun x : ℝ => 1 - Real.cos x := by
      filter_upwards with x
      rw [Pi.sub_apply]
    have h' := h.congr' heq
    simpa [show (1 : ℝ) - 1 = 0 by norm_num] using h'
  have hderiv_num : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun y : ℝ => Real.exp y + Real.exp (-y) - 2)
        (Real.exp x - Real.exp (-x)) x := by
    filter_upwards with x
    have hneg : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      simpa [Function.comp_def, mul_neg_one] using h
    have h := ((Real.hasDerivAt_exp x).add hneg).sub_const 2
    convert h using 1
  have hderiv_den : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun y : ℝ => 1 - Real.cos y) (Real.sin x) x := by
    filter_upwards with x
    have h := (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)
    convert h using 1
    ring
  exact HasDerivAt.lhopital_zero_nhdsNE (a := (0 : ℝ))
    (f := fun y : ℝ => Real.exp y + Real.exp (-y) - 2)
    (f' := fun x : ℝ => Real.exp x - Real.exp (-x))
    (g := fun y : ℝ => 1 - Real.cos y)
    (g' := fun x : ℝ => Real.sin x)
    hderiv_num hderiv_den hsin_ne hnum0 hden0 hdiv

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ j ∈ Finset.range n, f (j + 1) := by
  refine Finset.sum_bij' (fun k _ => k - 1) (fun j _ => j + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    omega
  · intro j _
    omega
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq]

private lemma integral_sin_pi_cube :
    (∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) ^ 3) = 4 / (3 * Real.pi) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    intro x _
    exact hasDerivAt_const_mul (x := x) Real.pi
  have hcont : ContinuousOn (fun _ : ℝ => Real.pi) (Set.uIcc (0 : ℝ) 1) := continuousOn_const
  have hg : Continuous fun u : ℝ => Real.sin u ^ 3 := by fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
    (f := fun x : ℝ => Real.pi * x) (f' := fun _ : ℝ => Real.pi)
    (g := fun u : ℝ => Real.sin u ^ 3) hderiv hcont hg
  have hsub' : (∫ x in (0 : ℝ)..1,
      ((fun u : ℝ => Real.sin u ^ 3) ∘ fun x : ℝ => Real.pi * x) x * Real.pi)
      = ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 3 := by
    simpa using hsub
  have hleft : (∫ x in (0 : ℝ)..1,
      ((fun u : ℝ => Real.sin u ^ 3) ∘ fun x : ℝ => Real.pi * x) x * Real.pi)
      = Real.pi * ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) ^ 3 := by
    have hfun : ((fun u : ℝ => Real.sin u ^ 3) ∘ fun x : ℝ => Real.pi * x)
        = fun x : ℝ => Real.sin (Real.pi * x) ^ 3 := by ext x; rfl
    rw [hfun]
    rw [show (fun x : ℝ => Real.sin (Real.pi * x) ^ 3 * Real.pi)
        = fun x : ℝ => Real.pi * Real.sin (Real.pi * x) ^ 3 by
      ext x; ring]
    rw [intervalIntegral.integral_const_mul]
  have hint_rpi : (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 3) = 4 / 3 := by
    have h := integral_sin_pow_odd (n := 1)
    have hR : 2 * ∏ i ∈ Finset.range 1, (2 * (i : ℝ) + 2) / (2 * i + 3) = 4 / 3 := by
      simp
      norm_num
    rw [hR] at h
    simpa using h
  have hsub2 : Real.pi * ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) ^ 3 = 4 / 3 := by
    rw [← hleft, hsub']
    exact hint_rpi
  rw [eq_div_iff (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  calc
    (∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) ^ 3) * (3 * Real.pi)
        = 3 * (Real.pi * ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) ^ 3) := by ring
    _ = 4 := by
      have h := congrArg (fun t : ℝ => 3 * t) hsub2
      norm_num at h
      exact h

private lemma tendsto_riemannSum (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1)) :
    Tendsto (fun n : ℕ =>
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, g ((k : ℝ) / (n : ℝ)))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
  have hub : UniformContinuousOn g (Set.Icc 0 1) :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous hg
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ :=
    (Metric.uniformContinuousOn_iff_le.mp hub) (ε / 2) (half_pos hε)
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt (K := ℝ) hδpos
  let N : ℕ := N0 + 1
  refine ⟨N, ?_⟩
  intro n hn
  have hNpos : 0 < N := by positivity
  have hnpos : 0 < n := lt_of_lt_of_le hNpos hn
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  have hNposR : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have h1n_pos : 0 < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hnpos)
  have h1n_lt : 1 / (n : ℝ) < δ := by
    have hle : 1 / (n : ℝ) ≤ 1 / (N : ℝ) :=
      one_div_le_one_div_of_le hNposR (by exact_mod_cast hn)
    have hNlt : 1 / (N : ℝ) < δ := by
      simpa [N, Nat.cast_add, Nat.cast_one] using hN0
    exact lt_of_le_of_lt hle hNlt
  let a : ℕ → ℝ := fun k => (k : ℝ) / (n : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = 1 := by simp [a, hnne]
  have ha_diff (k : ℕ) : a (k + 1) - a k = 1 / (n : ℝ) := by
    simp only [a]
    push_cast
    field_simp [hnne]
    ring
  have ha_le (k : ℕ) : a k ≤ a (k + 1) := by
    have h := ha_diff k
    linarith
  have ha_nonneg (k : ℕ) : 0 ≤ a k := by
    simp only [a]
    exact div_nonneg (Nat.cast_nonneg k) (le_of_lt (Nat.cast_pos.mpr hnpos))
  have ha_le_one {k : ℕ} (hk : k ≤ n) : a k ≤ 1 := by
    simp only [a]
    rw [div_le_one (Nat.cast_pos.mpr hnpos)]
    exact_mod_cast hk
  have hint : ∀ k < n, IntervalIntegrable g volume (a k) (a (k + 1)) := by
    intro k hk
    have hsub : Set.uIcc (a k) (a (k + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le (ha_le k)]
      intro x hx
      exact ⟨le_trans (ha_nonneg k) hx.1,
        le_trans hx.2 (ha_le_one (Nat.succ_le_of_lt hk))⟩
    exact (hg.mono hsub).intervalIntegrable
  have hreindex :
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, g ((k : ℝ) / (n : ℝ))
        = ∑ j ∈ Finset.range n, (1 / (n : ℝ)) * g (a (j + 1)) := by
    have h := sum_Icc_one_eq_sum_range (fun k : ℕ => g ((k : ℝ) / (n : ℝ))) n
    rw [show (∑ k ∈ Finset.Icc 1 n, g ((k : ℝ) / (n : ℝ)))
        = ∑ j ∈ Finset.range n, g (a (j + 1)) by simpa [a] using h]
    rw [Finset.mul_sum]
  have hsum_int :
      (∑ j ∈ Finset.range n, ∫ x in a j..a (j + 1), g x)
        = ∫ x in (0 : ℝ)..1, g x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := a) (f := g) hint
    simpa [ha0, han] using h
  have hterm (j : ℕ) (hj : j < n) :
      (1 / (n : ℝ)) * g (a (j + 1)) - ∫ x in a j..a (j + 1), g x
        = ∫ x in a j..a (j + 1), (g (a (j + 1)) - g x) := by
    have hintj : IntervalIntegrable g volume (a j) (a (j + 1)) := hint j hj
    have hconst : IntervalIntegrable (fun _ : ℝ => g (a (j + 1))) volume (a j) (a (j + 1)) :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_sub hconst hintj, intervalIntegral.integral_const, ha_diff j]
    simp only [smul_eq_mul]
  have hdiff :
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, g ((k : ℝ) / (n : ℝ))
          - ∫ x in (0 : ℝ)..1, g x
        = ∑ j ∈ Finset.range n, ∫ x in a j..a (j + 1), (g (a (j + 1)) - g x) := by
    rw [hreindex, ← hsum_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    exact hterm j (Finset.mem_range.mp hj)
  have hbound_each (j : ℕ) (hj : j < n) :
      ‖∫ x in a j..a (j + 1), (g (a (j + 1)) - g x)‖ ≤ (ε / 2) * (1 / (n : ℝ)) := by
    have hab : a j ≤ a (j + 1) := ha_le j
    have hmem_c : a (j + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ha_nonneg (j + 1), ha_le_one (Nat.succ_le_of_lt hj)⟩
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a j) (b := a (j + 1)) (C := ε / 2)
      (f := fun x : ℝ => g (a (j + 1)) - g x) ?_
    · have hlen : |a (j + 1) - a j| = 1 / (n : ℝ) := by
        rw [ha_diff j, abs_of_pos h1n_pos]
      simpa [hlen] using hnorm
    · intro x hx
      rw [uIoc_of_le hab] at hx
      have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨le_trans (ha_nonneg j) (le_of_lt hx.1),
          le_trans hx.2 (ha_le_one (Nat.succ_le_of_lt hj))⟩
      have hdist : dist (a (j + 1)) x ≤ δ := by
        rw [Real.dist_eq]
        have hnonneg : 0 ≤ a (j + 1) - x := by linarith [hx.2]
        rw [abs_of_nonneg hnonneg]
        have hdiff_le : a (j + 1) - x ≤ a (j + 1) - a j := by
          linarith [hx.1]
        rw [ha_diff j] at hdiff_le
        exact le_of_lt (lt_of_le_of_lt hdiff_le h1n_lt)
      have huc := hδ (a (j + 1)) hmem_c x hxmem hdist
      rw [Real.norm_eq_abs]
      simpa [Real.dist_eq, Real.norm_eq_abs] using huc
  have hsum_bound :
      ‖∑ j ∈ Finset.range n, ∫ x in a j..a (j + 1), (g (a (j + 1)) - g x)‖
        ≤ ε / 2 := by
    calc
      ‖∑ j ∈ Finset.range n, ∫ x in a j..a (j + 1), (g (a (j + 1)) - g x)‖
          ≤ ∑ j ∈ Finset.range n,
              ‖∫ x in a j..a (j + 1), (g (a (j + 1)) - g x)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range n, (ε / 2) * (1 / (n : ℝ)) := by
          exact Finset.sum_le_sum fun j hj => hbound_each j (Finset.mem_range.mp hj)
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hnne]
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  calc
    ‖(1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, g ((k : ℝ) / (n : ℝ))
        - ∫ x in (0 : ℝ)..1, g x‖
        = ‖∑ j ∈ Finset.range n, ∫ x in a j..a (j + 1), (g (a (j + 1)) - g x)‖ := by
          rw [hdiff]
    _ ≤ ε / 2 := hsum_bound
    _ < ε := half_lt_self hε

/-- 3-2：黎曼和极限等于 $\int_0^1\sin^3(\pi x)\,dx=4/(3\pi)$。 -/
theorem p3_2 : p3_2_stmt := by
  unfold p3_2_stmt
  have hg : ContinuousOn (fun x : ℝ => Real.sin (Real.pi * x) ^ 3) (Set.Icc 0 1) := by
    fun_prop
  have hlim := tendsto_riemannSum (fun x : ℝ => Real.sin (Real.pi * x) ^ 3) hg
  simpa [integral_sin_pi_cube, mul_div_assoc, one_div] using hlim

/-- 第 3 题：两小问结论同时成立。 -/
theorem p3 : p3_stmt := ⟨p3_1, p3_2⟩

end

end awesome_exams.ma101a.final.y2020_fall.p3
