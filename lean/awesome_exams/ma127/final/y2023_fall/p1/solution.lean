module

public import awesome_exams.ma127.final.y2023_fall.p1.statement

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open Filter
open scoped Topology

namespace awesome_exams.ma127.final.y2023_fall.p1

public section

private noncomputable abbrev path1 (t : ℝ) : ℝ × ℝ := (t, t)

private noncomputable abbrev path2 (u : ℝ) : ℝ × ℝ :=
  (Real.sqrt u, Real.exp (-(1 / u)) - Real.sqrt u)

private noncomputable abbrev E1 (t : ℝ) : ℝ :=
  Real.log (2 * t) * (2 * t + t ^ 2)

private noncomputable abbrev E2 (u : ℝ) : ℝ :=
  1 - ((1 / u) * Real.exp (-1 * (1 / u)) +
        (1 / u) ^ (1 / 2 : ℝ) * Real.exp (-1 * (1 / u)))

private lemma path1_tendsto_domain :
    Tendsto path1 (𝓝[>] (0 : ℝ)) (𝓝[domainB1] ((0 : ℝ), (0 : ℝ))) := by
  have hc0 : Tendsto path1 (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    have h : Tendsto (fun t : ℝ => (t, t)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
      (show Continuous fun t : ℝ => (t, t) by fun_prop).tendsto 0
    simpa using h
  have hc : Tendsto path1 (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
    hc0.mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold domainB1 path1
  simp only [Set.mem_ofPred_eq]
  have ht' : 0 < t := Set.mem_Ioi.mp ht
  linarith

private lemma path1_fB1_limit :
    Tendsto (fun t : ℝ => fB1 (path1 t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  have hx0 : Tendsto (fun t : ℝ => t) l (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hconst2 : Tendsto (fun _ : ℝ => (2 : ℝ)) l (𝓝 (2 : ℝ)) := tendsto_const_nhds
  have h2t0 : Tendsto (fun t : ℝ => 2 * t) l (𝓝 0) := by
    have h := hconst2.mul hx0
    simpa using h
  have hmem2t : ∀ᶠ t in l, 2 * t ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := Set.mem_Ioi.mp ht
    exact Set.mem_Ioi.mpr (mul_pos (by norm_num) ht')
  have h2t : Tendsto (fun t : ℝ => 2 * t) l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2t0 hmem2t
  have hlog1raw := (tendsto_log_mul_rpow_nhdsGT_zero (r := (1 : ℝ)) (by norm_num)).comp h2t
  have hlim1 : Tendsto (fun t : ℝ => Real.log (2 * t) * (2 * t)) l (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_one] using hlog1raw
  have hlog2raw := (tendsto_log_mul_rpow_nhdsGT_zero (r := (2 : ℝ)) (by norm_num)).comp h2t
  have hterm2 : Tendsto (fun t : ℝ => (1 / 4 : ℝ) *
      (Real.log (2 * t) * ((2 * t) ^ (2 : ℝ)))) l (𝓝 0) := by
    have h := hlog2raw.const_mul (1 / 4 : ℝ)
    simpa [Function.comp_def] using h
  have hsum : Tendsto (fun x : ℝ => Real.log (2 * x) * (2 * x) +
        1 / 4 * (Real.log (2 * x) * (2 * x) ^ (2 : ℝ))) l (𝓝 0) := by
    simpa using hlim1.add hterm2
  have hEqE : (fun t : ℝ => Real.log (2 * t) * (2 * t) +
        (1 / 4 : ℝ) * (Real.log (2 * t) * ((2 * t) ^ (2 : ℝ)))) =ᶠ[l] E1 := by
    filter_upwards with t
    unfold E1
    rw [Real.rpow_two]
    ring
  have hE1zero : Tendsto E1 l (𝓝 0) := hsum.congr' hEqE
  have hExplim : Tendsto (fun t : ℝ => Real.exp (E1 t)) l (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto (0 : ℝ)).comp hE1zero
    simpa [Function.comp_def, Real.exp_zero] using h
  have hEq1 : (fun t : ℝ => fB1 (path1 t)) =ᶠ[l] fun t : ℝ => Real.exp (E1 t) := by
    filter_upwards [hmem2t] with t ht
    have ht' : 0 < 2 * t := Set.mem_Ioi.mp ht
    unfold fB1 path1 E1
    dsimp only
    rw [show t + t = 2 * t by ring, show 2 * t + t * t = 2 * t + t ^ 2 by ring]
    rw [Real.rpow_def_of_pos ht']
  exact hExplim.congr' hEq1.symm

private lemma rpow_half_inv_eq (u : ℝ) (hu : 0 < u) :
    (1 / u) ^ (1 / 2 : ℝ) = Real.sqrt u / u := by
  have hne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  calc
    (1 / u) ^ (1 / 2 : ℝ) = Real.sqrt (1 / u) := by rw [Real.sqrt_eq_rpow]
    _ = Real.sqrt u⁻¹ := by rw [one_div]
    _ = (Real.sqrt u)⁻¹ := Real.sqrt_inv u
    _ = 1 / Real.sqrt u := by rw [one_div]
    _ = Real.sqrt u / u := by
      field_simp [hne]
      exact (Real.sq_sqrt hu.le).symm

private lemma fB1_path2_eq (u : ℝ) (hu : 0 < u) :
    fB1 (path2 u) = Real.exp (E2 u) := by
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
  have hhalf := rpow_half_inv_eq u hu
  have hexparg : Real.exp (-(1 / u)) = Real.exp (-1 * (1 / u)) := by
    congr 1
    ring
  unfold fB1 path2 E2
  dsimp only
  rw [show Real.sqrt u + (Real.exp (-(1 / u)) - Real.sqrt u) =
      Real.exp (-(1 / u)) by ring]
  rw [show Real.sqrt u * (Real.exp (-(1 / u)) - Real.sqrt u) =
      Real.sqrt u * Real.exp (-(1 / u)) - u by rw [mul_sub, hsq]]
  rw [show Real.exp (-(1 / u)) + (Real.sqrt u * Real.exp (-(1 / u)) - u) =
      Real.exp (-(1 / u)) + Real.sqrt u * Real.exp (-(1 / u)) - u by ring]
  rw [Real.rpow_def_of_pos (Real.exp_pos _)]
  congr 1
  rw [Real.log_exp, hhalf, hexparg]
  field_simp [hu.ne']
  ring

private lemma path2_tendsto_domain :
    Tendsto path2 (𝓝[>] (0 : ℝ)) (𝓝[domainB1] ((0 : ℝ), (0 : ℝ))) := by
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  have hx0 : Tendsto (fun u : ℝ => u) l (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsqrt : Tendsto (fun u : ℝ => Real.sqrt u) l (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hx0
    simpa [Function.comp_def, Real.sqrt_zero] using h
  have h_inv : Tendsto (fun u : ℝ => 1 / u) l atTop := by
    simpa [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have h_neg : Tendsto (fun u : ℝ => -(1 / u)) l atBot :=
    tendsto_neg_atTop_atBot.comp h_inv
  have hexp0 : Tendsto (fun u : ℝ => Real.exp (-(1 / u))) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h_neg
  have hsub : Tendsto (fun u : ℝ => Real.exp (-(1 / u)) - Real.sqrt u) l (𝓝 0) := by
    have h := hexp0.sub hsqrt
    simpa using h
  have h0 : Tendsto path2 l (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    unfold path2
    exact hsqrt.prodMk_nhds hsub
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
  filter_upwards with u
  unfold domainB1 path2
  simp only [Set.mem_ofPred_eq]
  rw [show Real.sqrt u + (Real.exp (-(1 / u)) - Real.sqrt u) =
      Real.exp (-(1 / u)) by ring]
  exact Real.exp_pos _

private lemma path2_fB1_limit :
    Tendsto (fun u : ℝ => fB1 (path2 u)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp 1)) := by
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  have h_inv : Tendsto (fun u : ℝ => 1 / u) l atTop := by
    simpa [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have h1raw :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) 1 (by norm_num)).comp h_inv
  have h1 : Tendsto (fun u : ℝ => (1 / u) * Real.exp (-1 * (1 / u))) l (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_one] using h1raw
  have h2raw :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) 1 (by norm_num)).comp h_inv
  have h2 : Tendsto (fun u : ℝ => (1 / u) ^ (1 / 2 : ℝ) *
      Real.exp (-1 * (1 / u))) l (𝓝 0) := by
    simpa [Function.comp_def] using h2raw
  have hsum : Tendsto (fun u : ℝ => (1 / u) * Real.exp (-1 * (1 / u)) +
      (1 / u) ^ (1 / 2 : ℝ) * Real.exp (-1 * (1 / u))) l (𝓝 0) := by
    simpa using h1.add h2
  have hconst1 : Tendsto (fun _ : ℝ => (1 : ℝ)) l (𝓝 (1 : ℝ)) := tendsto_const_nhds
  have hE2lim : Tendsto E2 l (𝓝 1) := by
    have h := hconst1.sub hsum
    unfold E2
    simpa using h
  have hExplim : Tendsto (fun u : ℝ => Real.exp (E2 u)) l (𝓝 (Real.exp 1)) := by
    have h := (Real.continuous_exp.tendsto (1 : ℝ)).comp hE2lim
    simpa [Function.comp_def] using h
  have hpos : ∀ᶠ u in l, 0 < u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact Set.mem_Ioi.mp hu
  have hEq : (fun u : ℝ => fB1 (path2 u)) =ᶠ[l] fun u : ℝ => Real.exp (E2 u) := by
    filter_upwards [hpos] with u hu
    exact fB1_path2_eq u hu
  exact hExplim.congr' hEq.symm

theorem p1_A : p1_A_stmt := by
  unfold p1_A_stmt
  rintro ⟨L, hL⟩
  let l : Filter ℝ := 𝓝[>] (1 : ℝ)
  let cA : ℝ → ℝ × ℝ := fun x => (x, (2 : ℝ))
  have hcA0 : Tendsto cA (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ), (2 : ℝ))) :=
    (show Continuous fun x : ℝ => (x, (2 : ℝ)) by fun_prop).tendsto 1
  have hcA : Tendsto cA l (𝓝[domainA1] ((1 : ℝ), (2 : ℝ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcA0.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 1 < x := Set.mem_Ioi.mp hx
    unfold domainA1
    dsimp [cA]
    exact ⟨ne_of_gt hx', by linarith⟩
  have hcomp : Tendsto (fun x : ℝ => fA1 (x, 2)) l (𝓝 L) := hL.comp hcA
  have hx1 : Tendsto (fun x : ℝ => x) l (𝓝 (1 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hconst1 : Tendsto (fun _ : ℝ => (1 : ℝ)) l (𝓝 (1 : ℝ)) := tendsto_const_nhds
  have hbase : Tendsto (fun x : ℝ => x - 1) l (𝓝 (0 : ℝ)) := by
    have h := hx1.sub hconst1
    simpa using h
  have hmem : ∀ᶠ x in l, x - 1 ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr (Set.mem_Ioi.mp hx)
  have hvs : Tendsto (fun x : ℝ => x - 1) l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hbase hmem
  have hinv : Tendsto (fun x : ℝ => (x - 1)⁻¹) l atTop :=
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp hvs
  have h1x : Tendsto (fun x : ℝ => (1 : ℝ) + x) l (𝓝 2) := by
    have h := hconst1.add hx1
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h
  have hnum : Tendsto (fun x : ℝ => Real.log (1 + x)) l (𝓝 (Real.log 2)) :=
    ((Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto).comp h1x
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hprod : Tendsto (fun x : ℝ => (x - 1)⁻¹ * Real.log (1 + x)) l atTop :=
    Tendsto.atTop_mul_pos hlogpos hinv hnum
  have hEq : (fun x : ℝ => fA1 (x, (2 : ℝ))) =
      fun x : ℝ => (x - 1)⁻¹ * Real.log (1 + x) := by
    funext x
    unfold fA1
    rw [show 1 - x + x * 2 = 1 + x by ring, div_eq_mul_inv, mul_comm]
  have hAtTop : Tendsto (fun x : ℝ => fA1 (x, (2 : ℝ))) l atTop := by
    rw [hEq]
    exact hprod
  have hge : ∀ᶠ x in l, L + 1 ≤ fA1 (x, (2 : ℝ)) :=
    Filter.tendsto_atTop.mp hAtTop (L + 1)
  have hlt : ∀ᶠ x in l, fA1 (x, (2 : ℝ)) < L + 1 := by
    have hball := hcomp.eventually (Metric.ball_mem_nhds L (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hball] with x hx
    have hxabs : |fA1 (x, (2 : ℝ)) - L| < 1 := by simpa [Real.dist_eq] using hx
    have := (abs_lt.mp hxabs).2
    linarith
  obtain ⟨x, hx1', hx2'⟩ := (hge.and hlt).exists
  linarith

theorem p1_B : p1_B_stmt := by
  unfold p1_B_stmt
  rintro ⟨L, hL⟩
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  have hcomp1 : Tendsto (fun t : ℝ => fB1 (path1 t)) l (𝓝 L) :=
    hL.comp path1_tendsto_domain
  have hL1 : L = 1 := tendsto_nhds_unique hcomp1 path1_fB1_limit
  have hcomp2 : Tendsto (fun u : ℝ => fB1 (path2 u)) l (𝓝 L) :=
    hL.comp path2_tendsto_domain
  have hL2 : L = Real.exp 1 := tendsto_nhds_unique hcomp2 path2_fB1_limit
  have hEq : (1 : ℝ) = Real.exp 1 := hL1.symm.trans hL2
  have hgt : (1 : ℝ) < Real.exp 1 := by simp
  linarith

theorem p1 : p1_stmt := by
  unfold p1_stmt
  exact ⟨p1_A, p1_B⟩

end

end awesome_exams.ma127.final.y2023_fall.p1
