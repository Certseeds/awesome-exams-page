module

public import awesome_exams.ma117.final.y2022_fall.p5.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p5

open Filter
open scoped Topology

public section

theorem p5 : p5_stmt := by
  unfold p5_stmt seq5
  intro f hf hf1 hfderiv
  have hlog_has : HasDerivAt (fun y : ℝ => Real.log (f y)) 2 1 := by
    have hlog := hf.hasDerivAt.log (by rw [hf1]; norm_num)
    have hval : deriv f 1 / f 1 = 2 := by
      rw [hfderiv, hf1]
      norm_num
    rwa [hval] at hlog
  have hslope := hlog_has.tendsto_slope_zero_right
  have hbase : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hgt : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hbase ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact div_pos zero_lt_one hnR
  have hcomp := hslope.comp hgt
  have hlim_log : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (f (1 + 1 / (n : ℝ))))
      atTop (𝓝 2) := by
    have hev : ((fun t : ℝ => t⁻¹ • (Real.log (f (1 + t)) - Real.log (f 1))) ∘
        (fun n : ℕ => (1 : ℝ) / (n : ℝ))) =ᶠ[atTop]
        (fun n : ℕ => (n : ℝ) * Real.log (f (1 + 1 / (n : ℝ)))) := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      rw [Function.comp_apply, hf1, Real.log_one, sub_zero, smul_eq_mul]
      have hinv : ((1 : ℝ) / (n : ℝ))⁻¹ = (n : ℝ) := by
        field_simp [hnR]
      rw [hinv]
    exact hcomp.congr' hev
  have htend1 : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hbase
    simpa using h
  have hevfy : ∀ᶠ y in 𝓝 (1 : ℝ), 0 < f y := by
    have hcont1 : Tendsto f (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa [hf1] using hf.continuousAt.tendsto
    exact hcont1.eventually (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  have hpos_event : ∀ᶠ n : ℕ in atTop, 0 < f (1 + 1 / (n : ℝ)) :=
    htend1.eventually hevfy
  have hexp_comp : Tendsto
      (fun n : ℕ => Real.exp ((n : ℝ) * Real.log (f (1 + 1 / (n : ℝ)))))
      atTop (𝓝 (Real.exp 2)) :=
    (Real.continuous_exp.continuousAt (x := (2 : ℝ))).tendsto.comp hlim_log
  have hev_pow : (fun n : ℕ => (f (1 + 1 / (n : ℝ))) ^ n) =ᶠ[atTop]
      (fun n : ℕ => Real.exp ((n : ℝ) * Real.log (f (1 + 1 / (n : ℝ))))) := by
    filter_upwards [hpos_event] with n hn
    have hx : 0 < f (1 + 1 / (n : ℝ)) := hn
    rw [← Real.rpow_natCast (f (1 + 1 / (n : ℝ))) n,
      Real.rpow_def_of_pos hx, mul_comm]
  exact hexp_comp.congr' hev_pow.symm

end

end awesome_exams.ma117.final.y2022_fall.p5
