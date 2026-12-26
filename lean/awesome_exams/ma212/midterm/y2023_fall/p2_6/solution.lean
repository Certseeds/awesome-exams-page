module

public import awesome_exams.ma212.midterm.y2023_fall.p2_6.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.CDF
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_6

open MeasureTheory Filter
open scoped Topology

@[expose] public section

private lemma preimage26 (x : ℝ) :
    (fun u : ℝ => Real.log (u / (2 * (1 - u)))) ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Ioc (0 : ℝ) (2 * Real.exp x / (1 + 2 * Real.exp x)) := by
  ext u
  constructor
  · intro hu
    have hu0 : 0 < u := hu.2.1
    have hu1 : u < 1 := hu.2.2
    have h1u : 0 < 1 - u := by linarith
    have harg : 0 < u / (2 * (1 - u)) := div_pos hu0 (mul_pos two_pos h1u)
    have hlog : Real.log (u / (2 * (1 - u))) ≤ x := hu.1
    have hle : u / (2 * (1 - u)) ≤ Real.exp x := (Real.log_le_iff_le_exp harg).mp hlog
    have hmul : u ≤ Real.exp x * (2 * (1 - u)) :=
      (div_le_iff₀ (mul_pos two_pos h1u)).mp hle
    have hden : 0 < 1 + 2 * Real.exp x := by positivity
    refine ⟨hu0, ?_⟩
    rw [le_div_iff₀ hden]
    nlinarith
  · intro hu
    have hu0 : 0 < u := hu.1
    have huc : u ≤ 2 * Real.exp x / (1 + 2 * Real.exp x) := hu.2
    have hden : 0 < 1 + 2 * Real.exp x := by positivity
    have hc_lt : 2 * Real.exp x / (1 + 2 * Real.exp x) < 1 := by
      rw [div_lt_iff₀ hden]
      nlinarith [Real.exp_pos x]
    have hu1 : u < 1 := lt_of_le_of_lt huc hc_lt
    have h1u : 0 < 1 - u := by linarith
    have harg : 0 < u / (2 * (1 - u)) := div_pos hu0 (mul_pos two_pos h1u)
    refine ⟨?_, ⟨hu0, hu1⟩⟩
    change Real.log (u / (2 * (1 - u))) ≤ x
    rw [Real.log_le_iff_le_exp harg]
    rw [le_div_iff₀ hden] at huc
    have hmul : u ≤ Real.exp x * (2 * (1 - u)) := by nlinarith
    exact (div_le_iff₀ (mul_pos two_pos h1u)).mpr hmul

private lemma F26_rewrite (a b x : ℝ) :
    F26 a b x = (a * Real.exp ((b - 1) * x)) / (Real.exp (-x) + 2) := by
  unfold F26
  have hden : 1 + 2 * Real.exp x = Real.exp x * (Real.exp (-x) + 2) := by
    have hmul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [mul_add, hmul, mul_two]
    ring
  rw [hden]
  have hbx : b * x = x + (b - 1) * x := by ring
  rw [hbx, Real.exp_add]
  have hx : Real.exp x ≠ 0 := Real.exp_ne_zero x
  field_simp [hx]

theorem p2_6 : p2_6_stmt := by
  constructor
  · let f : ℝ → ℝ := fun u => Real.log (u / (2 * (1 - u)))
    let μ : Measure ℝ := Measure.map f (volume.restrict (Set.Ioo (0 : ℝ) 1))
    have hprobRestr : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      constructor
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      norm_num
    haveI : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := hprobRestr
    have hprobμ : IsProbabilityMeasure μ := inferInstance
    have hf : Measurable f := by
      unfold f
      fun_prop
    have hF : ∀ x : ℝ, F26 2 1 x = μ.real (Set.Iic x) := by
      intro x
      have hmap : μ.real (Set.Iic x) =
          (volume.restrict (Set.Ioo (0 : ℝ) 1)).real (f ⁻¹' Set.Iic x) := by
        exact map_measureReal_apply hf measurableSet_Iic
      rw [hmap, measureReal_restrict_apply (hf measurableSet_Iic)]
      have hpre : f ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 =
          Set.Ioc (0 : ℝ) (2 * Real.exp x / (1 + 2 * Real.exp x)) := preimage26 x
      rw [hpre]
      have hcpos : 0 < 2 * Real.exp x / (1 + 2 * Real.exp x) := by
        have hden : 0 < 1 + 2 * Real.exp x := by positivity
        exact div_pos (by positivity) hden
      rw [Real.volume_real_Ioc_of_le hcpos.le]
      simp only [sub_zero]
      unfold F26
      simp [mul_comm]
    exact ⟨μ, hprobμ, hF⟩
  · intro a b hCDF
    rcases hCDF with ⟨μ, hprob, hF⟩
    haveI : IsProbabilityMeasure μ := hprob
    have hlim : Tendsto (fun x => F26 a b x) atTop (𝓝 1) := by
      have hcdf : (fun x => F26 a b x) = ProbabilityTheory.cdf μ := by
        funext x
        have hFx : F26 a b x = μ.real (Set.Iic x) := hF x
        rw [hFx, ProbabilityTheory.cdf_eq_real]
      rw [hcdf]
      exact ProbabilityTheory.tendsto_cdf_atTop μ
    let c : ℝ := b - 1
    have hrewrite : ∀ x : ℝ, F26 a b x =
        (a * Real.exp (c * x)) / (Real.exp (-x) + 2) := by
      intro x
      exact F26_rewrite a b x
    have hlim' : Tendsto (fun x : ℝ => (a * Real.exp (c * x)) / (Real.exp (-x) + 2))
        atTop (𝓝 1) := by
      simpa [hrewrite] using hlim
    have hden : Tendsto (fun x : ℝ => Real.exp (-x) + 2) atTop (𝓝 2) := by
      have hneg : Tendsto (fun x : ℝ => -x) atTop atBot := tendsto_neg_atTop_atBot
      have hexp : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hneg
      simpa using hexp.add tendsto_const_nhds
    have hnum : Tendsto (fun x : ℝ => a * Real.exp (c * x)) atTop (𝓝 2) := by
      exact (Filter.tendsto_nhds_iff_of_tendsto_div_nhds_one hlim').mpr hden
    rcases lt_trichotomy c 0 with hc | hc | hc
    · have hcx : Tendsto (fun x : ℝ => c * x) atTop atBot :=
        (tendsto_const_mul_atBot_of_neg hc).2 tendsto_id
      have hexp : Tendsto (fun x : ℝ => Real.exp (c * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hcx
      have hzero : Tendsto (fun x : ℝ => a * Real.exp (c * x)) atTop (𝓝 0) := by
        have h := hexp.const_mul a
        simpa using h
      exfalso
      have hcontra : (2 : ℝ) = 0 := tendsto_nhds_unique hnum hzero
      norm_num at hcontra
    · have hb : b = 1 := by dsimp [c] at hc; linarith
      have hconst : Tendsto (fun x : ℝ => a) atTop (𝓝 2) := by
        simpa [hc] using hnum
      have ha : a = 2 := by
        have := tendsto_nhds_unique hconst (tendsto_const_nhds (x := a))
        exact this.symm
      exact ⟨ha, hb⟩
    · rcases lt_trichotomy a 0 with ha | ha | ha
      · have hcx : Tendsto (fun x : ℝ => c * x) atTop atTop :=
          (tendsto_const_mul_atTop_of_pos hc).2 tendsto_id
        have hexp : Tendsto (fun x : ℝ => Real.exp (c * x)) atTop atTop :=
          Real.tendsto_exp_atTop.comp hcx
        have hbot : Tendsto (fun x : ℝ => a * Real.exp (c * x)) atTop atBot :=
          hexp.const_mul_atTop_of_neg ha
        exfalso
        exact (not_tendsto_nhds_of_tendsto_atBot hbot 2) hnum
      · subst ha
        simp only [zero_mul] at hnum
        exfalso
        have hcontra : (2 : ℝ) = 0 :=
          tendsto_nhds_unique hnum (tendsto_const_nhds (x := (0 : ℝ)))
        norm_num at hcontra
      · have hcx : Tendsto (fun x : ℝ => c * x) atTop atTop :=
          (tendsto_const_mul_atTop_of_pos hc).2 tendsto_id
        have hexp : Tendsto (fun x : ℝ => Real.exp (c * x)) atTop atTop :=
          Real.tendsto_exp_atTop.comp hcx
        have htop : Tendsto (fun x : ℝ => a * Real.exp (c * x)) atTop atTop :=
          hexp.const_mul_atTop ha
        exfalso
        exact (not_tendsto_nhds_of_tendsto_atTop htop 2) hnum

end

end awesome_exams.ma212.midterm.y2023_fall.p2_6
