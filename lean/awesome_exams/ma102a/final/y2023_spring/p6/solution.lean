module

public import awesome_exams.ma102a.final.y2023_spring.p6.statement
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2023_spring.p6

open MeasureTheory Set

public section

/-! # 第 6 题解答 -/

private lemma surfaceElement_nonneg (r : P2 → P3) (p : P2) :
    0 ≤ surfaceElement r p := by
  unfold surfaceElement norm33
  exact Real.sqrt_nonneg _

theorem p6 : p6_stmt := by
  intro D r f hK hConn _ hReg hfcont
  let S : Set P3 := r '' D
  have hScompact : IsCompact S := hK.image_of_continuousOn hReg.continuous_r
  have hSconn : IsConnected S := hConn.image r hReg.continuous_r
  have hSne : S.Nonempty := hSconn.nonempty
  obtain ⟨pmin, hpminS, hmin⟩ := hScompact.exists_isMinOn hSne hfcont
  obtain ⟨pmax, hpmaxS, hmax⟩ := hScompact.exists_isMaxOn hSne hfcont
  let m : ℝ := f pmin
  let M : ℝ := f pmax
  have hmM : m ≤ M := hmin hpmaxS
  have hDmeas : MeasurableSet D := hK.measurableSet
  have hJint : IntegrableOn (surfaceElement r) D volume :=
    hReg.continuous_elem.integrableOn_compact hK
  have hfrcont : ContinuousOn (fun p => f (r p)) D := by
    refine hfcont.comp hReg.continuous_r ?_
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hIcont : ContinuousOn (fun p => f (r p) * surfaceElement r p) D :=
    hfrcont.mul hReg.continuous_elem
  have hIint : IntegrableOn (fun p => f (r p) * surfaceElement r p) D volume :=
    hIcont.integrableOn_compact hK
  have hmJcont : ContinuousOn (fun p => m * surfaceElement r p) D :=
    continuousOn_const.mul hReg.continuous_elem
  have hmJint : IntegrableOn (fun p => m * surfaceElement r p) D volume :=
    hmJcont.integrableOn_compact hK
  have hMJcont : ContinuousOn (fun p => M * surfaceElement r p) D :=
    continuousOn_const.mul hReg.continuous_elem
  have hMJint : IntegrableOn (fun p => M * surfaceElement r p) D volume :=
    hMJcont.integrableOn_compact hK
  have hlower : (∫ p in D, m * surfaceElement r p) ≤ surfaceIntegral r D f := by
    refine setIntegral_mono_on hmJint hIint hDmeas ?_
    intro p hp
    have hle : m ≤ f (r p) := hmin ⟨p, hp, rfl⟩
    have hJ : 0 ≤ surfaceElement r p := surfaceElement_nonneg r p
    nlinarith
  have hupper : surfaceIntegral r D f ≤ (∫ p in D, M * surfaceElement r p) := by
    refine setIntegral_mono_on hIint hMJint hDmeas ?_
    intro p hp
    have hle : f (r p) ≤ M := hmax ⟨p, hp, rfl⟩
    have hJ : 0 ≤ surfaceElement r p := surfaceElement_nonneg r p
    nlinarith
  have hlower' : m * surfaceArea r D ≤ surfaceIntegral r D f := by
    have h := hlower
    rw [show (∫ p in D, m * surfaceElement r p) = m * surfaceArea r D by
      unfold surfaceArea
      rw [MeasureTheory.integral_const_mul]] at h
    exact h
  have hupper' : surfaceIntegral r D f ≤ M * surfaceArea r D := by
    have h := hupper
    rw [show (∫ p in D, M * surfaceElement r p) = M * surfaceArea r D by
      unfold surfaceArea
      rw [MeasureTheory.integral_const_mul]] at h
    exact h
  by_cases hA : surfaceArea r D = 0
  · refine ⟨pmin, hpminS, ?_⟩
    have hI0 : surfaceIntegral r D f = 0 := by
      rw [hA] at hlower' hupper'
      simp at hlower' hupper'
      linarith
    rw [hI0, hA]
    ring
  · have hAnonneg : 0 ≤ surfaceArea r D := by
      unfold surfaceArea
      refine setIntegral_nonneg hDmeas ?_
      intro p _
      exact surfaceElement_nonneg r p
    have hApos : 0 < surfaceArea r D := lt_of_le_of_ne hAnonneg (Ne.symm hA)
    have hm_le : m ≤ surfaceIntegral r D f / surfaceArea r D := by
      rw [le_div_iff₀ hApos]
      exact hlower'
    have hM_ge : surfaceIntegral r D f / surfaceArea r D ≤ M := by
      rw [div_le_iff₀ hApos]
      exact hupper'
    have havg_mem : surfaceIntegral r D f / surfaceArea r D ∈ Icc m M :=
      ⟨hm_le, hM_ge⟩
    have hiv := hSconn.isPreconnected.intermediate_value hpminS hpmaxS hfcont
    obtain ⟨p, hpS, hfp⟩ := hiv havg_mem
    refine ⟨p, hpS, ?_⟩
    rw [hfp]
    exact (div_mul_cancel₀ (surfaceIntegral r D f) hA).symm

end

end awesome_exams.ma102a.final.y2023_spring.p6
