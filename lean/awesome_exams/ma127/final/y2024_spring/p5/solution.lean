module

public import awesome_exams.ma127.final.y2024_spring.p5.statement

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p5

open MeasureTheory

public section

private noncomputable def Phi5 (q : ℝ × ℝ) : ℝ × ℝ :=
  ((q.1 + q.2) / 2, (q.2 - q.1) / 2)

private noncomputable def DPhi5 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ))
      !![1/2, 1/2; -1/2, 1/2])

private lemma Phi5_eq_lin : Phi5 = ⇑DPhi5 := by
  funext q
  apply Prod.ext
  · simp [Phi5, DPhi5, Matrix.toLin_finTwoProd_toContinuousLinearMap]
    ring
  · simp [Phi5, DPhi5, Matrix.toLin_finTwoProd_toContinuousLinearMap]
    ring

private lemma hasFDerivAt_Phi5 (q : ℝ × ℝ) : HasFDerivAt Phi5 DPhi5 q := by
  rw [Phi5_eq_lin]
  exact ContinuousLinearMap.hasFDerivAt DPhi5

private lemma det_DPhi5 : DPhi5.det = 1 / 2 := by
  simp [DPhi5, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two]
  norm_num

private noncomputable def Rect5 : Set (ℝ × ℝ) :=
  Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc Real.pi (3 * Real.pi)

private def S5 : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | -Real.pi ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ Real.pi ∧
    Real.pi ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ 3 * Real.pi}

private noncomputable def G5 (q : ℝ × ℝ) : ℝ :=
  (q.1 - q.2) ^ 2 * (Real.sin (q.1 + q.2)) ^ 2

private lemma Phi5_image : Phi5 '' Rect5 = S5 := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hq1 : (Phi5 p).1 - (Phi5 p).2 = p.1 := by dsimp [Phi5]; ring
    have hq2 : (Phi5 p).1 + (Phi5 p).2 = p.2 := by dsimp [Phi5]; ring
    simp only [S5, Set.mem_ofPred_eq]
    rw [hq1, hq2]
    exact ⟨h1, h2, h3, h4⟩
  · intro hq
    refine ⟨(q.1 - q.2, q.1 + q.2), ?_, ?_⟩
    · rcases hq with ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · dsimp [Phi5]
      ext <;> ring

private lemma Phi5_injOn : Set.InjOn Phi5 Rect5 := by
  intro p hp p' hp' h
  simp only [Phi5, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2⟩
  ext <;> linarith

private lemma Rect5_measurable : MeasurableSet Rect5 :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma region5_eq :
    region5 = {p : P2 | -Real.pi ≤ p 0 - p 1 ∧ p 0 - p 1 ≤ Real.pi ∧
      Real.pi ≤ p 0 + p 1 ∧ p 0 + p 1 ≤ 3 * Real.pi} := by
  let V : Set P2 :=
    {![Real.pi, 0], ![2 * Real.pi, Real.pi], ![Real.pi, 2 * Real.pi], ![0, Real.pi]}
  let T : Set P2 :=
    {p : P2 | -Real.pi ≤ p 0 - p 1 ∧ p 0 - p 1 ≤ Real.pi ∧
      Real.pi ≤ p 0 + p 1 ∧ p 0 + p 1 ≤ 3 * Real.pi}
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsub1 : region5 ⊆ T := by
    refine convexHull_min ?_ ?_
    · intro v hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        · simp only [T, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro x hx y hy a b ha hb hab
      rcases hx with ⟨hx1, hx2, hx3, hx4⟩
      rcases hy with ⟨hy1, hy2, hy3, hy4⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith
  have hsub2 : T ⊆ region5 := by
    intro p hp
    rcases hp with ⟨h1, h2, h3, h4⟩
    let s : ℝ := (p 0 + p 1 - Real.pi) / (2 * Real.pi)
    let t : ℝ := (p 1 - p 0 + Real.pi) / (2 * Real.pi)
    have h2pi : 0 < 2 * Real.pi := by linarith
    have hs0 : 0 ≤ s := div_nonneg (by linarith) h2pi.le
    have hs1 : s ≤ 1 := (div_le_one h2pi).mpr (by linarith)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) h2pi.le
    have ht1 : t ≤ 1 := (div_le_one h2pi).mpr (by linarith)
    have hconv : Convex ℝ region5 := convex_convexHull ℝ V
    have hv0 : (![Real.pi, 0] : P2) ∈ region5 :=
      subset_convexHull ℝ V (by simp [V])
    have hv1 : (![2 * Real.pi, Real.pi] : P2) ∈ region5 :=
      subset_convexHull ℝ V (by simp [V])
    have hv2 : (![Real.pi, 2 * Real.pi] : P2) ∈ region5 :=
      subset_convexHull ℝ V (by simp [V])
    have hv3 : (![0, Real.pi] : P2) ∈ region5 :=
      subset_convexHull ℝ V (by simp [V])
    have hw0 : (1 - s) • (![Real.pi, 0] : P2) + s • (![2 * Real.pi, Real.pi] : P2) ∈ region5 :=
      hconv hv0 hv1 (by linarith) hs0 (by ring)
    have hw1 : (1 - s) • (![0, Real.pi] : P2) + s • (![Real.pi, 2 * Real.pi] : P2) ∈ region5 :=
      hconv hv3 hv2 (by linarith) hs0 (by ring)
    have hmem :
        (1 - t) • ((1 - s) • (![Real.pi, 0] : P2) + s • (![2 * Real.pi, Real.pi] : P2)) +
          t • ((1 - s) • (![0, Real.pi] : P2) + s • (![Real.pi, 2 * Real.pi] : P2)) ∈ region5 :=
      hconv hw0 hw1 (by linarith) ht0 (by ring)
    have hp_eq :
        (1 - t) • ((1 - s) • (![Real.pi, 0] : P2) + s • (![2 * Real.pi, Real.pi] : P2)) +
          t • ((1 - s) • (![0, Real.pi] : P2) + s • (![Real.pi, 2 * Real.pi] : P2)) = p := by
      funext i
      fin_cases i
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
          Matrix.cons_val_zero, s, t]
        field_simp [Real.pi_ne_zero]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_zero, s, t]
        field_simp [Real.pi_ne_zero]
        ring
    rwa [hp_eq] at hmem
  exact Set.Subset.antisymm hsub1 hsub2

private lemma preimage_region5 :
    region5 = (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹' S5 := by
  rw [region5_eq]
  ext p
  simp only [S5, Set.mem_preimage, Set.mem_ofPred_eq,
    MeasurableEquiv.finTwoArrow_apply]

private lemma integral5_eq_S5 :
    integral5 = ∫ q in S5, G5 q := by
  unfold integral5
  have hfun : (fun p : P2 => (p 0 - p 1) ^ 2 * (Real.sin (p 0 + p 1)) ^ 2) =
      fun p : P2 => G5 (MeasurableEquiv.finTwoArrow p) := by
    funext p
    simp [G5, MeasurableEquiv.finTwoArrow_apply]
  rw [hfun]
  have h := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding G5 S5
  rw [← preimage_region5] at h
  exact h

private lemma jacobian_step :
    ∫ q in S5, G5 q = ∫ p in Rect5, |DPhi5.det| • G5 (Phi5 p) := by
  have hderiv : ∀ p ∈ Rect5, HasFDerivWithinAt Phi5 DPhi5 Rect5 p := by
    intro p _
    exact (hasFDerivAt_Phi5 p).hasFDerivWithinAt
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure (ℝ × ℝ))) (s := Rect5)
    (f := Phi5) (f' := fun _ => DPhi5) Rect5_measurable hderiv Phi5_injOn G5
  rw [Phi5_image] at hJ
  exact hJ

private lemma rect_integral_eq :
    (∫ p in Rect5, |DPhi5.det| • G5 (Phi5 p)) = Real.pi ^ 4 / 3 := by
  have hsimp :
      (∫ p in Rect5, |DPhi5.det| • G5 (Phi5 p)) =
        ∫ p in Rect5, ((1 / 2 : ℝ) * p.1 ^ 2) * (Real.sin p.2) ^ 2 := by
    apply setIntegral_congr_fun Rect5_measurable
    intro p hp
    rw [det_DPhi5]
    have hsub : (Phi5 p).1 - (Phi5 p).2 = p.1 := by dsimp [Phi5]; ring
    have hadd : (Phi5 p).1 + (Phi5 p).2 = p.2 := by dsimp [Phi5]; ring
    simp only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul, G5]
    rw [hsub, hadd]
    ring
  rw [hsimp]
  have hprod :
      (∫ p in Rect5, ((1 / 2 : ℝ) * p.1 ^ 2) * (Real.sin p.2) ^ 2) =
        (∫ x in Set.Icc (-Real.pi) Real.pi, (1 / 2 : ℝ) * x ^ 2) *
          ∫ x in Set.Icc Real.pi (3 * Real.pi), (Real.sin x) ^ 2 := by
    change (∫ p in Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc Real.pi (3 * Real.pi),
      ((1 / 2 : ℝ) * p.1 ^ 2) * (Real.sin p.2) ^ 2 ∂
        ((volume : Measure ℝ).prod (volume : Measure ℝ))) = _
    rw [setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun x : ℝ => (1 / 2 : ℝ) * x ^ 2)
      (g := fun y : ℝ => (Real.sin y) ^ 2)
      (s := Set.Icc (-Real.pi) Real.pi)
      (t := Set.Icc Real.pi (3 * Real.pi))]
  rw [hprod]
  have hU : ∫ x in Set.Icc (-Real.pi) Real.pi, (1 / 2 : ℝ) * x ^ 2 =
      Real.pi ^ 3 / 3 := by
    have hle : (-Real.pi) ≤ Real.pi := by linarith [Real.pi_pos]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have hV : ∫ x in Set.Icc Real.pi (3 * Real.pi), (Real.sin x) ^ 2 = Real.pi := by
    have hle : Real.pi ≤ 3 * Real.pi := by linarith [Real.pi_pos]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle]
    rw [integral_sin_sq]
    have hsin3 : Real.sin (3 * Real.pi) = 0 := by
      simpa using Real.sin_nat_mul_pi 3
    have hcos3 : Real.cos (3 * Real.pi) = -1 := by
      have h := Real.cos_nat_mul_pi 3
      norm_num at h
      exact h
    rw [hsin3, hcos3, Real.sin_pi, Real.cos_pi]
    norm_num
    ring
  rw [hU, hV]
  ring

theorem p5 : p5_stmt := by
  unfold p5_stmt
  calc integral5 = ∫ q in S5, G5 q := integral5_eq_S5
    _ = ∫ p in Rect5, |DPhi5.det| • G5 (Phi5 p) := jacobian_step
    _ = Real.pi ^ 4 / 3 := rect_integral_eq

end

end awesome_exams.ma127.final.y2024_spring.p5
