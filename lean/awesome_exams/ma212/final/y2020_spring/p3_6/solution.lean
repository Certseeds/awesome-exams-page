module

public import awesome_exams.ma212.final.y2020_spring.p3_6.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2020_spring.p3_6

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma sampleMean36_dataA : sampleMean36 5 dataA36 = 15 := by
  unfold sampleMean36 dataA36
  simp only [Fin.sum_univ_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]

private lemma sampleVariance36_dataA : sampleVariance36 5 dataA36 = 29 / 200 := by
  unfold sampleVariance36 sampleMean36 dataA36
  simp only [Fin.sum_univ_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]

private lemma sampleMean36_dataB : sampleMean36 6 dataB36 = 451 / 30 := by
  unfold sampleMean36 dataB36
  simp only [Fin.sum_univ_six]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]

private lemma sampleVariance36_dataB : sampleVariance36 6 dataB36 = 17 / 750 := by
  unfold sampleVariance36 sampleMean36 dataB36
  simp only [Fin.sum_univ_six]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]

private lemma fStatObserved36_eq : fStatObserved36 = 435 / 68 := by
  unfold fStatObserved36
  rw [sampleVariance36_dataA, sampleVariance36_dataB]
  norm_num

private lemma sampleVariance36_nonneg {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) :
    0 ≤ sampleVariance36 n x := by
  unfold sampleVariance36 sampleMean36
  have hsum : 0 ≤ ∑ i : Fin n, (x i - (1 / (n : ℝ)) * ∑ j : Fin n, x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnR : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  exact mul_nonneg (by positivity) hsum

private lemma measurable_fPivotRatio36 (σ1sq σ2sq : ℝ) :
    Measurable (fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) =>
      fPivotRatio36 σ1sq σ2sq p) := by
  unfold fPivotRatio36 sampleVariance36 sampleMean36
  fun_prop

private lemma rejectPrecisionNull36_of_approx {q_F : ℝ}
    (happrox : |q_F - 519 / 100| ≤ 1 / 100) :
    rejectPrecisionNull36 q_F fStatObserved36 := by
  unfold rejectPrecisionNull36
  rw [fStatObserved36_eq]
  have hle : q_F ≤ 520 / 100 := by
    have := abs_le.mp happrox
    linarith [this.2]
  have hlt : (520 / 100 : ℝ) < 435 / 68 := by norm_num
  linarith

private lemma rejectPrecisionNull_prob_le {μ1 μ2 σ1sq σ2sq q_F : ℝ}
    (hσ1 : 0 < σ1sq) (hσ2 : 0 < σ2sq)
    (hLaw : FPivotHasLaw36 μ1 μ2 σ1sq σ2sq)
    (hH0 : H0VarianceRatio36 σ1sq σ2sq)
    (hq : IsQuantile (fMeasure36 4 5) (19 / 20) q_F)
    (happrox : |q_F - 519 / 100| ≤ 1 / 100) :
    (twoSample36 μ1 μ2 σ1sq σ2sq).real
      {p : (Fin 5 → ℝ) × (Fin 6 → ℝ) |
        rejectPrecisionNull36 q_F (sampleVarianceRatio36 p)} ≤ 1 / 20 := by
  let P : Measure ((Fin 5 → ℝ) × (Fin 6 → ℝ)) :=
    twoSample36 μ1 μ2 σ1sq σ2sq
  haveI hP : IsProbabilityMeasure P := by
    dsimp [P, twoSample36, normalSample36]
    infer_instance
  have hprobF : IsProbabilityMeasure (fMeasure36 4 5) := by
    rw [← hLaw]
    infer_instance
  have hqpos : 0 < q_F := by
    have := abs_le.mp happrox
    linarith [this.1]
  let R : Set ((Fin 5 → ℝ) × (Fin 6 → ℝ)) :=
    {p | rejectPrecisionNull36 q_F (sampleVarianceRatio36 p)}
  let S : Set ((Fin 5 → ℝ) × (Fin 6 → ℝ)) :=
    {p | q_F < fPivotRatio36 σ1sq σ2sq p}
  have hsubset : R ⊆ S := by
    intro p hp
    dsimp [R, S] at hp ⊢
    unfold rejectPrecisionNull36 sampleVarianceRatio36 at hp
    by_cases hB : sampleVariance36 6 p.2 = 0
    · rw [hB, div_zero] at hp
      linarith
    · have hBnonneg : 0 ≤ sampleVariance36 6 p.2 :=
        sampleVariance36_nonneg (by norm_num : 1 < 6) p.2
      have hBpos : 0 < sampleVariance36 6 p.2 :=
        lt_of_le_of_ne hBnonneg (Ne.symm hB)
      have hAnonneg : 0 ≤ sampleVariance36 5 p.1 :=
        sampleVariance36_nonneg (by norm_num : 1 < 5) p.1
      have hc : 1 ≤ σ2sq / σ1sq := by
        have hH0' : σ1sq ≤ σ2sq := hH0
        rw [le_div_iff₀ hσ1]
        linarith [hH0']
      have heq : (sampleVariance36 5 p.1 / σ1sq) /
          (sampleVariance36 6 p.2 / σ2sq) =
          (sampleVariance36 5 p.1 / sampleVariance36 6 p.2) *
            (σ2sq / σ1sq) := by
        field_simp [hσ1.ne', hσ2.ne', hBpos.ne']
      have hr_nonneg : 0 ≤
          sampleVariance36 5 p.1 / sampleVariance36 6 p.2 :=
        div_nonneg hAnonneg hBpos.le
      have hratio_le : sampleVariance36 5 p.1 / sampleVariance36 6 p.2 ≤
          (sampleVariance36 5 p.1 / sampleVariance36 6 p.2) *
            (σ2sq / σ1sq) := by
        calc
          sampleVariance36 5 p.1 / sampleVariance36 6 p.2 =
              (sampleVariance36 5 p.1 / sampleVariance36 6 p.2) * 1 := by ring
          _ ≤ (sampleVariance36 5 p.1 / sampleVariance36 6 p.2) *
              (σ2sq / σ1sq) := mul_le_mul_of_nonneg_left hc hr_nonneg
      unfold fPivotRatio36
      rw [heq]
      linarith
  have hmono : P.real R ≤ P.real S :=
    measureReal_mono (μ := P) hsubset (measure_ne_top _ _)
  have hSmeasure : P.real S = 1 / 20 := by
    have hmeas : Measurable (fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) =>
        fPivotRatio36 σ1sq σ2sq p) :=
      measurable_fPivotRatio36 σ1sq σ2sq
    have hmap : P.real S =
        (P.map (fPivotRatio36 σ1sq σ2sq)).real (Set.Ioi q_F) := by
      rw [map_measureReal_apply hmeas measurableSet_Ioi]
      rfl
    rw [hmap]
    have hLawP : P.map (fPivotRatio36 σ1sq σ2sq) = fMeasure36 4 5 := hLaw
    rw [hLawP]
    haveI := hprobF
    have hcomp : Set.Ioi q_F = (Set.Iic q_F)ᶜ := by ext y; simp
    rw [hcomp, measureReal_compl measurableSet_Iic, probReal_univ, hq.1]
    norm_num
  exact hmono.trans (le_of_eq hSmeasure)

theorem p3_6 : p3_6_stmt := by
  refine ⟨sampleVariance36_dataA, sampleVariance36_dataB, fStatObserved36_eq, ?_⟩
  intro q_F hq happrox
  refine ⟨rejectPrecisionNull36_of_approx happrox, ?_⟩
  intro μ1 μ2 σ1sq σ2sq hσ1 hσ2 hLaw hH0
  exact rejectPrecisionNull_prob_le hσ1 hσ2 hLaw hH0 hq happrox

end

end awesome_exams.ma212.final.y2020_spring.p3_6
