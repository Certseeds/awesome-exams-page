module

public import awesome_exams.ma212.final.y2020_spring.p2_1.statement
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2020_spring.p2_1

public section

open MeasureTheory
open scoped ENNReal

private lemma card_event21 (ω : ℕ) :
    (Finset.univ.filter (fun p : sampleSpace21 ω =>
      (p.1.val < 2 ∧ p.2.val < ω + 1) ∨ (¬ p.1.val < 2 ∧ p.2.val < ω))).card =
      6 * ω + 2 := by
  let A : Finset (Fin 6) := Finset.univ.filter (fun i => i.val < 2)
  let C : Finset (Fin 6) := Finset.univ.filter (fun i => ¬ i.val < 2)
  let B : Finset (Fin (ω + 4)) := Finset.univ.filter (fun j => j.val < ω + 1)
  let D : Finset (Fin (ω + 4)) := Finset.univ.filter (fun j => j.val < ω)
  have hA : A = Finset.Iio (⟨2, by norm_num⟩ : Fin 6) := by
    ext i; simp [A, Finset.mem_Iio, Fin.lt_def]
  have hC : C = Finset.Ici (⟨2, by norm_num⟩ : Fin 6) := by
    ext i; simp [C, Finset.mem_Ici, Fin.le_def]; omega
  have hB : B = Finset.Iio (⟨ω + 1, by omega⟩ : Fin (ω + 4)) := by
    ext j; simp [B, Finset.mem_Iio, Fin.lt_def]
  have hD : D = Finset.Iio (⟨ω, by omega⟩ : Fin (ω + 4)) := by
    ext j; simp [D, Finset.mem_Iio, Fin.lt_def]
  have hcardA : A.card = 2 := by rw [hA, Fin.card_Iio]
  have hcardC : C.card = 4 := by rw [hC, Fin.card_Ici]; simp
  have hcardB : B.card = ω + 1 := by rw [hB, Fin.card_Iio]
  have hcardD : D.card = ω := by rw [hD, Fin.card_Iio]
  have hsplit : (Finset.univ.filter (fun p : sampleSpace21 ω =>
      (p.1.val < 2 ∧ p.2.val < ω + 1) ∨ (¬ p.1.val < 2 ∧ p.2.val < ω))) =
      A ×ˢ B ∪ C ×ˢ D := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, A, B, C, D]
  have hdisj : Disjoint (A ×ˢ B) (C ×ˢ D) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_product, A, C, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact hp2.1 hp1.1
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    hcardA, hcardB, hcardC, hcardD]
  ring

/-- 一般参数 $\omega$ 下的概率通式。 -/
theorem p2_1_general (ω : ℕ) :
    (uniformMeasure : Measure (sampleSpace21 ω)).real (event21 ω) =
      (3 * (ω : ℝ) + 1) / (3 * (ω : ℝ) + 12) := by
  let S : Finset (sampleSpace21 ω) := Finset.univ.filter (fun p =>
    (p.1.val < 2 ∧ p.2.val < ω + 1) ∨ (¬ p.1.val < 2 ∧ p.2.val < ω))
  have hE : event21 ω = (↑S : Set (sampleSpace21 ω)) := by
    ext p; simp [event21, S]
  have hcardS : S.card = 6 * ω + 2 := card_event21 ω
  unfold uniformMeasure
  rw [measureReal_ennreal_smul_apply]
  change (((Fintype.card (sampleSpace21 ω) : ℝ≥0∞)⁻¹).toReal) *
    (Measure.count.real (event21 ω)) = _
  rw [Measure.real, hE, Measure.count_apply_finset, hcardS]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_prod, Fintype.card_fin]
  have hpos : (6 * ((ω : ℝ) + 4)) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

theorem p2_1 : p2_1_stmt := by
  refine ⟨?_, p2_1_general⟩
  rw [p2_1_general 2]
  norm_num

end

end awesome_exams.ma212.final.y2020_spring.p2_1
