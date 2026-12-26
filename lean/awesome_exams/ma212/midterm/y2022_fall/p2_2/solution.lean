module

public import awesome_exams.ma212.midterm.y2022_fall.p2_2.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_2

open MeasureTheory
open scoped Classical ENNReal

@[expose] public section

private lemma uniformOfFinset_prob {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset α) (hs : s.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  rw [isProbabilityMeasure_iff, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  have hne : (s.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hs
  have htop : (s.card : ℝ≥0∞) ≠ ∞ := by simp
  rw [ENNReal.div_eq_inv_mul, ENNReal.inv_mul_cancel hne htop]

private def noWhiteEquiv (n : ℕ) :
    {f : Fin 3 → Fin (n + 3) // ¬ hasWhite22 n f} ≃ (Fin 3 → Fin n) where
  toFun f i := ⟨(f.1 i : ℕ) - 3, by
    have hnot : ¬ ((f.1 i : ℕ) < 3) := by
      intro hlt
      exact f.2 ⟨i, hlt⟩
    have hlt : (f.1 i : ℕ) < n + 3 := (f.1 i).isLt
    omega⟩
  invFun g := ⟨fun i => ⟨(g i : ℕ) + 3, by
      have hlt : (g i : ℕ) < n := (g i).isLt
      omega⟩, by
    intro h
    rcases h with ⟨i, hi⟩
    simp only at hi
    omega⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hnot : ¬ ((f.1 i : ℕ) < 3) := by
      intro hlt
      exact f.2 ⟨i, hlt⟩
    have hlt : (f.1 i : ℕ) < n + 3 := (f.1 i).isLt
    simp only
    omega
  right_inv g := by
    funext i
    apply Fin.ext
    have hlt : (g i : ℕ) < n := (g i).isLt
    simp only
    omega

private lemma total_card (n : ℕ) :
    (Finset.univ : Finset (Fin 3 → Fin (n + 3))).card = (n + 3) ^ 3 := by
  rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin]

private lemma noWhite_card (n : ℕ) :
    Fintype.card {f : Fin 3 → Fin (n + 3) // ¬ hasWhite22 n f} = n ^ 3 := by
  rw [Fintype.card_congr (noWhiteEquiv n), Fintype.card_pi_const, Fintype.card_fin]

private lemma filter_noWhite_card (n : ℕ) :
    (Finset.univ.filter (fun f : Fin 3 → Fin (n + 3) => ¬ hasWhite22 n f)).card = n ^ 3 := by
  classical
  rw [← Fintype.card_subtype (fun f : Fin 3 → Fin (n + 3) => ¬ hasWhite22 n f)]
  exact noWhite_card n

private lemma filter_hasWhite_card (n : ℕ) :
    (Finset.univ.filter (fun f : Fin 3 → Fin (n + 3) => hasWhite22 n f)).card =
      (n + 3) ^ 3 - n ^ 3 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 3 → Fin (n + 3))))
    (p := fun f => hasWhite22 n f)
  rw [filter_noWhite_card n, total_card n] at h
  omega

private lemma draws22_prob (n : ℕ) : IsProbabilityMeasure (draws22 n) := by
  unfold draws22
  exact uniformOfFinset_prob _ Finset.univ_nonempty

private lemma draws22_hasWhite_prob (n : ℕ) :
    (draws22 n).real {f : Fin 3 → Fin (n + 3) | hasWhite22 n f} =
      1 - ((n : ℝ) / ((n : ℝ) + 3)) ^ 3 := by
  classical
  unfold draws22
  rw [measureReal_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_ofPred_eq]
  rw [filter_hasWhite_card n, total_card n]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  have hle : n ^ 3 ≤ (n + 3) ^ 3 := Nat.pow_le_pow_left (Nat.le_add_right n 3) 3
  have hden : ((n : ℝ) + 3) ^ 3 ≠ 0 := by positivity
  rw [Nat.cast_sub hle]
  push_cast
  field_simp [hden]

private lemma prob_eq_iff (n : ℕ) :
    (1 - ((n : ℝ) / ((n : ℝ) + 3)) ^ 3 = 19 / 27) ↔ n = 6 := by
  have hden : (n : ℝ) + 3 ≠ 0 := by positivity
  have hPpos : 0 < 19 * (n : ℝ) ^ 2 + 42 * (n : ℝ) + 36 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [sq_nonneg (n : ℝ)]
  have hkey : (1 - ((n : ℝ) / ((n : ℝ) + 3)) ^ 3 = 19 / 27) ↔
      (n : ℝ) = 6 := by
    constructor
    · intro h
      field_simp [hden] at h
      have hpoly : -19 * (n : ℝ) ^ 3 + 72 * (n : ℝ) ^ 2 + 216 * (n : ℝ) + 216 = 0 := by
        linarith [h]
      have hfac : (-19 * (n : ℝ) ^ 3 + 72 * (n : ℝ) ^ 2 + 216 * (n : ℝ) + 216) =
          (6 - (n : ℝ)) * (19 * (n : ℝ) ^ 2 + 42 * (n : ℝ) + 36) := by ring
      rw [hfac] at hpoly
      rcases mul_eq_zero.mp hpoly with h1 | h1
      · linarith
      · exact absurd h1 (ne_of_gt hPpos)
    · intro h
      rw [h]
      norm_num
  constructor
  · intro h
    exact_mod_cast hkey.mp h
  · intro h
    exact hkey.mpr (by exact_mod_cast h)

theorem p2_2 : p2_2_stmt := by
  intro n
  have hprob := draws22_prob n
  have hevent := draws22_hasWhite_prob n
  refine ⟨hprob, hevent, ?_⟩
  rw [hevent]
  exact prob_eq_iff n

end

end awesome_exams.ma212.midterm.y2022_fall.p2_2
