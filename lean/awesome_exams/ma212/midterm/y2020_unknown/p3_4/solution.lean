module

public import awesome_exams.ma212.midterm.y2020_unknown.p3_4.statement
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Separation.CompletelyRegular

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_4

open MeasureTheory ProbabilityTheory
open scoped NNReal MeasureTheory

@[expose] public section

private lemma poissonPair34_real_sum_eq (lam1 lam2 : ℝ≥0) (n : ℕ) :
    (poissonPair34 lam1 lam2).real {p : ℕ × ℕ | p.1 + p.2 = n} =
      Real.exp (-((lam1 : ℝ) + (lam2 : ℝ))) * ((lam1 : ℝ) + (lam2 : ℝ)) ^ n /
        (n.factorial : ℝ) := by
  have hmeas : Measurable (fun p : ℕ × ℕ => p.1 + p.2) := measurable_fst.add measurable_snd
  have hconv : (poissonPair34 lam1 lam2).map (fun p : ℕ × ℕ => p.1 + p.2) =
      poissonMeasure (lam1 + lam2) := by
    unfold poissonPair34
    rw [← poissonMeasure_conv_poissonMeasure lam1 lam2]
    rfl
  have hset : {p : ℕ × ℕ | p.1 + p.2 = n} = (fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' {n} := rfl
  rw [hset, ← map_measureReal_apply hmeas (measurableSet_singleton n), hconv]
  rw [poissonMeasure_real_singleton]
  norm_num

private lemma cond_ratio (A B : ℝ) (hS : 0 < A + B) (n k : ℕ) (hkn : k ≤ n) :
    (Real.exp (-(A + B)) * A ^ k * B ^ (n - k) /
        ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) /
      (Real.exp (-(A + B)) * (A + B) ^ n / (n.factorial : ℝ)) =
      (n.choose k : ℝ) * (A / (A + B)) ^ k * (B / (A + B)) ^ (n - k) := by
  have hSne : A + B ≠ 0 := ne_of_gt hS
  have hexp : Real.exp (-(A + B)) ≠ 0 := (Real.exp_pos _).ne'
  have hkfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hqfac : ((n - k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - k)
  have hnfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfac : (k.factorial : ℝ) * ((n - k).factorial : ℝ) * (n.choose k : ℝ) =
      (n.factorial : ℝ) := by
    rw [← hchoose]
    ring
  have hpow : (A + B) ^ k * (A + B) ^ (n - k) = (A + B) ^ n := by
    rw [← pow_add]
    congr 1
    omega
  rw [div_pow, div_pow]
  field_simp [hSne, hexp, hkfac, hqfac, hnfac]
  rw [show A ^ k * B ^ (n - k) * (n.factorial : ℝ) * (A + B) ^ k *
      (A + B) ^ (n - k) =
      A ^ k * B ^ (n - k) * (n.factorial : ℝ) *
        ((A + B) ^ k * (A + B) ^ (n - k)) from by ring]
  rw [hpow]
  rw [show A ^ k * B ^ (n - k) * (n.factorial : ℝ) * (A + B) ^ n =
      A ^ k * B ^ (n - k) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ) *
        (n.choose k : ℝ)) * (A + B) ^ n from by rw [hfac]]
  ring

theorem p3_4_1 : p3_4_1_stmt := by
  intro lam1 lam2 k j
  have hset : {p : ℕ × ℕ | p.1 = k ∧ p.2 = j} = ({k} ×ˢ {j} : Set (ℕ × ℕ)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
  rw [hset]
  unfold poissonPair34
  rw [measureReal_prod_prod]
  unfold jointPMF34
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  have hexp : Real.exp (-(lam1 : ℝ)) * Real.exp (-(lam2 : ℝ)) =
      Real.exp (-((lam1 : ℝ) + (lam2 : ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hexp]
  field_simp

theorem p3_4_2 : p3_4_2_stmt := by
  intro lam1 lam2 n k hlam hkn
  have hnum : (poissonPair34 lam1 lam2).real
      {p : ℕ × ℕ | p.1 = k ∧ p.1 + p.2 = n} =
      jointPMF34 lam1 lam2 k (n - k) := by
    have hset : {p : ℕ × ℕ | p.1 = k ∧ p.1 + p.2 = n} =
        {p : ℕ × ℕ | p.1 = k ∧ p.2 = n - k} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
    rw [hset]
    exact p3_4_1 lam1 lam2 k (n - k)
  have hden := poissonPair34_real_sum_eq lam1 lam2 n
  unfold condProb34 condPMF34
  rw [hnum, hden]
  unfold jointPMF34
  exact cond_ratio (lam1 : ℝ) (lam2 : ℝ) hlam n k hkn

theorem p3_4 : p3_4_stmt := ⟨p3_4_1, p3_4_2⟩

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_4
