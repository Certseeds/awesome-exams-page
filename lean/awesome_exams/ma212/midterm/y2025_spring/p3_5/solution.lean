module

public import awesome_exams.ma212.midterm.y2025_spring.p3_5.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_5

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

private lemma pair_real_fixed (lam1 lam2 : ℝ≥0) (k j : ℕ) :
    (poissonPair35 lam1 lam2).real {p : ℕ × ℕ | p.1 = k ∧ p.2 = j} =
      jointPMF35 lam1 lam2 k j := by
  have hset : {p : ℕ × ℕ | p.1 = k ∧ p.2 = j} =
      ({k} : Set ℕ) ×ˢ ({j} : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
  rw [hset]
  unfold poissonPair35
  rw [measureReal_prod_prod, ProbabilityTheory.poissonMeasure_real_singleton,
    ProbabilityTheory.poissonMeasure_real_singleton]
  unfold jointPMF35
  have hkfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hjfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hexp : Real.exp (-((lam1 : ℝ) + (lam2 : ℝ))) =
      Real.exp (-(lam1 : ℝ)) * Real.exp (-(lam2 : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  field_simp [hkfac, hjfac]

private lemma pair_sum_real (lam1 lam2 : ℝ≥0) (n : ℕ) :
    (poissonPair35 lam1 lam2).real {p : ℕ × ℕ | p.1 + p.2 = n} =
      Real.exp (-((lam1 : ℝ) + (lam2 : ℝ))) * ((lam1 : ℝ) + (lam2 : ℝ)) ^ n /
        (n.factorial : ℝ) := by
  have hX : HasLaw (fun p : ℕ × ℕ => p.1) (ProbabilityTheory.poissonMeasure lam1)
      (poissonPair35 lam1 lam2) := by
    refine ⟨by fun_prop, ?_⟩
    unfold poissonPair35
    rw [Measure.map_fst_prod, measure_univ]
    exact one_smul _ _
  have hY : HasLaw (fun p : ℕ × ℕ => p.2) (ProbabilityTheory.poissonMeasure lam2)
      (poissonPair35 lam1 lam2) := by
    refine ⟨by fun_prop, ?_⟩
    unfold poissonPair35
    rw [Measure.map_snd_prod, measure_univ]
    exact one_smul _ _
  have hIndep : IndepFun (fun p : ℕ × ℕ => p.1) (fun p : ℕ × ℕ => p.2)
      (poissonPair35 lam1 lam2) := by
    unfold poissonPair35
    simpa using indepFun_prod (μ := ProbabilityTheory.poissonMeasure lam1)
      (ν := ProbabilityTheory.poissonMeasure lam2) measurable_id measurable_id
  have hsum := hIndep.hasLaw_add_poissonMeasure hX hY
  have h := hsum.measureReal_eq (p := fun x : ℕ => x = n) (measurableSet_singleton n)
  have hsing := ProbabilityTheory.poissonMeasure_real_singleton (lam1 + lam2) n
  calc
    (poissonPair35 lam1 lam2).real {p : ℕ × ℕ | p.1 + p.2 = n}
        = (ProbabilityTheory.poissonMeasure (lam1 + lam2)).real {n} := h
    _ = Real.exp (-((lam1 + lam2 : ℝ≥0) : ℝ)) * ((lam1 + lam2 : ℝ≥0) : ℝ) ^ n /
          (n.factorial : ℝ) := hsing
    _ = Real.exp (-((lam1 : ℝ) + (lam2 : ℝ))) * ((lam1 : ℝ) + (lam2 : ℝ)) ^ n /
          (n.factorial : ℝ) := by
        push_cast
        ring

private lemma num_real (lam1 lam2 : ℝ≥0) (n k : ℕ) (hkn : k ≤ n) :
    (poissonPair35 lam1 lam2).real {p : ℕ × ℕ | p.1 = k ∧ p.1 + p.2 = n} =
      jointPMF35 lam1 lam2 k (n - k) := by
  have hset : {p : ℕ × ℕ | p.1 = k ∧ p.1 + p.2 = n} =
      {p : ℕ × ℕ | p.1 = k ∧ p.2 = n - k} := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
  rw [hset]
  exact pair_real_fixed lam1 lam2 k (n - k)

theorem p3_5_1 : p3_5_1_stmt := by
  intro lam1 lam2 k j
  exact pair_real_fixed lam1 lam2 k j

theorem p3_5_2 : p3_5_2_stmt := by
  intro lam1 lam2 n k hpos hkn
  unfold condProb35
  rw [num_real lam1 lam2 n k hkn, pair_sum_real lam1 lam2 n]
  unfold condPMF35 jointPMF35
  have hsumpos : 0 < (lam1 : ℝ) + (lam2 : ℝ) := hpos
  have hexpne : Real.exp (-((lam1 : ℝ) + (lam2 : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
  have hsumne : (lam1 : ℝ) + (lam2 : ℝ) ≠ 0 := ne_of_gt hsumpos
  have hkfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hnkfac : ((n - k).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n - k)
  have hchoose : ((n.choose k : ℕ) : ℝ) * (k.factorial : ℝ) *
      ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [← hchoose]
  rw [div_pow, div_pow]
  field_simp [hexpne, hsumne, hkfac, hnkfac]
  have hpow : ((lam1 : ℝ) + (lam2 : ℝ)) ^ k *
      ((lam1 : ℝ) + (lam2 : ℝ)) ^ (n - k) = ((lam1 : ℝ) + (lam2 : ℝ)) ^ n := by
    rw [← pow_add, show k + (n - k) = n by omega]
  calc
    (lam1 : ℝ) ^ k * (lam2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) *
        ((lam1 : ℝ) + (lam2 : ℝ)) ^ k * ((lam1 : ℝ) + (lam2 : ℝ)) ^ (n - k)
        = (lam1 : ℝ) ^ k * (lam2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) *
            (((lam1 : ℝ) + (lam2 : ℝ)) ^ k * ((lam1 : ℝ) + (lam2 : ℝ)) ^ (n - k)) := by
          ring
    _ = (lam1 : ℝ) ^ k * (lam2 : ℝ) ^ (n - k) *
          ((lam1 : ℝ) + (lam2 : ℝ)) ^ n * ((n.choose k : ℕ) : ℝ) := by
          rw [hpow]
          ring

theorem p3_5 : p3_5_stmt := ⟨p3_5_1, p3_5_2⟩

end

end awesome_exams.ma212.midterm.y2025_spring.p3_5
