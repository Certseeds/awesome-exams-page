module

public import awesome_exams.ma212.midterm.y2021_spring.p3_3.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_3

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

@[expose] public section

private lemma shifted_term_eq (lam : ℝ≥0) (p : I) (k m : ℕ) :
    Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ (m + k) / ((m + k).factorial : ℝ) *
      ((Nat.choose (m + k) k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m + k - k)) =
    (Real.exp (-(lam : ℝ)) * ((lam : ℝ) * (p : ℝ)) ^ k / (k.factorial : ℝ)) *
      (((lam : ℝ) * (1 - (p : ℝ))) ^ m / (m.factorial : ℝ)) := by
  have hsub : m + k - k = m := by omega
  rw [hsub]
  have hcomb_nat : (m + k).choose k * k.factorial * m.factorial = (m + k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m + k)
    rwa [hsub] at h
  have hcomb : ((m + k).factorial : ℝ) =
      ((m + k).choose k : ℝ) * (k.factorial : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast hcomb_nat.symm
  have hchoose : ((m + k).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ m + k)).ne'
  have hkfac : (k.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  have hmfac : (m.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  rw [hcomb, pow_add]
  field_simp [hchoose, hkfac, hmfac]
  simp_rw [mul_pow]
  ring

private lemma thinned_tsum_eq (lam : ℝ≥0) (p : I) (k : ℕ) :
    (∑' n : ℕ, Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ) *
      ((Nat.choose n k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k))) =
    Real.exp (-(rate33 lam p)) * (rate33 lam p) ^ k / (k.factorial : ℝ) := by
  let c : ℝ := (lam : ℝ) * (1 - (p : ℝ))
  let C : ℝ := Real.exp (-(lam : ℝ)) * ((lam : ℝ) * (p : ℝ)) ^ k / (k.factorial : ℝ)
  let f : ℕ → ℝ := fun n =>
    Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ) *
      ((Nat.choose n k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k))
  have hExp : HasSum (fun m : ℕ => c ^ m / (m.factorial : ℝ)) (Real.exp c) := by
    have h := NormedSpace.expSeries_div_hasSum_exp c
    rwa [← Real.exp_eq_exp_ℝ] at h
  have hpoint : ∀ m : ℕ, f (m + k) = C * (c ^ m / (m.factorial : ℝ)) := by
    intro m
    dsimp [f, C, c]
    exact shifted_term_eq lam p k m
  have hShift : HasSum (fun n : ℕ => f (n + k)) (C * Real.exp c) := by
    have h := HasSum.mul_left C hExp
    have hfun : (fun n : ℕ => f (n + k)) =
        fun n : ℕ => C * (c ^ n / (n.factorial : ℝ)) := by
      funext m
      exact hpoint m
    rwa [hfun]
  have hfin : (∑ i ∈ Finset.range k, f i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    dsimp [f]
    rw [Nat.choose_eq_zero_of_lt hik]
    simp
  have hsumf : HasSum f (C * Real.exp c) := by
    have h := (hasSum_nat_add_iff k).mp hShift
    simpa [hfin] using h
  have hCexp : C * Real.exp c =
      Real.exp (-(rate33 lam p)) * (rate33 lam p) ^ k / (k.factorial : ℝ) := by
    dsimp [C, c]
    calc
      Real.exp (-(lam : ℝ)) * ((lam : ℝ) * (p : ℝ)) ^ k / (k.factorial : ℝ) *
          Real.exp ((lam : ℝ) * (1 - (p : ℝ)))
          = (Real.exp (-(lam : ℝ)) * Real.exp ((lam : ℝ) * (1 - (p : ℝ)))) *
              (((lam : ℝ) * (p : ℝ)) ^ k / (k.factorial : ℝ)) := by ring
      _ = Real.exp (-(lam : ℝ) + (lam : ℝ) * (1 - (p : ℝ))) *
              (((lam : ℝ) * (p : ℝ)) ^ k / (k.factorial : ℝ)) := by
            rw [← Real.exp_add]
      _ = Real.exp (-(rate33 lam p)) * (rate33 lam p) ^ k / (k.factorial : ℝ) := by
            have harg : -(lam : ℝ) + (lam : ℝ) * (1 - (p : ℝ)) =
                -((lam : ℝ) * (p : ℝ)) := by ring
            rw [harg]
            unfold rate33
            ring
  calc
    (∑' n : ℕ, Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ) *
        ((Nat.choose n k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k))) = ∑' n, f n := rfl
    _ = C * Real.exp c := hsumf.tsum_eq
    _ = Real.exp (-(rate33 lam p)) * (rate33 lam p) ^ k / (k.factorial : ℝ) := hCexp

private lemma thinned_term_real (lam : ℝ≥0) (p : I) (n k : ℕ) :
    (((poissonMeasure lam {n}) • ProbabilityTheory.binomial n p) {k}).toReal =
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ) *
        ((Nat.choose n k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) := by
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  have h1 : Measure.real (poissonMeasure lam) {n} =
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ) :=
    poissonMeasure_real_singleton lam n
  have h2 : Measure.real (ProbabilityTheory.binomial n p) {k} =
      (Nat.choose n k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) :=
    binomial_real_singleton n k p
  change Measure.real (poissonMeasure lam) {n} *
      Measure.real (ProbabilityTheory.binomial n p) {k} = _
  rw [h1, h2]

private lemma thinned_real_singleton (lam : ℝ≥0) (p : I) (k : ℕ) :
    (thinnedMeasure33 lam p).real {k} =
      Real.exp (-(rate33 lam p)) * (rate33 lam p) ^ k / (k.factorial : ℝ) := by
  unfold thinnedMeasure33
  rw [measureReal_def, Measure.sum_apply _ (measurableSet_singleton k)]
  rw [ENNReal.tsum_toReal_eq]
  · have hterm : ∀ n : ℕ,
        (((poissonMeasure lam {n}) • ProbabilityTheory.binomial n p) {k}).toReal =
          Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ) *
            ((Nat.choose n k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) :=
      fun n => thinned_term_real lam p n k
    simp_rw [hterm]
    exact thinned_tsum_eq lam p k
  · intro n
    rw [smul_apply, smul_eq_mul]
    refine ENNReal.mul_ne_top ?_ ?_
    · rw [poissonMeasure_singleton]
      simp
    · rw [binomial_singleton]
      simp

private lemma thinned_prob (lam : ℝ≥0) (p : I) :
    IsProbabilityMeasure (thinnedMeasure33 lam p) := by
  rw [isProbabilityMeasure_iff_real]
  unfold thinnedMeasure33
  rw [measureReal_def, Measure.sum_apply _ MeasurableSet.univ, ENNReal.tsum_toReal_eq]
  · have hterm : ∀ n : ℕ,
        (((poissonMeasure lam {n}) • ProbabilityTheory.binomial n p) Set.univ).toReal =
          (poissonMeasure lam {n}).toReal := by
      intro n
      rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, measure_univ,
        ENNReal.toReal_one, mul_one]
    simp_rw [hterm]
    have hsing : ∀ n : ℕ, ENNReal.toReal (poissonMeasure lam {n}) =
        Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ) := by
      intro n
      change Measure.real (poissonMeasure lam) {n} = _
      exact poissonMeasure_real_singleton lam n
    simp_rw [hsing]
    have hts : (∑' n : ℕ,
        Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)) = 1 :=
      (hasSum_one_poissonMeasure lam).tsum_eq
    simpa using hts
  · intro n
    rw [smul_apply, smul_eq_mul]
    refine ENNReal.mul_ne_top ?_ ?_
    · rw [poissonMeasure_singleton]
      simp
    · rw [measure_univ]
      simp

private lemma thinned_eq_poisson (lam : ℝ≥0) (p : I) :
    thinnedMeasure33 lam p = poissonMeasure (lam * pNN33 p) := by
  haveI hprob : IsProbabilityMeasure (thinnedMeasure33 lam p) := thinned_prob lam p
  haveI hpois : IsProbabilityMeasure (poissonMeasure (lam * pNN33 p)) := inferInstance
  refine MeasureTheory.ext_iff_measureReal_singleton.mpr ?_
  intro k
  rw [thinned_real_singleton lam p k, poissonMeasure_real_singleton]
  have hcoe : (((lam * pNN33 p : ℝ≥0) : ℝ)) = rate33 lam p := by
    unfold rate33 pNN33
    rfl
  rw [hcoe]

theorem p3_3 : p3_3_stmt := by
  intro lam p
  refine ⟨thinned_prob lam p, thinned_eq_poisson lam p, ?_⟩
  intro k
  exact thinned_real_singleton lam p k

end

end awesome_exams.ma212.midterm.y2021_spring.p3_3
