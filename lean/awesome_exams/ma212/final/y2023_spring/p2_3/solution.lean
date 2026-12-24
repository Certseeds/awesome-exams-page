module

public import awesome_exams.ma212.final.y2023_spring.p2_3.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace awesome_exams.ma212.final.y2023_spring.p2_3

public section

private lemma expSeriesHasSum (ρ : ℝ) :
    HasSum (fun n : ℕ => ρ ^ n / (n.factorial : ℝ)) (Real.exp ρ) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ρ
  simpa [← Real.exp_eq_exp_ℝ] using h

private lemma hasSum_mul_n (ρ : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * (ρ ^ n / (n.factorial : ℝ))) (ρ * Real.exp ρ) := by
  let f : ℕ → ℝ := fun n => ρ ^ n / (n.factorial : ℝ)
  let g : ℕ → ℝ := fun n => (n : ℝ) * f n
  have hf : HasSum f (Real.exp ρ) := expSeriesHasSum ρ
  have hshift_fun : (fun n : ℕ => g (n + 1)) = fun n : ℕ => ρ * f n := by
    ext n
    simp only [g, f, Nat.cast_add, Nat.cast_one]
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [hfac]
    push_cast
    ring
  have hshift : HasSum (fun n : ℕ => g (n + 1)) (ρ * Real.exp ρ) := by
    rw [hshift_fun]
    exact hf.mul_left ρ
  have h := (hasSum_nat_add_iff 1 (f := g)).mp hshift
  simpa [g] using h

private lemma hasSum_mul_n_sq (ρ : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * (ρ ^ n / (n.factorial : ℝ)))
      (ρ * (1 + ρ) * Real.exp ρ) := by
  let f : ℕ → ℝ := fun n => ρ ^ n / (n.factorial : ℝ)
  let g : ℕ → ℝ := fun n => (n : ℝ) * f n
  let k : ℕ → ℝ := fun n => (n : ℝ) ^ 2 * f n
  have hf : HasSum f (Real.exp ρ) := expSeriesHasSum ρ
  have hg : HasSum g (ρ * Real.exp ρ) := hasSum_mul_n ρ
  have hshift_fun : (fun n : ℕ => k (n + 1)) = fun n : ℕ => ρ * (f n + g n) := by
    ext n
    simp only [k, g, f, Nat.cast_add, Nat.cast_one]
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [hfac]
    push_cast
    ring
  have hsum_fg : HasSum (fun n : ℕ => f n + g n) (Real.exp ρ + ρ * Real.exp ρ) :=
    hf.add hg
  have hshift : HasSum (fun n : ℕ => k (n + 1)) (ρ * (Real.exp ρ + ρ * Real.exp ρ)) := by
    rw [hshift_fun]
    exact hsum_fg.mul_left ρ
  have h := (hasSum_nat_add_iff 1 (f := k)).mp hshift
  have hval : ρ * (Real.exp ρ + ρ * Real.exp ρ) + ∑ i ∈ Finset.range 1, k i =
      ρ * (1 + ρ) * Real.exp ρ := by
    simp [k, f]
    ring
  rw [hval] at h
  exact h

private lemma poisson_moment_formula (lam : ℝ≥0) :
    poissonMoment23 lam = (lam : ℝ) ^ 2 + 3 * (lam : ℝ) - 3 := by
  let ρ : ℝ := (lam : ℝ)
  let f : ℕ → ℝ := fun n => ρ ^ n / (n.factorial : ℝ)
  let a : ℕ → ℝ := fun n => Real.exp (-ρ) * ρ ^ n / (n.factorial : ℝ)
  have hf0 : HasSum f (Real.exp ρ) := expSeriesHasSum ρ
  have hf1 : HasSum (fun n : ℕ => (n : ℝ) * f n) (ρ * Real.exp ρ) := hasSum_mul_n ρ
  have hf2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * f n)
      (ρ * (1 + ρ) * Real.exp ρ) := hasSum_mul_n_sq ρ
  have ha : HasSum a 1 := by
    simpa [a, f, ρ] using hasSum_one_poissonMeasure lam
  have ha1 : HasSum (fun n : ℕ => a n * (n : ℝ)) ρ := by
    have h := hf1.mul_left (Real.exp (-ρ))
    have hval : Real.exp (-ρ) * (ρ * Real.exp ρ) = ρ := by
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos ρ).ne']
    rw [hval] at h
    convert h using 1
    ext n
    simp only [a, f]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have ha2 : HasSum (fun n : ℕ => a n * (n : ℝ) ^ 2) (ρ ^ 2 + ρ) := by
    have h := hf2.mul_left (Real.exp (-ρ))
    have hval : Real.exp (-ρ) * (ρ * (1 + ρ) * Real.exp ρ) = ρ ^ 2 + ρ := by
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos ρ).ne']
      ring
    rw [hval] at h
    convert h using 1
    ext n
    simp only [a, f]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hpoly : HasSum (fun n : ℕ => a n * (((n : ℝ) - 1) * ((n : ℝ) + 3)))
      (ρ ^ 2 + 3 * ρ - 3) := by
    have h := (ha2.add (ha1.mul_left 2)).sub (ha.mul_left 3)
    have hval : (ρ ^ 2 + ρ + 2 * ρ) - 3 * 1 = ρ ^ 2 + 3 * ρ - 3 := by ring
    rw [hval] at h
    convert h using 1
    ext n
    ring
  unfold poissonMoment23
  rw [integral_poissonMeasure]
  have hsum : HasSum (fun n : ℕ => (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n /
      ((n.factorial : ℕ) : ℝ)) * (((n : ℝ) - 1) * ((n : ℝ) + 3)))
      ((lam : ℝ) ^ 2 + 3 * (lam : ℝ) - 3) := by
    simpa [a, ρ] using hpoly
  simp only [smul_eq_mul]
  exact hsum.tsum_eq

theorem p2_3 : p2_3_stmt := by
  intro lam
  rw [poisson_moment_formula lam]
  constructor
  · intro h
    have hq : (lam : ℝ) ^ 2 + 3 * (lam : ℝ) - 4 = 0 := by linarith
    have hfac : ((lam : ℝ) - 1) * ((lam : ℝ) + 4) = 0 := by
      rw [← hq]
      ring
    have hpos : (lam : ℝ) + 4 ≠ 0 := by
      have hnn : (0 : ℝ) ≤ (lam : ℝ) := lam.coe_nonneg
      linarith
    have h1R : (lam : ℝ) - 1 = 0 := (mul_eq_zero.mp hfac).resolve_right hpos
    have h1 : (lam : ℝ) = 1 := by linarith
    exact_mod_cast h1
  · intro h
    subst lam
    norm_num

end

end awesome_exams.ma212.final.y2023_spring.p2_3
