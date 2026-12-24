module

public import awesome_exams.ma212.final.y2021_fall.p2_5.statement
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.emptyLine false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.final.y2021_fall.p2_5

open MeasureTheory ProbabilityTheory
open scoped NNReal

public section

private lemma hasSum_exp_series (r : ℝ) :
    HasSum (fun n : ℕ => r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) r
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h

private lemma hasSum_poisson_first (r : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * (r ^ n / (n.factorial : ℝ)))
      (r * Real.exp r) := by
  let g : ℕ → ℝ := fun n => r ^ n / (n.factorial : ℝ)
  let f1 : ℕ → ℝ := fun n => (n : ℝ) * g n
  have hg : HasSum g (Real.exp r) := hasSum_exp_series r
  have hshift : HasSum (fun n : ℕ => f1 (n + 1)) (r * Real.exp r) := by
    have hmul := hg.mul_left r
    convert hmul using 1
    funext n
    simp only [g, f1]
    have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hn1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hn1ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfacne : (n.factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hn1, hfac, pow_succ]
    field_simp [hn1ne, hfacne]

  have h := (hasSum_nat_add_iff (f := f1) 1).mp hshift
  simpa [f1] using h

private lemma hasSum_poisson_second (r : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * (r ^ n / (n.factorial : ℝ)))
      (r ^ 2 * Real.exp r) := by
  let g : ℕ → ℝ := fun n => r ^ n / (n.factorial : ℝ)
  let f2 : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1) * g n
  have hg : HasSum g (Real.exp r) := hasSum_exp_series r
  have hshift : HasSum (fun n : ℕ => f2 (n + 2)) (r ^ 2 * Real.exp r) := by
    have hmul := hg.mul_left (r ^ 2)
    convert hmul using 1
    funext n
    simp only [g, f2]
    have hfac2 : ((n + 2).factorial : ℝ) =
        ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
      push_cast
      ring
    have hn2 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    have h2ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have h1ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfacne : (n.factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hn2, hfac2, pow_add]
    field_simp [h2ne, h1ne, hfacne]
    ring
  have h := (hasSum_nat_add_iff (f := f2) 2).mp hshift
  have hsum : ∑ i ∈ Finset.range 2, f2 i = 0 := by
    simp [f2, Finset.sum_range_succ]
  rw [hsum, add_zero] at h
  simpa [f2] using h

private lemma tsum_poisson_poly (r : ℝ) :
    ∑' n : ℕ, (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) *
      (((n : ℝ) - 1) * ((n : ℝ) - 2)) = r ^ 2 - 2 * r + 2 := by
  let g : ℕ → ℝ := fun n => r ^ n / (n.factorial : ℝ)
  let f0 : ℕ → ℝ := g
  let f1 : ℕ → ℝ := fun n => (n : ℝ) * g n
  let f2 : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1) * g n
  have h0 : HasSum f0 (Real.exp r) := hasSum_exp_series r
  have h1 : HasSum f1 (r * Real.exp r) := hasSum_poisson_first r
  have h2 : HasSum f2 (r ^ 2 * Real.exp r) := hasSum_poisson_second r
  have hcomb : HasSum (fun n : ℕ => f2 n - 2 * f1 n + 2 * f0 n)
      ((r ^ 2 - 2 * r + 2) * Real.exp r) := by
    have h := (h2.sub (h1.mul_left 2)).add (h0.mul_left 2)
    convert h using 1
    ring
  have hw := hcomb.mul_left (Real.exp (-r))
  have hfun : (fun n : ℕ => Real.exp (-r) * (f2 n - 2 * f1 n + 2 * f0 n)) =
      fun n : ℕ => (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) *
        (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    ext n
    simp only [f0, f1, f2, g]
    ring
  have hval : Real.exp (-r) * ((r ^ 2 - 2 * r + 2) * Real.exp r) =
      r ^ 2 - 2 * r + 2 := by
    rw [← mul_assoc, mul_right_comm, ← Real.exp_add]
    have hsum : -r + r = 0 := by ring
    rw [hsum, Real.exp_zero, one_mul]
  rw [hfun, hval] at hw
  exact hw.tsum_eq

theorem p2_5 : p2_5_stmt := by
  intro lam hlam
  let r : ℝ≥0 := Real.toNNReal lam
  have hr : (r : ℝ) = lam := Real.coe_toNNReal lam hlam.le
  have hint : ∫ x : ℝ, ((x - 1) * (x - 2)) ∂(poissonReal lam) =
      lam ^ 2 - 2 * lam + 2 := by
    unfold poissonReal
    rw [integral_map (μ := poissonMeasure r) (φ := (Nat.cast : ℕ → ℝ))
      Measurable.of_discrete.aemeasurable
      (by fun_prop : Measurable (fun x : ℝ => (x - 1) * (x - 2))).aestronglyMeasurable]
    rw [integral_poissonMeasure r (fun n : ℕ => ((n : ℝ) - 1) * ((n : ℝ) - 2))]
    have hsum : (∑' n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) •
        (((n : ℝ) - 1) * ((n : ℝ) - 2))) = r ^ 2 - 2 * r + 2 := by
      simpa [smul_eq_mul] using tsum_poisson_poly (r : ℝ)
    rw [hsum, hr]
  constructor
  · intro heq
    have hquad : lam ^ 2 - 2 * lam + 2 = 1 := by
      rw [← hint, heq]
    have hsq : (lam - 1) ^ 2 = 0 := by nlinarith
    have hsub : lam - 1 = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro hlam1
    rw [hint, hlam1]
    norm_num

end

end awesome_exams.ma212.final.y2021_fall.p2_5
