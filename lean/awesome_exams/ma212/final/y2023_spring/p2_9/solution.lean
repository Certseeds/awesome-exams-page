module

public import awesome_exams.ma212.final.y2023_spring.p2_9.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2023_spring.p2_9

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

private lemma deriv1 (v t : ℝ) :
    deriv (fun s : ℝ => Real.exp (v * s ^ 2 / 2)) t =
      v * t * Real.exp (v * t ^ 2 / 2) := by
  rw [deriv_exp (by fun_prop)]
  have hq : deriv (fun s : ℝ => v * s ^ 2 / 2) t = v * t := by
    simp [deriv_div_const, deriv_fun_pow]
    ring
  rw [hq]
  ring

private lemma deriv2 (v t : ℝ) :
    deriv (fun s : ℝ => v * s * Real.exp (v * s ^ 2 / 2)) t =
      (v + v ^ 2 * t ^ 2) * Real.exp (v * t ^ 2 / 2) := by
  have hfun : (fun s : ℝ => v * s * Real.exp (v * s ^ 2 / 2)) =
      (fun s : ℝ => v * s) * (fun s : ℝ => Real.exp (v * s ^ 2 / 2)) := by
    ext s; rfl
  rw [hfun, deriv_mul (by fun_prop) (by fun_prop), deriv1 v t]
  simp
  ring

private lemma deriv3 (v t : ℝ) :
    deriv (fun s : ℝ => (v + v ^ 2 * s ^ 2) * Real.exp (v * s ^ 2 / 2)) t =
      (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * Real.exp (v * t ^ 2 / 2) := by
  have hfun : (fun s : ℝ => (v + v ^ 2 * s ^ 2) * Real.exp (v * s ^ 2 / 2)) =
      (fun s : ℝ => v + v ^ 2 * s ^ 2) * (fun s : ℝ => Real.exp (v * s ^ 2 / 2)) := by
    ext s; rfl
  rw [hfun, deriv_mul (by fun_prop) (by fun_prop), deriv1 v t]
  have hpoly : deriv (fun s : ℝ => v + v ^ 2 * s ^ 2) t = 2 * v ^ 2 * t := by
    simp [deriv_fun_pow]
    ring
  rw [hpoly]
  ring

private lemma deriv4 (v t : ℝ) :
    deriv (fun s : ℝ => (3 * v ^ 2 * s + v ^ 3 * s ^ 3) * Real.exp (v * s ^ 2 / 2)) t =
      (3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) * Real.exp (v * t ^ 2 / 2) := by
  have hfun : (fun s : ℝ => (3 * v ^ 2 * s + v ^ 3 * s ^ 3) * Real.exp (v * s ^ 2 / 2)) =
      (fun s : ℝ => 3 * v ^ 2 * s + v ^ 3 * s ^ 3) * (fun s : ℝ => Real.exp (v * s ^ 2 / 2)) := by
    ext s; rfl
  rw [hfun, deriv_mul (by fun_prop) (by fun_prop), deriv1 v t]
  have hpoly : deriv (fun s : ℝ => 3 * v ^ 2 * s + v ^ 3 * s ^ 3) t =
      3 * v ^ 2 + 3 * v ^ 3 * t ^ 2 := by
    have hfun2 : (fun s : ℝ => 3 * v ^ 2 * s + v ^ 3 * s ^ 3) =
        (fun s : ℝ => 3 * v ^ 2 * s) + (fun s : ℝ => v ^ 3 * s ^ 3) := by
      ext s; rfl
    rw [hfun2, deriv_add (by fun_prop) (by fun_prop)]
    have h1 : deriv (fun s : ℝ => 3 * v ^ 2 * s) t = 3 * v ^ 2 := by simp
    have h2 : deriv (fun s : ℝ => v ^ 3 * s ^ 3) t = 3 * v ^ 3 * t ^ 2 := by
      simp [deriv_fun_pow]
      ring
    rw [h1, h2]
  rw [hpoly]
  ring

private lemma iter4 (v : ℝ) :
    iteratedDeriv 4 (fun s : ℝ => Real.exp (v * s ^ 2 / 2)) 0 = 3 * v ^ 2 := by
  have h1 : deriv (fun s : ℝ => Real.exp (v * s ^ 2 / 2)) =
      fun s => v * s * Real.exp (v * s ^ 2 / 2) := by
    ext s; exact deriv1 v s
  have h2 : deriv (fun s : ℝ => v * s * Real.exp (v * s ^ 2 / 2)) =
      fun s => (v + v ^ 2 * s ^ 2) * Real.exp (v * s ^ 2 / 2) := by
    ext s; exact deriv2 v s
  have h3 : deriv (fun s : ℝ => (v + v ^ 2 * s ^ 2) * Real.exp (v * s ^ 2 / 2)) =
      fun s => (3 * v ^ 2 * s + v ^ 3 * s ^ 3) * Real.exp (v * s ^ 2 / 2) := by
    ext s; exact deriv3 v s
  have h4 : deriv (fun s : ℝ => (3 * v ^ 2 * s + v ^ 3 * s ^ 3) * Real.exp (v * s ^ 2 / 2)) =
      fun s => (3 * v ^ 2 + 6 * v ^ 3 * s ^ 2 + v ^ 4 * s ^ 4) *
        Real.exp (v * s ^ 2 / 2) := by
    ext s; exact deriv4 v s
  have iter2 : iteratedDeriv 2 (fun s : ℝ => Real.exp (v * s ^ 2 / 2)) =
      deriv (fun s => v * s * Real.exp (v * s ^ 2 / 2)) := by
    change iteratedDeriv (1 + 1) (fun s : ℝ => Real.exp (v * s ^ 2 / 2)) = _
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have iter3 : iteratedDeriv 3 (fun s : ℝ => Real.exp (v * s ^ 2 / 2)) =
      deriv (fun s => (v + v ^ 2 * s ^ 2) * Real.exp (v * s ^ 2 / 2)) := by
    change iteratedDeriv (2 + 1) (fun s : ℝ => Real.exp (v * s ^ 2 / 2)) = _
    rw [iteratedDeriv_succ, iter2, h2]
  have iter4 : iteratedDeriv 4 (fun s : ℝ => Real.exp (v * s ^ 2 / 2)) =
      deriv (fun s => (3 * v ^ 2 * s + v ^ 3 * s ^ 3) * Real.exp (v * s ^ 2 / 2)) := by
    change iteratedDeriv (3 + 1) (fun s : ℝ => Real.exp (v * s ^ 2 / 2)) = _
    rw [iteratedDeriv_succ, iter3, h3]
  rw [iter4, h4]
  simp

private lemma integral_pow2_gaussianReal_zero (v : NNReal) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have hMem : MemLp id (2 : ENNReal) (gaussianReal 0 v) :=
    memLp_id_gaussianReal' 2 (by simp)
  have hv := variance_eq_sub (μ := gaussianReal 0 v) hMem
  rw [variance_id_gaussianReal] at hv
  have h0 : ∫ x : ℝ, id x ∂(gaussianReal 0 v) = 0 := by
    simp
  have h2 : ∫ x : ℝ, (id ^ 2) x ∂(gaussianReal 0 v) =
      ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) := by
    congr 1
  rw [h0, h2] at hv
  simpa using hv.symm

private lemma integral_pow4_gaussianReal_zero (v : NNReal) :
    ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have hmem : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    rw [integrableExpSet_id_gaussianReal]
    simp
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) hmem 4
  have hmgf : mgf id (gaussianReal 0 v) =
      fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    rw [mgf_id_gaussianReal]
    ext t
    simp
  rw [hmgf, iter4 (v : ℝ)] at h
  simpa [Pi.pow_apply] using h.symm

private lemma memLp_pow2_gaussianReal_zero (v : NNReal) :
    MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 v) := by
  have h4 : MemLp id (4 : ENNReal) (gaussianReal 0 v) :=
    memLp_id_gaussianReal' 4 (by simp)
  have h := h4.norm_rpow_div (2 : ENNReal)
  have hdiv : (4 : ENNReal) / 2 = 2 := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)]
    norm_num
  rw [hdiv] at h
  simpa [Pi.pow_apply, Real.norm_eq_abs, sq_abs] using h

private lemma variance_pow2_gaussianReal_zero (v : NNReal) :
    variance (fun x : ℝ => x ^ 2) (gaussianReal 0 v) = 2 * (v : ℝ) ^ 2 := by
  have hMem := memLp_pow2_gaussianReal_zero v
  have hv := variance_eq_sub (μ := gaussianReal 0 v) hMem
  have hpow4 : ∫ x : ℝ, ((fun x : ℝ => x ^ 2) ^ 2) x ∂(gaussianReal 0 v) =
      ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 v) := by
    congr 1
    ext x
    simp only [Pi.pow_apply]
    ring
  rw [hv, hpow4, integral_pow4_gaussianReal_zero, integral_pow2_gaussianReal_zero]
  ring


private lemma stat29_eq_sum {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) (x : Fin n → ℝ) :
    stat29 μ x = ∑ i : Fin n, (x i - μ) ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact this.ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set s : ℝ := sampleMean29 x with hs
  have hns : (n : ℝ) * s = ∑ i : Fin n, x i := by
    rw [hs]
    unfold sampleMean29
    field_simp [hnR]
  have hsqmean : ∑ i : Fin n, (x i - s) ^ 2 =
      (∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * s ^ 2 := by
    calc ∑ i : Fin n, (x i - s) ^ 2
        = ∑ i : Fin n, ((x i) ^ 2 - 2 * s * x i + s ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = (∑ i : Fin n, (x i) ^ 2) - 2 * s * (∑ i : Fin n, x i) +
            ∑ i : Fin n, s ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i : Fin n, (x i) ^ 2) - 2 * s * ((n : ℝ) * s) +
            (n : ℝ) * s ^ 2 := by
          rw [hns]
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = (∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * s ^ 2 := by
          ring
  have hexpand : ∑ i : Fin n, (x i - μ) ^ 2 =
      (∑ i : Fin n, (x i) ^ 2) - 2 * μ * (∑ i : Fin n, x i) +
        (n : ℝ) * μ ^ 2 := by
    calc ∑ i : Fin n, (x i - μ) ^ 2
        = ∑ i : Fin n, ((x i) ^ 2 - 2 * μ * x i + μ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = (∑ i : Fin n, (x i) ^ 2) - 2 * μ * (∑ i : Fin n, x i) +
            ∑ i : Fin n, μ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i : Fin n, (x i) ^ 2) - 2 * μ * (∑ i : Fin n, x i) +
            (n : ℝ) * μ ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [hexpand]
  unfold stat29 sampleVar29
  change (n : ℝ) * (s - μ) ^ 2 +
      ((n : ℝ) - 1) * (((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (x i - s) ^ 2) = _
  rw [← mul_assoc, mul_inv_cancel₀ hn1, one_mul, hsqmean]
  rw [show (n : ℝ) * (s - μ) ^ 2 + ((∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * s ^ 2) =
      (∑ i : Fin n, (x i) ^ 2) - 2 * μ * ((n : ℝ) * s) + (n : ℝ) * μ ^ 2 by ring]
  rw [hns]

theorem p2_9 : p2_9_stmt := by
  intro n hn2 Ω _ P _ μ σ hσ X hLaw hIndep
  let v : NNReal := Real.toNNReal (σ ^ 2)
  have hvcoee : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
  have hYi_law : ∀ i : Fin n, HasLaw (fun ω : Ω => X i ω - μ) (gaussianReal 0 v) P := by
    intro i
    have h := gaussianReal_sub_const (μ := μ) (v := v) (hLaw i) μ
    simpa using h
  have hYiSq_mem : ∀ i : Fin n, MemLp (fun ω : Ω => (X i ω - μ) ^ 2) 2 P := by
    intro i
    have hmem := (hYi_law i).memLp_comp (memLp_pow2_gaussianReal_zero v)
    simpa [Function.comp_def] using hmem
  have hYiSq_var : ∀ i : Fin n,
      variance (fun ω : Ω => (X i ω - μ) ^ 2) P = 2 * σ ^ 4 := by
    intro i
    have hYi := hYi_law i
    have hmeas : AEMeasurable (fun x : ℝ => x ^ 2) (P.map (fun ω : Ω => X i ω - μ)) := by
      rw [hYi.map_eq]
      exact (by fun_prop : Measurable fun x : ℝ => x ^ 2).aemeasurable
    have hvmap := variance_map (μ := P) (Y := fun ω : Ω => X i ω - μ)
      (X := fun x : ℝ => x ^ 2) hmeas hYi.aemeasurable
    rw [hYi.map_eq, variance_pow2_gaussianReal_zero v, hvcoee] at hvmap
    have hpow : (σ ^ 2) ^ 2 = σ ^ 4 := by ring
    rw [hpow] at hvmap
    simpa [Function.comp_def] using hvmap.symm
  have hvarSum : variance (fun ω : Ω => ∑ i : Fin n, (X i ω - μ) ^ 2) P =
      2 * (n : ℝ) * σ ^ 4 := by
    have hind_sq : iIndepFun (fun i : Fin n => fun ω : Ω => (X i ω - μ) ^ 2) P :=
      hIndep.comp (fun _ x => (x - μ) ^ 2) (fun _ => by fun_prop)
    have h := IndepFun.variance_sum (μ := P)
      (X := fun i : Fin n => fun ω : Ω => (X i ω - μ) ^ 2)
      (s := Finset.univ) (fun i _ => hYiSq_mem i)
      (by
        intro i _ j _ hij
        exact hind_sq.indepFun hij)
    have hfun : (∑ i : Fin n, fun ω : Ω => (X i ω - μ) ^ 2 : Ω → ℝ) =
        fun ω : Ω => ∑ i : Fin n, (X i ω - μ) ^ 2 := by
      ext ω
      simp [Finset.sum_apply]
    rw [← hfun]
    rw [h]
    simp_rw [hYiSq_var]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hstat_eq : (fun ω : Ω => stat29 μ (fun i : Fin n => X i ω)) =
      fun ω : Ω => ∑ i : Fin n, (X i ω - μ) ^ 2 := by
    ext ω
    exact stat29_eq_sum hn2 μ (fun i : Fin n => X i ω)
  rw [hstat_eq, hvarSum]

end

end awesome_exams.ma212.final.y2023_spring.p2_9
