module

public import awesome_exams.ma203a.final.y2022_fall_a.p7.statement
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma203a.final.y2022_fall_a.p7

@[expose] public section

open MeasureTheory intervalIntegral AddCircle Real Complex
open scoped Real

noncomputable section

private lemma sub_left_Iic (hp : 0 < Real.pi) :
    Set.uIcc (-Real.pi) (0 : ℝ) ⊆ Set.uIcc (-Real.pi) Real.pi := by
  rw [Set.uIcc_of_le (by linarith : -Real.pi ≤ (0 : ℝ)),
    Set.uIcc_of_le (a := -Real.pi) (b := Real.pi) (by linarith)]
  intro x hx
  exact ⟨hx.1, by linarith [hx.2]⟩

private lemma sub_right_Iic (hp : 0 < Real.pi) :
    Set.uIcc (0 : ℝ) Real.pi ⊆ Set.uIcc (-Real.pi) Real.pi := by
  rw [Set.uIcc_of_le (a := (0 : ℝ)) (b := Real.pi) (by linarith),
    Set.uIcc_of_le (a := -Real.pi) (b := Real.pi) (by linarith)]
  intro x hx
  exact ⟨by linarith [hx.1], hx.2⟩

private lemma integral_even_on_sym (hp : 0 < Real.pi) (h : ℝ → ℝ) (hh : ∀ x, h (-x) = h x)
    (hint : IntervalIntegrable h volume (-Real.pi) Real.pi) :
    (∫ x in (-Real.pi)..Real.pi, h x) = 2 * ∫ x in (0 : ℝ)..Real.pi, h x := by
  have hhalf : (∫ x in (-Real.pi)..(0 : ℝ), h x) = ∫ x in (0 : ℝ)..Real.pi, h x := by
    have h1 := intervalIntegral.integral_comp_neg (f := h) (a := (0 : ℝ)) (b := Real.pi)
    have h2 : (∫ x in (0 : ℝ)..Real.pi, h (-x)) = ∫ x in (0 : ℝ)..Real.pi, h x :=
      intervalIntegral.integral_congr (fun x _ => hh x)
    rw [h2, neg_zero] at h1
    exact h1.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (sub_left_Iic hp)) (hint.mono_set (sub_right_Iic hp)), hhalf]
  ring

private lemma integral_odd_on_sym (hp : 0 < Real.pi) (h : ℝ → ℝ) (hh : ∀ x, h (-x) = -h x)
    (hint : IntervalIntegrable h volume (-Real.pi) Real.pi) :
    (∫ x in (-Real.pi)..Real.pi, h x) = 0 := by
  have hint1 := hint.mono_set (sub_left_Iic hp)
  have hint2 := hint.mono_set (sub_right_Iic hp)
  have h1 := intervalIntegral.integral_comp_neg (f := h) (a := (0 : ℝ)) (b := Real.pi)
  have h2 : (∫ x in (0 : ℝ)..Real.pi, h (-x)) = -∫ x in (0 : ℝ)..Real.pi, h x := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun x _ => hh x)
  rw [h2, neg_zero] at h1
  have h3 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  linarith

private lemma fourier_exp_form (n : ℤ) (x : ℝ) :
    fourier (-n) (x : AddCircle (2 * Real.pi)) =
      ↑(Real.cos ((n : ℝ) * x)) + ↑(Real.sin ((n : ℝ) * x)) * (-Complex.I) := by
  rw [fourier_coe_apply]
  have he : (2 * (Real.pi : ℂ) * Complex.I * (-n : ℤ) * (x : ℂ) / ↑(2 * Real.pi)) =
      (((-((n : ℝ) * x) : ℝ)) : ℂ) * Complex.I := by
    push_cast
    field_simp
  rw [he, Complex.exp_ofReal_mul_I]
  rw [Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma fourier_exp_form' (T : ℝ) (hT : T = 2 * Real.pi) (n : ℤ) (x : ℝ) :
    fourier (-n) (x : AddCircle T) =
      ↑(Real.cos ((n : ℝ) * x)) + ↑(Real.sin ((n : ℝ) * x)) * (-Complex.I) := by
  subst hT
  exact fourier_exp_form n x

private lemma cos_natAbs (n : ℤ) (x : ℝ) :
    Real.cos ((n : ℝ) * x) = Real.cos ((n.natAbs : ℝ) * x) := by
  cases n with
  | ofNat k => simp
  | negSucc k =>
    simp only [Int.cast_negSucc, Int.natAbs_negSucc, Nat.cast_succ]
    rw [show (-(↑k + 1 : ℝ)) * x = -(((k + 1 : ℕ) : ℝ) * x) by push_cast; ring, Real.cos_neg]
    push_cast
    ring

private lemma fourierCoeffOn_sqrt_abs (hab : (-Real.pi : ℝ) < Real.pi) (n : ℤ) :
    fourierCoeffOn hab (fun x => Complex.ofReal (Real.sqrt |x|)) n =
      Complex.ofReal (a n.natAbs / Real.pi) := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hT : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [fourierCoeffOn_eq_integral]
  have hT' : Real.pi - -Real.pi = 2 * Real.pi := hT
  rw [hT']
  have hfun : ∀ x : ℝ, fourier (-n) (↑x : AddCircle (2 * Real.pi)) • (↑(Real.sqrt |x|) : ℂ) =
      (↑(Real.sqrt |x| * Real.cos ((n : ℝ) * x)) : ℂ) -
        (↑(Real.sqrt |x| * Real.sin ((n : ℝ) * x)) : ℂ) * Complex.I := by
    intro x
    rw [fourier_exp_form' _ rfl, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  have hF_int :
      IntervalIntegrable (fun x : ℝ => fourier (-n) (↑x : AddCircle (2 * Real.pi)) •
        (↑(Real.sqrt |x|) : ℂ)) volume (-Real.pi) Real.pi := by
    apply IntervalIntegrable.congr (f := fun x : ℝ =>
      (↑(Real.sqrt |x| * Real.cos ((n : ℝ) * x)) : ℂ) -
        (↑(Real.sqrt |x| * Real.sin ((n : ℝ) * x)) : ℂ) * Complex.I)
    · intro x _
      exact (hfun x).symm
    · apply IntervalIntegrable.sub
      · exact (show Continuous (fun x : ℝ => (↑(Real.sqrt |x| * Real.cos ((n : ℝ) * x)) : ℂ)) by
          fun_prop).intervalIntegrable _ _
      · exact (show Continuous (fun x : ℝ =>
          (↑(Real.sqrt |x| * Real.sin ((n : ℝ) * x)) : ℂ) * Complex.I) by
          fun_prop).intervalIntegrable _ _
  have hre : ∀ x : ℝ, (fourier (-n) (↑x : AddCircle (2 * Real.pi)) •
      (↑(Real.sqrt |x|) : ℂ)).re = Real.sqrt |x| * Real.cos ((n : ℝ) * x) := by
    intro x
    rw [hfun x]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have him : ∀ x : ℝ, (fourier (-n) (↑x : AddCircle (2 * Real.pi)) •
      (↑(Real.sqrt |x|) : ℂ)).im = -(Real.sqrt |x| * Real.sin ((n : ℝ) * x)) := by
    intro x
    rw [hfun x]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have hintR :
      IntervalIntegrable (fun x : ℝ => Real.sqrt |x| * Real.cos ((n : ℝ) * x))
        volume (-Real.pi) Real.pi :=
    (show Continuous (fun x : ℝ => Real.sqrt |x| * Real.cos ((n : ℝ) * x)) by
      fun_prop).intervalIntegrable _ _
  have hintS :
      IntervalIntegrable (fun x : ℝ => Real.sqrt |x| * Real.sin ((n : ℝ) * x))
        volume (-Real.pi) Real.pi :=
    (show Continuous (fun x : ℝ => Real.sqrt |x| * Real.sin ((n : ℝ) * x)) by
      fun_prop).intervalIntegrable _ _
  have hI :
      (∫ x in (-Real.pi)..Real.pi, fourier (-n) (↑x : AddCircle (2 * Real.pi)) •
        (↑(Real.sqrt |x|) : ℂ)) = ((2 * a n.natAbs : ℝ) : ℂ) := by
    apply Complex.ext
    · have h1 := intervalIntegral.intervalIntegral_re hF_int
      simp only [RCLike.re_to_complex] at h1
      rw [← h1]
      simp_rw [hre]
      rw [integral_even_on_sym hp _ (by intro x; rw [abs_neg, mul_neg, Real.cos_neg]) hintR]
      have hx_eq :
          (∫ x in (0 : ℝ)..Real.pi, Real.sqrt |x| * Real.cos ((n : ℝ) * x)) = a n.natAbs := by
        unfold a
        apply intervalIntegral.integral_congr
        intro x hx
        have hx0 : (0 : ℝ) ≤ x :=
          ((Set.mem_uIcc.mp hx).resolve_right (by intro h; linarith [h.1])).1
        simp only [abs_of_nonneg hx0]
        rw [cos_natAbs]
      rw [hx_eq]
      simp
    · have h2 := intervalIntegral.intervalIntegral_im hF_int
      simp only [RCLike.im_to_complex] at h2
      rw [← h2]
      simp_rw [him]
      rw [intervalIntegral.integral_neg]
      have hodd : (∫ x in (-Real.pi)..Real.pi, Real.sqrt |x| * Real.sin ((n : ℝ) * x)) = 0 := by
        apply integral_odd_on_sym hp
        · intro x
          rw [abs_neg, mul_neg, Real.sin_neg]
          ring
        · exact hintS
      rw [hodd, neg_zero, Complex.ofReal_im]
  rw [hI, Complex.real_smul]
  have hcast : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by
    push_cast
    ring
  rw [hcast]
  push_cast
  field_simp


theorem p7 : p7_stmt := by
  have hab : (-Real.pi : ℝ) < Real.pi := by linarith [Real.pi_pos]
  have hp : 0 < Real.pi := Real.pi_pos
  have hL2 :
      MemLp (fun x : ℝ => Complex.ofReal (Real.sqrt |x|)) 2
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    have hcont : Continuous (fun x : ℝ => Complex.ofReal (Real.sqrt |x|)) := by fun_prop
    refine MemLp.of_le (g := fun _ : ℝ => (Real.sqrt Real.pi : ℂ))
      (memLp_const _) hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 ≤ |x| := abs_nonneg x
    have hxpi : |x| ≤ Real.pi := abs_le.mpr ⟨by linarith [hx.1.le], by linarith [hx.2]⟩
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hxpi
  have hParseval := hasSum_sq_fourierCoeffOn hab hL2
  have hRHS :
      ((Real.pi - -Real.pi)⁻¹ •
        ∫ x in (-Real.pi)..Real.pi, ‖(Complex.ofReal (Real.sqrt |x|) : ℂ)‖ ^ 2 : ℝ) =
          Real.pi / 2 := by
    have hint_eq : ∀ x : ℝ, ‖(Complex.ofReal (Real.sqrt |x|) : ℂ)‖ ^ 2 = |x| := by
      intro x
      simp only [Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg x)]
    simp_rw [hint_eq]
    have h1 : (∫ x in (-Real.pi)..Real.pi, |x|) = 2 * ∫ x in (0 : ℝ)..Real.pi, x := by
      rw [integral_even_on_sym hp (fun x => |x|) (by intro x; rw [abs_neg])
        (continuous_abs.intervalIntegrable _ _)]
      congr 1
      apply intervalIntegral.integral_congr
      intro x hx
      have hx0 : (0 : ℝ) ≤ x := ((Set.mem_uIcc.mp hx).resolve_right (by intro h; linarith [h.1])).1
      exact abs_of_nonneg hx0
    rw [h1, integral_id]
    rw [smul_eq_mul]
    field_simp
    ring
  rw [hRHS] at hParseval
  have hcoeff :
      ∀ n : ℤ, ‖fourierCoeffOn hab (fun x => Complex.ofReal (Real.sqrt |x|)) n‖ ^ 2 =
        (a n.natAbs / Real.pi) ^ 2 := by
    intro n
    rw [fourierCoeffOn_sqrt_abs hab n]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hcoeff] at hParseval
  have hpi_ne : Real.pi ≠ 0 := hp.ne'
  set g : ℤ → ℝ := fun i => (a i.natAbs / Real.pi) ^ 2 with hg
  have hg_sum : HasSum g (Real.pi / 2) := hParseval
  have hnonneg : ∀ i : ℤ, 0 ≤ g i := fun i => sq_nonneg _
  have ha0 : a 0 = 2 / 3 * Real.pi * Real.sqrt Real.pi := by
    unfold a
    have h1 : (∫ x in (0 : ℝ)..Real.pi, Real.sqrt x * Real.cos ((0 : ℕ) * x)) =
        ∫ x in (0 : ℝ)..Real.pi, x ^ (1 / 2 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      simp [Real.sqrt_eq_rpow]
    have hzero : (0 : ℕ) = 0 := rfl
    rw [h1, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
    rw [show (1 / 2 : ℝ) + 1 = (3 / 2 : ℝ) by norm_num]
    have hpow : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hpow, show (0 : ℝ) ^ (3 / 2 : ℝ) = 0 by norm_num, sub_zero]
    ring
  have hsum_bound :
      ∀ (N : ℕ), ∑ i ∈ Finset.range N, (a ((i : ℤ)).natAbs / Real.pi) ^ 2 ≤ Real.pi / 2 := by
    intro N
    have h1 : ∑ i ∈ (Finset.range N).image (fun i : ℕ => (i : ℤ)), (a i.natAbs / Real.pi) ^ 2 ≤
        ∑' i : ℤ, (a i.natAbs / Real.pi) ^ 2 :=
      hParseval.summable.sum_le_tsum _ (fun i _ => sq_nonneg _)
    rw [hParseval.tsum_eq] at h1
    rw [Finset.sum_image (by intro x hx y hy hxy; exact Nat.cast_injective hxy)] at h1
    exact h1
  have hPos_sum : Summable (fun n : ℕ => (a n / Real.pi) ^ 2) := by
    apply summable_of_sum_range_le (f := fun n : ℕ => (a ((n : ℤ)).natAbs / Real.pi) ^ 2)
    · intro n; exact sq_nonneg _
    · exact hsum_bound
  have hPos_hasSum := hPos_sum.hasSum
  have hshift := (hasSum_nat_add_iff' 1).2 hPos_hasSum
  have hsum0 : (∑ i ∈ Finset.range 1, (a i / Real.pi) ^ 2) = (a 0 / Real.pi) ^ 2 := by simp
  rw [hsum0] at hshift
  have hneg_hasSum :
      HasSum (fun n : ℕ => (a (-((n : ℤ) + 1)).natAbs / Real.pi) ^ 2)
        (∑' n : ℕ, (a n / Real.pi) ^ 2 - (a 0 / Real.pi) ^ 2) := by
    have heqf :
        (fun n : ℕ => (a (-((n : ℤ) + 1)).natAbs / Real.pi) ^ 2) =
          (fun n : ℕ => (a (n + 1) / Real.pi) ^ 2) := by
      funext n
      have hn : (-((n : ℤ) + 1)).natAbs = n + 1 := by
        rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_neg,
          Int.natAbs_natCast]
      rw [hn]
    rw [heqf]
    exact hshift
  have htotal :=
    HasSum.of_nat_of_neg_add_one (f := fun i : ℤ => (a i.natAbs / Real.pi) ^ 2)
      hPos_hasSum hneg_hasSum
  have hS_eq :
      (∑' n : ℕ, (a n / Real.pi) ^ 2) + ((∑' n : ℕ, (a n / Real.pi) ^ 2) - (a 0 / Real.pi) ^ 2) =
        Real.pi / 2 := by
    have h1 := htotal.unique hParseval
    exact h1
  have ha0_sq : (a 0 / Real.pi) ^ 2 = 4 * Real.pi / 9 := by
    rw [ha0, div_pow, mul_pow, mul_pow, Real.sq_sqrt hp.le]
    field_simp
    ring
  rw [ha0_sq] at hS_eq
  have hS_val :
      (∑' n : ℕ, (a n / Real.pi) ^ 2) = (a 0 / Real.pi) ^ 2 / 2 + Real.pi / 4 := by linarith
  rw [ha0_sq] at hS_val
  have hsum_fin :
      HasSum (fun n : ℕ => (a (n + 1) / Real.pi) ^ 2)
        ((∑' n : ℕ, (a n / Real.pi) ^ 2) - (a 0 / Real.pi) ^ 2) := hshift
  rw [ha0_sq, hS_val] at hsum_fin
  have hmul := hsum_fin.mul_left (Real.pi ^ 2)
  have hfun_eq :
      (fun n : ℕ => Real.pi ^ 2 * (a (n + 1) / Real.pi) ^ 2) = fun n : ℕ => (a (n + 1)) ^ 2 := by
    funext n
    field_simp
  rw [hfun_eq] at hmul
  have hval :
      Real.pi ^ 2 * (4 * Real.pi / 9 / 2 + Real.pi / 4 - 4 * Real.pi / 9) = Real.pi ^ 3 / 36 := by
    ring
  rw [hval] at hmul
  exact hmul


end

end

end awesome_exams.ma203a.final.y2022_fall_a.p7
