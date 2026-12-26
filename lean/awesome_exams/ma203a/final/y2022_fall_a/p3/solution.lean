module

public import awesome_exams.ma203a.final.y2022_fall_a.p3.statement
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma203a.final.y2022_fall_a.p3

@[expose] public section

private noncomputable def c (m : ℕ) : ℝ :=
  Ring.choose (1 / 2 : ℝ) m * (-1 : ℝ) ^ m

private lemma coeff_succ_succ (m : ℕ) : coeff (m + 2) = c m := rfl

private lemma choose_rec (m : ℕ) :
    (m + 1 : ℝ) * Ring.choose (1 / 2 : ℝ) (m + 1) = (1 / 2 - m) * Ring.choose (1 / 2 : ℝ) m := by
  have h1 : (descPochhammer ℤ (m + 1)).smeval (1/2 : ℝ) =
      ((descPochhammer ℤ m).smeval (1/2 : ℝ)) * (1/2 - (m : ℝ)) := by
    rw [descPochhammer_succ_right, Polynomial.smeval_mul]
    congr 1
    simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
    ring
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose (1/2 : ℝ) (m + 1)
  have h3 := Ring.descPochhammer_eq_factorial_smul_choose (1/2 : ℝ) m
  rw [h1, h3] at h2
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, nsmul_eq_mul] at h2
  have hf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2' : ((m : ℝ) + 1) * Ring.choose (1 / 2 : ℝ) (m + 1) * (m.factorial : ℝ) =
      (1 / 2 - m) * Ring.choose (1 / 2 : ℝ) m * (m.factorial : ℝ) := by
    linear_combination -h2
  exact mul_right_cancel₀ hf h2'

private lemma c_rec (m : ℕ) : (m + 1 : ℝ) * c (m + 1) = (m - 1 / 2) * c m := by
  simp only [c, pow_succ]
  linear_combination (-1:ℝ)^(m+1) * choose_rec m

private lemma c_ne_zero (m : ℕ) : c m ≠ 0 := by
  induction m with
  | zero => norm_num [c]
  | succ m ih =>
    intro h
    have hr := c_rec m
    rw [h, mul_zero] at hr
    have hpos : (m : ℝ) - 1/2 ≠ 0 := by
      by_cases hm : m = 0
      · simp [hm]
      · have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have : (1 : ℝ) ≤ m := by exact_mod_cast this
        linarith
    exact ih ((mul_eq_zero.mp hr.symm).resolve_left hpos)

private lemma c_sq_step (m : ℕ) (hm : 1 ≤ m) :
    (m + 2 : ℝ)^3 * (c (m + 1))^2 ≤ (m + 1)^3 * (c m)^2 := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : (m + 1 : ℝ)^2 * (c (m + 1))^2 = (m - 1/2)^2 * (c m)^2 := by
    calc
      (m + 1 : ℝ)^2 * (c (m + 1))^2 = ((m + 1 : ℝ) * c (m + 1))^2 := by ring
      _ = ((m - 1/2 : ℝ) * c m)^2 := by rw [c_rec m]
      _ = _ := by ring
  have heq : (m + 2 : ℝ)^3 * (m - 1/2)^2 =
      (m + 1)^5 - (15*m^3/4 + 25*m^2/2 + 10*m - 1) := by ring
  have hpoly : (m + 2 : ℝ)^3 * (m - 1/2)^2 ≤ (m + 1)^5 := by
    rw [heq]
    have hnon : (0 : ℝ) ≤ 15*m^3/4 + 25*m^2/2 + 10*m - 1 := by nlinarith
    linarith
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (m + 1)^2)
  calc
    (m + 1 : ℝ)^2 * ((m + 2)^3 * (c (m + 1))^2)
        = (m + 2)^3 * ((m + 1)^2 * (c (m + 1))^2) := by ring
    _ = (m + 2)^3 * (m - 1/2)^2 * (c m)^2 := by rw [hsq]; ring
    _ ≤ (m + 1)^5 * (c m)^2 := by
        apply mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
    _ = (m + 1)^2 * ((m + 1)^3 * (c m)^2) := by ring

private lemma c_sq_bound (m : ℕ) : (m + 1 : ℝ)^3 * (c m)^2 ≤ 2 := by
  induction m with
  | zero => norm_num [c]
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      have h1 : c 1 = -1/2 := by norm_num [c, Ring.choose_one_right]
      norm_num [h1]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hstep := c_sq_step k hk1
      rw [Nat.cast_succ]
      have hgoal : (k + 1 : ℝ) + 1 = k + 2 := by ring
      rw [hgoal]
      linarith

private lemma abs_c_le (m : ℕ) : |c m| ≤ 2 * (m + 1 : ℝ) ^ (-3 / 2 : ℝ) := by
  have hpos : (0 : ℝ) < m + 1 := by positivity
  have hr0 : (0 : ℝ) ≤ 2 * (m + 1 : ℝ) ^ (-3 / 2 : ℝ) := by positivity
  have hprod : (m + 1 : ℝ)^3 * ((m + 1 : ℝ)^(-3/2 : ℝ))^2 = 1 := by
    rw [← Real.rpow_natCast (m + 1 : ℝ) 3,
        ← Real.rpow_natCast ((m + 1 : ℝ)^(-3/2 : ℝ)) 2,
        ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    norm_num
  have hsq : |c m| ^ 2 ≤ (2 * (m + 1 : ℝ) ^ (-3 / 2 : ℝ)) ^ 2 := by
    rw [sq_abs, mul_pow]
    have hmul := mul_le_mul_of_nonneg_left (c_sq_bound m)
      (by positivity : (0 : ℝ) ≤ ((m + 1 : ℝ)^3)⁻¹)
    have h4 : ((m + 1 : ℝ)^3)⁻¹ * ((m + 1 : ℝ)^3 * (c m)^2) = c m ^ 2 := by
      field_simp
    rw [h4] at hmul
    have hr : ((m + 1 : ℝ)^(-3/2 : ℝ))^2 = ((m + 1 : ℝ)^3)⁻¹ := by
      field_simp
      nlinarith [hprod]
    rw [← hr] at hmul
    norm_num at hmul ⊢
    nlinarith [hmul]
  nlinarith [abs_nonneg (c m), hr0]

private lemma summable_p32 : Summable (fun m : ℕ => (m + 1 : ℝ) ^ (-3 / 2 : ℝ)) := by
  have h := Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)
  have h' := (summable_nat_add_iff 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using h'

private lemma summable_c_mul_pow (t : ℝ) (ht : |t| ≤ 1) :
    Summable (fun m : ℕ => c m * t ^ m) := by
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun m : ℕ => 2 * (m + 1 : ℝ) ^ (-3 / 2 : ℝ)) (summable_p32.mul_left 2)
  filter_upwards with m
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hpow : |t| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
  calc
    |c m| * |t| ^ m ≤ (2 * (m + 1 : ℝ) ^ (-3 / 2 : ℝ)) * |t| ^ m :=
      mul_le_mul_of_nonneg_right (abs_c_le m) (by positivity)
    _ ≤ (2 * (m + 1 : ℝ) ^ (-3 / 2 : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := mul_one _

private lemma hasSum_sqrt_binom_lt (t : ℝ) (ht : |t| < 1) :
    HasSum (fun m : ℕ => c m * t ^ m) (Real.sqrt (1 - t)) := by
  have hy : (-t : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist]
    rw [show (1 : ENNReal) = ENNReal.ofReal 1 by simp,
        ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)]
    simpa [Real.dist_eq] using ht
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1/2 : ℝ))).hasSum hy
  have hterm : (fun m : ℕ => (binomialSeries ℝ (1/2 : ℝ)) m (fun _ : Fin m => -t)) =
      fun m => c m * t ^ m := by
    ext m
    rw [binomialSeries_apply, List.prod_ofFn, Fin.prod_const]
    simp only [c, smul_eq_mul]
    rw [neg_pow t m]
    ring
  rw [hterm] at h
  have he : (1 : ℝ) + (0 + -t) = 1 - t := by ring
  rw [he, ← Real.sqrt_eq_rpow] at h
  exact h

/-- Closed-interval `HasSum` for `c m * t^m`, obtained via Abel's limit theorem at `t = ±1`. -/
private lemma hasSum_c_mul_pow (t : ℝ) (ht : |t| ≤ 1) :
    HasSum (fun m : ℕ => c m * t ^ m) (Real.sqrt (1 - t)) := by
  by_cases htlt : |t| < 1
  · exact hasSum_sqrt_binom_lt t htlt
  · have ht1 : |t| = 1 := le_antisymm ht (le_of_not_gt htlt)
    have hs := summable_c_mul_pow t ht
    set L := ∑' m : ℕ, c m * t ^ m with hL
    have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt (f := fun m => c m * t ^ m) (l := L)
      hs.hasSum.tendsto_sum_nat
    have hcont : Continuous (fun x : ℝ => Real.sqrt (1 - t * x)) := by fun_prop
    have hcont_tendsto : Filter.Tendsto (fun x : ℝ => Real.sqrt (1 - t * x))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.sqrt (1 - t * 1))) :=
      (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    have heq_ev : (fun x : ℝ => ∑' m : ℕ, (c m * t ^ m) * x ^ m) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
        fun x => Real.sqrt (1 - t * x) := by
      have hIoo : Set.Ioo (0 : ℝ) 2 ∈ nhdsWithin 1 (Set.Iio 1) := by
        apply mem_nhdsWithin_of_mem_nhds
        exact isOpen_Ioo.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2)
      filter_upwards [self_mem_nhdsWithin, hIoo] with x hx1 hx0
      have hxlt : x < 1 := hx1
      have hxpos : 0 < x := hx0.1
      have htx : |t * x| < 1 := by
        rw [abs_mul, abs_of_pos hxpos, ht1]
        nlinarith
      rw [← (hasSum_sqrt_binom_lt (t * x) htx).tsum_eq]
      congr 1
      ext m
      ring
    rw [Filter.tendsto_congr' heq_ev] at habel
    have hL_eq : L = Real.sqrt (1 - t * 1) := tendsto_nhds_unique habel hcont_tendsto
    have hsum := hs.hasSum
    rw [← hL] at hsum
    rw [hL_eq] at hsum
    simpa using hsum

private lemma hasSum_coeff_of_abs_le_one (t : ℝ) (ht : |t| ≤ 1) :
    HasSum (fun n : ℕ => coeff n * t ^ n) (t ^ 2 * Real.sqrt (1 - t)) := by
  have hb := hasSum_c_mul_pow t ht
  have hmul := HasSum.mul_left (t ^ 2) hb
  have heq : (fun m : ℕ => t ^ 2 * (c m * t ^ m)) = (fun m : ℕ => coeff (m + 2) * t ^ (m + 2)) := by
    ext m
    rw [coeff_succ_succ, pow_add]
    ring
  rw [heq] at hmul
  have h2 := (hasSum_nat_add_iff (f := fun n : ℕ => coeff n * t ^ n) 2).mp hmul
  have e0 : coeff 0 * t ^ 0 = 0 := by rw [show coeff 0 = 0 from rfl, zero_mul]
  have e1 : coeff 1 * t ^ 1 = 0 := by rw [show coeff 1 = 0 from rfl, zero_mul]
  rw [show Finset.range 2 = {0, 1} from rfl, Finset.sum_insert (by simp), Finset.sum_singleton,
      e0, e1] at h2
  simpa only [add_zero] using h2

private lemma f_eq_t_sq_sqrt (x : ℝ) (_hx : 0 ≤ x) :
    f x = (1 - x)^2 * Real.sqrt (1 - (1 - x)) := by
  have h1 : (1 : ℝ) - (1 - x) = x := by ring
  rw [h1]
  unfold f
  ring

theorem p3 : p3_stmt := by
  intro x hx
  have habs : |1 - x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  have hs := hasSum_coeff_of_abs_le_one (1 - x) habs
  have hf := f_eq_t_sq_sqrt x hx.1
  exact ⟨hs.summable, hf ▸ hs⟩

theorem p3_interval : p3_interval_stmt := by
  intro x
  constructor
  · intro hsum
    by_contra hmem
    rw [Set.mem_Icc, not_and_or] at hmem
    have hmem' : x < 0 ∨ 2 < x := by
      rcases hmem with h | h
      · left; exact lt_of_not_ge h
      · right; exact lt_of_not_ge h
    have ht : 1 < |1 - x| := by
      rcases hmem' with h | h
      · rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - x)]
        linarith
      · rw [abs_of_neg (by linarith : 1 - x < 0)]
        linarith
    have hshift : Summable (fun m : ℕ => coeff (m + 2) * (1 - x) ^ (m + 2)) :=
      (summable_nat_add_iff 2).mpr hsum
    set t := 1 - x with htdef
    have htpos : 0 < |t| := lt_trans zero_lt_one ht
    set u : ℕ → ℝ := fun m => |c m * t ^ (m + 2)| with hudef
    have hu_pos (m : ℕ) : 0 < u m := by
      rw [hudef]
      simp only
      apply abs_pos.mpr
      apply mul_ne_zero (c_ne_zero m)
      exact pow_ne_zero _ (abs_ne_zero.mp (ne_of_gt (lt_trans zero_lt_one ht)))
    obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, 2 ≤ M ∧ (|t| + 1) ≤ (M : ℝ) * (|t| - 1) := by
      obtain ⟨N, hN⟩ := exists_nat_ge ((|t| + 1) / (|t| - 1))
      refine ⟨max N 2, le_max_right _ _, ?_⟩
      have hN2 : (N : ℝ) ≤ (max N 2 : ℕ) := by exact_mod_cast le_max_left N 2
      have hdiv : (|t| + 1) / (|t| - 1) ≤ (N : ℝ) := hN
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < |t| - 1)] at hdiv
      nlinarith
    have hmono : ∀ m, M ≤ m → u m ≤ u (m + 1) := by
      intro m hm
      have hmM : (M : ℝ) ≤ m := by exact_mod_cast hm
      have hmulM : (|t| + 1) ≤ (m : ℝ) * (|t| - 1) :=
        hM2.trans (mul_le_mul_of_nonneg_right hmM (by linarith))
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hM1 hm
      have hkey : (m : ℝ) + 1 ≤ (m - 1/2) * |t| := by nlinarith
      have hcabs : (m + 1 : ℝ) * |c (m + 1)| = (m - 1 / 2) * |c m| := by
        rw [← abs_of_pos (by linarith : (0 : ℝ) < m + 1), ← abs_mul, c_rec m,
            abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (m : ℝ) - 1 / 2)]
      rw [hudef]
      simp only
      apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < m + 1)
      calc
        (m + 1 : ℝ) * |c m * t ^ (m + 2)| = |c m| * |t| ^ (m + 2) * ((m : ℝ) + 1) := by
          rw [abs_mul, abs_pow]; ring
        _ ≤ |c m| * |t| ^ (m + 2) * ((m - 1/2) * |t|) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = ((m - 1/2) * |c m|) * |t| ^ (m + 3) := by ring
        _ = (m + 1 : ℝ) * |c (m + 1) * t ^ (m + 1 + 2)| := by
          rw [abs_mul, abs_pow]
          have hpow : |t| ^ (m + 3) = |t| ^ (m + 1 + 2) := by congr 1
          rw [hpow]
          linear_combination -(|t| ^ (m + 1 + 2)) * hcabs
    have hge : ∀ m, M ≤ m → u M ≤ u m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact le_of_eq rfl
      | succ n hn ih => exact ih.trans (hmono n hn)
    have hts : Filter.Tendsto u Filter.atTop (nhds 0) := by
      have h0 := hshift.tendsto_atTop_zero
      have hnorm := h0.norm
      rw [norm_zero] at hnorm
      apply Filter.Tendsto.congr' ?_ hnorm
      filter_upwards with m
      rw [Real.norm_eq_abs]
      simp only [hudef, coeff_succ_succ]
    have hlt := hts.eventually (gt_mem_nhds (hu_pos M))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlt
    have h1 := hN (max N M) (le_max_left _ _)
    have h2 := hge (max N M) (le_max_right _ _)
    linarith
  · exact fun hx => (p3 x hx).1

end

end awesome_exams.ma203a.final.y2022_fall_a.p3
