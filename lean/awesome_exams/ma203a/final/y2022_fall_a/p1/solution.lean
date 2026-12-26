module

public import awesome_exams.ma203a.final.y2022_fall_a.p1.statement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p1

@[expose] public section

open Filter Topology Real

/-- 若 `0 < R` 且对所有满足 `|x| < R` 的实数 `x` 级数绝对收敛，则 `ofReal R ≤ convRadius c`。 -/
private lemma le_convRadius_of_summable {c : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : ∀ x : ℝ, |x| < R → Summable (fun n : ℕ => ‖c n * x ^ n‖)) :
    ENNReal.ofReal R ≤ convRadius c := by
  apply le_sSup
  intro x hx
  exact h x ((ENNReal.ofReal_lt_ofReal_iff hR).mp hx)

/-- 反向：若对所有满足 `R < |y|` 的实数 `y` 级数不绝对收敛，则 `convRadius c ≤ ofReal R`。 -/
private lemma convRadius_le_of_not_summable {c : ℕ → ℝ} {R : ℝ}
    (h : ∀ y : ℝ, R < |y| → ¬Summable (fun n : ℕ => ‖c n * y ^ n‖)) :
    convRadius c ≤ ENNReal.ofReal R := by
  apply sSup_le
  intro r hr
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy0, hRy, hyr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hcon
  have hy_pos : 0 < y := by
    by_contra hy
    push Not at hy
    rw [ENNReal.ofReal_of_nonpos hy] at hRy
    exact not_lt.mpr bot_le hRy
  have hRyle : R < y := (ENNReal.ofReal_lt_ofReal_iff hy_pos).mp hRy
  have hx : ENNReal.ofReal |y| < r := by
    rwa [abs_of_pos hy_pos]
  exact h y (by rwa [abs_of_pos hy_pos]) (hr y hx)

/-- 对任意 `n ≥ 3`，`1 < log n`。 -/
private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hlog3 : Real.log (Real.exp 1) < Real.log 3 :=
    Real.log_lt_log (Real.exp_pos 1) he
  rw [Real.log_exp] at hlog3
  exact lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) h3)

/-- `|log n| ≤ n`。 -/
private lemma abs_log_le_self (n : ℕ) : |Real.log n| ≤ (n : ℝ) := by
  match n with
  | 0 => simp
  | (m + 1) =>
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h1 : Real.log ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have h2 : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
    rw [abs_of_nonneg h2]
    exact h1

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt
  have hlow : (1 : ENNReal) ≤ convRadius coeff1 := by
    have h := le_convRadius_of_summable (c := coeff1) (R := 1) one_pos (by
      intro x hx
      have hx0 : 0 ≤ |x| := abs_nonneg x
      obtain ⟨ρ, hρ0, hxρ, hρ1⟩ : ∃ ρ : ℝ, 0 < ρ ∧ |x| < ρ ∧ ρ < 1 := by
        rcases eq_or_lt_of_le hx0 with h0 | h0
        · exact ⟨1/2, by norm_num, by rw [← h0]; norm_num, by norm_num⟩
        · exact ⟨(1 + |x|)/2, by linarith, by linarith, by linarith⟩
      have hgeom : Summable (fun n : ℕ => (n : ℝ) * (ρ ^ n)) := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ)
          (by rw [norm_eq_abs, abs_of_pos hρ0]; exact hρ1)
      apply Summable.of_nonneg_of_le (f := fun n : ℕ => (n : ℝ) * ρ ^ n)
        (fun n => norm_nonneg _) _ hgeom
      intro n
      simp only [coeff1, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc |Real.log n| * |x| ^ n ≤ (n : ℝ) * |x| ^ n := by
            apply mul_le_mul_of_nonneg_right (abs_log_le_self n) (pow_nonneg hx0 n)
        _ ≤ (n : ℝ) * ρ ^ n := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
            exact pow_le_pow_left₀ hx0 hxρ.le n)
    simpa using h
  have hupp : convRadius coeff1 ≤ (1 : ENNReal) := by
    have hR := convRadius_le_of_not_summable (c := coeff1) (R := 1) (by
      intro y hy hsumm
      have hnorm : (1 : ℝ) < |y| := hy
      have hzero := hsumm.tendsto_atTop_zero
      have htop : Tendsto (fun n : ℕ => ‖coeff1 n * y ^ n‖) atTop atTop := by
        apply Filter.tendsto_atTop_mono' atTop _ (tendsto_pow_atTop_atTop_of_one_lt hnorm)
        filter_upwards [eventually_ge_atTop 3] with n hn
        have hl1 : 1 ≤ |Real.log n| := by
          rw [abs_of_nonneg (by linarith [one_lt_log_of_three_le hn])]
          exact le_of_lt (one_lt_log_of_three_le hn)
        calc |y| ^ n = 1 * |y| ^ n := by ring
          _ ≤ |Real.log n| * |y| ^ n := by
              apply mul_le_mul_of_nonneg_right hl1 (pow_nonneg (abs_nonneg y) n)
          _ = ‖coeff1 n * y ^ n‖ := by
              simp only [coeff1, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
                one_pow, one_mul]
      exact not_tendsto_atTop_of_tendsto_nhds hzero htop)
    simpa using hR
  exact le_antisymm hupp hlow

/-- `coeff2` 在 `k = 3n+4`（即原题 `n' = n+1`）处的取值化简。 -/
private lemma coeff2_at_3n4 {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    ‖coeff2 a (3 * n + 4) * x ^ (3 * n + 4)‖ =
      (a * |x| ^ 4) * (a * |x| ^ 3) ^ n := by
  have hidx : (3 * n + 4 - 1) / 3 = n + 1 := by omega
  have hcond : (3 * n + 4) % 3 = 1 ∧ 4 ≤ 3 * n + 4 := by omega
  simp only [coeff2, ite_eq_left hcond, hidx, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ha]
  rw [mul_pow, ← pow_mul, pow_add, pow_mul]
  ring

private lemma coeff2_eq_zero_outside {a : ℝ} (k : ℕ) (hk : k ∉ Set.range (fun n : ℕ => 3 * n + 4)) :
    coeff2 a k = 0 := by
  by_cases hc : k % 3 = 1 ∧ 4 ≤ k
  · have h1 := hc.1
    have h2 := hc.2
    exact False.elim (hk ⟨k / 3 - 1, by
      change 3 * (k / 3 - 1) + 4 = k
      omega⟩)
  · simp [coeff2, hc]

theorem p1_2 : p1_2_stmt := by
  unfold p1_2_stmt
  intro a ha
  have hr0 : 0 < a ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos ha _
  have hcube : (a ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) = a⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    rw [show -(1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg ha.le, Real.rpow_one]
  rw [ENNReal.ofReal_rpow_of_pos ha]
  apply le_antisymm
  · apply convRadius_le_of_not_summable (c := coeff2 a)
    intro y hy hsumm
    -- |y| > r0 => |y|^3 > r0^3 = a⁻¹ => a*|y|^3 > 1
    have hq : 1 < a * |y| ^ 3 := by
      have hy3 : (a ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) < |y| ^ 3 :=
        (pow_lt_pow_iff_left₀ hr0.le (abs_nonneg y) (by norm_num : (3:ℕ) ≠ 0)).mpr hy
      rw [hcube] at hy3
      have := mul_lt_mul_of_pos_left hy3 ha
      rwa [mul_inv_cancel₀ ha.ne'] at this
    have hsub := hsumm.comp_injective (i := fun n : ℕ => 3 * n + 4) (by
      intro m n hmn
      change 3 * m + 4 = 3 * n + 4 at hmn
      omega)
    have htop : Tendsto (fun n : ℕ => ‖coeff2 a (3 * n + 4) * y ^ (3 * n + 4)‖) atTop atTop := by
      simp_rw [coeff2_at_3n4 ha]
      exact (tendsto_pow_atTop_atTop_of_one_lt hq).const_mul_atTop
        (by have hpos : (0 : ℝ) < |y| := lt_trans hr0 hy; positivity)
    exact not_tendsto_atTop_of_tendsto_nhds hsub.tendsto_atTop_zero htop
  · apply le_convRadius_of_summable (c := coeff2 a) hr0
    intro x hx
    have hq : a * |x| ^ 3 < 1 := by
      have hx3 : |x| ^ 3 < (a ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) :=
        (pow_lt_pow_iff_left₀ (abs_nonneg x) hr0.le (by norm_num : (3:ℕ) ≠ 0)).mpr hx
      rw [hcube] at hx3
      have := mul_lt_mul_of_pos_left hx3 ha
      rwa [mul_inv_cancel₀ ha.ne'] at this
    have hsub : Summable (fun n : ℕ => ‖coeff2 a (3 * n + 4) * x ^ (3 * n + 4)‖) := by
      simp_rw [coeff2_at_3n4 ha]
      exact (summable_geometric_of_lt_one (by positivity) hq).mul_left (a * |x| ^ 4)
    have hinj : Function.Injective (fun n : ℕ => 3 * n + 4) := by
      intro m n hmn
      change 3 * m + 4 = 3 * n + 4 at hmn
      omega
    exact (hinj.summable_iff (f := fun k : ℕ => ‖coeff2 a k * x ^ k‖)
      (fun k hk => by rw [coeff2_eq_zero_outside k hk, zero_mul, norm_zero])).mp hsub

/-- `sin(1/2^n) / (1/2^n)` 收敛于 `1`。 -/
private lemma tendsto_two_pow_sin :
    Tendsto (fun n : ℕ => Real.sin (1 / (2 : ℝ) ^ n) / (1 / (2 : ℝ) ^ n)) atTop (𝓝 1) := by
  apply Real.tendsto_sin_div_nhdsNE_zero.comp
  rw [tendsto_nhdsWithin_iff]
  constructor
  · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  · exact Filter.Eventually.of_forall (fun n =>
      ne_of_gt (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ n))

theorem p1_3 : p1_3_stmt := by
  unfold p1_3_stmt
  have hlow : (2 : ENNReal) ≤ convRadius coeff3 := by
    have h := le_convRadius_of_summable (c := coeff3) (R := 2) (by norm_num) (by
      intro x hx
      have hx0 : 0 ≤ |x| := abs_nonneg x
      have hgeom : Summable (fun n : ℕ => (|x| / 2) ^ n) :=
        summable_geometric_of_lt_one (by positivity) (by linarith)
      apply Summable.of_nonneg_of_le (f := fun n : ℕ => (|x| / 2) ^ n)
        (fun n => norm_nonneg _) _ hgeom
      intro n
      have hy : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
      have hy2 : 1 / (2 : ℝ) ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
      have hsin : Real.sin (1 / (2 : ℝ) ^ n) ≤ 1 / (2 : ℝ) ^ n := Real.sin_le hy.le
      have hsin0 : 0 ≤ Real.sin (1 / (2 : ℝ) ^ n) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hy.le (by linarith [Real.pi_gt_three])
      simp only [coeff3, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hsin0]
      have hmul := mul_le_mul_of_nonneg_right hsin (pow_nonneg hx0 n)
      have heq : (1 / (2 : ℝ) ^ n) * |x| ^ n = (|x| / 2) ^ n := by
        rw [div_pow]
        simp only [div_eq_mul_inv]
        ring
      rwa [heq] at hmul)
    simpa using h
  have hupp : convRadius coeff3 ≤ (2 : ENNReal) := by
    have hR := convRadius_le_of_not_summable (c := coeff3) (R := 2) (by
      intro y hy hsumm
      have hq : (1 : ℝ) < |y| / 2 := by linarith
      have hzero := hsumm.tendsto_atTop_zero
      have htop : Tendsto (fun n : ℕ => ‖coeff3 n * y ^ n‖) atTop atTop := by
        have hmul := Filter.Tendsto.pos_mul_atTop (C := 1) (by norm_num)
          tendsto_two_pow_sin (tendsto_pow_atTop_atTop_of_one_lt hq)
        -- (sin(1/2^n) / (1/2^n)) * (|y|/2)^n → ∞
        have heq :
            (fun n : ℕ => (Real.sin (1 / (2 : ℝ) ^ n) / (1 / (2 : ℝ) ^ n)) * (|y| / 2) ^ n)
              =ᶠ[atTop] (fun n : ℕ => ‖coeff3 n * y ^ n‖) := by
          apply Filter.Eventually.of_forall
          intro n
          have hy : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
          have hy2 : 1 / (2 : ℝ) ^ n ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
          have hsin0 : 0 ≤ Real.sin (1 / (2 : ℝ) ^ n) :=
            Real.sin_nonneg_of_nonneg_of_le_pi hy.le (by linarith [Real.pi_gt_three])
          simp only [coeff3, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hsin0]
          have hinv : (1 / (2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ n := by rw [one_div, inv_inv]
          rw [div_eq_mul_inv, hinv, div_pow]
          calc Real.sin (1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n * (|y| ^ n / 2 ^ n)
              = Real.sin (1 / (2 : ℝ) ^ n) * |y| ^ n * ((2 : ℝ) ^ n / 2 ^ n) := by ring
            _ = Real.sin (1 / (2 : ℝ) ^ n) * |y| ^ n := by rw [div_self (by positivity)]; ring
        exact hmul.congr' heq
      exact not_tendsto_atTop_of_tendsto_nhds hzero htop)
    simpa using hR
  exact le_antisymm hupp hlow

end

end awesome_exams.ma203a.final.y2022_fall_a.p1
