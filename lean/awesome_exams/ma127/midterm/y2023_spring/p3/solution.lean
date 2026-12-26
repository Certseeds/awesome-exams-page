module

public import awesome_exams.ma127.midterm.y2023_spring.p3.statement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2023_spring.p3

open Filter
open scoped Topology

@[expose] public section

private noncomputable def b3 (n : ℕ) : ℝ :=
  Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)

private lemma b3_nonneg (n : ℕ) : 0 ≤ b3 n := by
  unfold b3
  have hm : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  exact div_nonneg (Real.log_nonneg hm) (by positivity)

private lemma b3_le_one (n : ℕ) : b3 n ≤ 1 := by
  unfold b3
  have hmpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hmpos
  have hdiv : Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
      (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hlog hmpos.le
  have hle : (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hmpos]
    linarith
  linarith

private lemma tendsto_b3_zero : Tendsto b3 atTop (𝓝 0) := by
  have hdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hcast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have h := hdiv.comp hcast
  unfold b3
  simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h

private lemma b3_antitone_of_two_le (n : ℕ) (hn : 2 ≤ n) : b3 (n + 1) ≤ b3 n := by
  have hm_ge : Real.exp 1 ≤ ((n + 1 : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ n + 1)
    linarith [Real.exp_one_lt_three]
  have hm1_ge : Real.exp 1 ≤ ((n + 2 : ℕ) : ℝ) := by
    have h4 : (4 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 4 ≤ n + 2)
    linarith [Real.exp_one_lt_three]
  have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ (n + 1)
  have h := Real.log_div_self_antitoneOn hm_ge hm1_ge hle
  simpa [b3, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc] using h

private lemma b3_lower_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ b3 n := by
  have hm3 : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 3 ≤ n + 1)
  have hmpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog1 : (1 : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le hmpos]
    linarith [Real.exp_one_lt_three]
  unfold b3
  exact div_le_div_of_nonneg_right hlog1 hmpos.le

private lemma b3_lower_shift (n : ℕ) :
    (1 : ℝ) / ((n + 3 : ℕ) : ℝ) ≤ b3 (n + 2) := by
  have h := b3_lower_of_two_le (n + 2) (by omega)
  have hcast : ((n + 2 + 1 : ℕ) : ℝ) = ((n + 3 : ℕ) : ℝ) := by
    rw [show n + 2 + 1 = n + 3 by omega]
  simpa [hcast] using h

private lemma abs_term3_zero (n : ℕ) : |term3 0 n| = b3 n := by
  have h : term3 0 n = b3 n * (-1 : ℝ) ^ (n + 1) := by
    unfold term3 b3
    rw [show (0 : ℝ) - 1 = (-1 : ℝ) by norm_num]
  rw [h, abs_mul, abs_of_nonneg (b3_nonneg n), abs_pow, abs_neg, abs_one, one_pow, mul_one]

private lemma term3_two (n : ℕ) : term3 2 n = b3 n := by
  unfold term3 b3
  norm_num

private lemma term3_abs_lt_one_summable {x : ℝ} (hx : |x - 1| < 1) :
    Summable (fun n : ℕ => |term3 x n|) := by
  have hbase : Summable (fun n : ℕ => |x - 1| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg _) hx
  have hgeo : Summable (fun n : ℕ => |x - 1| ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hbase
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) ?_ hgeo
  intro n
  have hterm : |term3 x n| = b3 n * |x - 1| ^ (n + 1) := by
    have h : term3 x n = b3 n * (x - 1) ^ (n + 1) := rfl
    rw [h, abs_mul, abs_of_nonneg (b3_nonneg n), abs_pow]
  rw [hterm]
  calc
    b3 n * |x - 1| ^ (n + 1) ≤ 1 * |x - 1| ^ (n + 1) :=
      mul_le_mul_of_nonneg_right (b3_le_one n) (pow_nonneg (abs_nonneg _) _)
    _ = |x - 1| ^ (n + 1) := one_mul _

private lemma conditional_summable_iff {f : ℕ → ℝ} :
    Summable f (SummationFilter.conditional ℕ) ↔
      ∃ L : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 L) := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff] at hL
    simpa [Function.comp_def] using hL
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff]
    simpa [Function.comp_def] using hL

private lemma conditional_summable_nat_add_iff {f : ℕ → ℝ} (k : ℕ) :
    Summable f (SummationFilter.conditional ℕ) ↔
      Summable (fun n : ℕ => f (n + k)) (SummationFilter.conditional ℕ) := by
  rw [conditional_summable_iff, conditional_summable_iff]
  constructor
  · rintro ⟨L, hL⟩
    have hshift : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + k), f i) atTop (𝓝 L) :=
      (Filter.tendsto_add_atTop_iff_nat k).mpr hL
    have hT : Tendsto
        (fun n : ℕ => (∑ i ∈ Finset.range (n + k), f i) - ∑ i ∈ Finset.range k, f i)
        atTop (𝓝 (L - ∑ i ∈ Finset.range k, f i)) :=
      hshift.sub_const _
    have hTeq : (fun n : ℕ => (∑ i ∈ Finset.range (n + k), f i) -
        ∑ i ∈ Finset.range k, f i) =
        fun n : ℕ => ∑ i ∈ Finset.range n, f (i + k) := by
      funext n
      rw [Nat.add_comm n k]
      rw [Finset.sum_range_add_sub_sum_range f k n]
      congr 1
      funext i
      rw [Nat.add_comm k i]
    rw [hTeq] at hT
    exact ⟨L - ∑ i ∈ Finset.range k, f i, hT⟩
  · rintro ⟨M, hM⟩
    have hplus : Tendsto
        (fun n : ℕ => (∑ i ∈ Finset.range n, f (i + k)) + ∑ i ∈ Finset.range k, f i)
        atTop (𝓝 (M + ∑ i ∈ Finset.range k, f i)) :=
      hM.add_const _
    have hcongr : (fun n : ℕ => (∑ i ∈ Finset.range n, f (i + k)) +
        ∑ i ∈ Finset.range k, f i) =
        fun n : ℕ => ∑ i ∈ Finset.range (n + k), f i := by
      funext n
      have h := Finset.sum_range_add f k n
      rw [Nat.add_comm n k, h, add_comm]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by rw [Nat.add_comm k i])
    have hSeq : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + k), f i)
        atTop (𝓝 (M + ∑ i ∈ Finset.range k, f i)) :=
      Filter.Tendsto.congr (fun n => congrFun hcongr n) hplus
    exact ⟨M + ∑ i ∈ Finset.range k, f i, (Filter.tendsto_add_atTop_iff_nat k).mp hSeq⟩

private lemma conditional_tendsto_zero {f : ℕ → ℝ}
    (h : Summable f (SummationFilter.conditional ℕ)) : Tendsto f atTop (𝓝 0) := by
  rcases (conditional_summable_iff).mp h with ⟨L, hL⟩
  have hshift : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) atTop (𝓝 L) := by
    have h' := hL.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using h'
  have hsub : Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.range (n + 1), f i) - (∑ i ∈ Finset.range n, f i))
      atTop (𝓝 (L - L)) :=
    hshift.sub hL
  have hlim : L - L = (0 : ℝ) := by ring
  rw [hlim] at hsub
  refine Filter.Tendsto.congr (fun n => ?_) hsub
  rw [Finset.sum_range_succ]
  ring

private lemma conditional_summable_to_unconditional_of_nonneg {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n)
    (hsum : Summable f (SummationFilter.conditional ℕ)) : Summable f := by
  rcases (conditional_summable_iff).mp hsum with ⟨L, hL⟩
  have hmono : Monotone (fun n : ℕ => ∑ i ∈ Finset.range n, f i) := by
    refine monotone_nat_of_le_succ (fun n => ?_)
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hf n)
  have hle : ∀ n, ∑ i ∈ Finset.range n, f i ≤ L := by
    intro n
    have ev : ∀ᶠ m in atTop, (∑ i ∈ Finset.range n, f i) ≤
        (∑ i ∈ Finset.range m, f i) := by
      filter_upwards [Filter.eventually_ge_atTop n] with m hm
      exact hmono hm
    exact ge_of_tendsto hL ev
  exact summable_of_sum_range_le hf hle

private lemma not_tendsto_zero_of_abs_gt_one (x : ℝ) (hx : 1 < |x - 1|) :
    ¬ Tendsto (fun n : ℕ => term3 x n) atTop (𝓝 0) := by
  intro hterm
  let r : ℝ := |x - 1|
  have hr1 : 1 < r := hx
  have hrpos : 0 < r := lt_trans zero_lt_one hr1
  have hq_abs : |r⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr hrpos)]
    exact inv_lt_one_of_one_lt₀ hr1
  have hbase : Tendsto (fun m : ℕ => (m : ℝ) ^ 1 * (r⁻¹) ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hq_abs
  have hshift : Tendsto
      (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (r⁻¹) ^ (n + 1)) atTop (𝓝 0) := by
    have h := hbase.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, pow_one] using h
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (((n + 1 : ℕ) : ℝ) * (r⁻¹) ^ (n + 1)) := by
    refine Filter.Eventually.of_forall (fun n => ?_)
    have hmpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hqpos : 0 < r⁻¹ := inv_pos.mpr hrpos
    positivity
  have hgt : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (r⁻¹) ^ (n + 1))
      atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hshift, hpos⟩
  have hinv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) * (r⁻¹) ^ (n + 1))⁻¹)
      atTop atTop :=
    hgt.inv_tendsto_nhdsGT_zero
  have heq : (fun n : ℕ => (((n + 1 : ℕ) : ℝ) * (r⁻¹) ^ (n + 1))⁻¹) =
      fun n : ℕ => r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
    funext n
    have hmpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [mul_inv_rev, inv_pow, inv_inv, div_eq_mul_inv, mul_comm]
  rw [heq] at hinv
  have hge_r : Tendsto (fun n : ℕ => r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop atTop := hinv
  have habs : Tendsto (fun n : ℕ => |term3 x n|) atTop (𝓝 0) := by
    have h := hterm.norm
    simpa [Real.norm_eq_abs] using h
  have hlower : ∀ᶠ n : ℕ in atTop, r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ |term3 x n| := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hb := b3_lower_of_two_le n hn
    have hmpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hterm : |term3 x n| = b3 n * r ^ (n + 1) := by
      have h : term3 x n = b3 n * (x - 1) ^ (n + 1) := rfl
      rw [h, abs_mul, abs_of_nonneg (b3_nonneg n), abs_pow]
    rw [hterm]
    have hrpow_nonneg : 0 ≤ r ^ (n + 1) := pow_nonneg (le_of_lt hrpos) _
    have h := mul_le_mul_of_nonneg_right hb hrpow_nonneg
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hge1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ |term3 x n| := by
    have h1 := hge_r.eventually_ge_atTop (1 : ℝ)
    exact (h1.and hlower).mono (fun n hn => le_trans hn.1 hn.2)
  have hle_half := habs.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  rcases (hge1.and hle_half).exists with ⟨n, hn1, hn2⟩
  linarith

private lemma not_summable_b3 : ¬ Summable b3 := by
  intro hsum
  have hshift : Summable (fun n : ℕ => b3 (n + 2)) :=
    (summable_nat_add_iff 2).mpr hsum
  have hharm_not : ¬ Summable (fun n : ℕ => 1 / ((n + 3 : ℕ) : ℝ)) := by
    intro hh
    have hbase : Summable (fun n : ℕ => 1 / (n : ℝ)) :=
      (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 3).mp hh
    exact Real.not_summable_one_div_natCast hbase
  have hharm : Summable (fun n : ℕ => 1 / ((n + 3 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hshift
    intro n
    exact b3_lower_shift n
  exact hharm_not hharm

private lemma conditional_summable_term3_zero :
    Summable (fun n : ℕ => term3 0 n) (SummationFilter.conditional ℕ) := by
  have hmono : Monotone (fun k : ℕ => -b3 (k + 2)) := by
    refine monotone_nat_of_le_succ (fun k => ?_)
    have h := b3_antitone_of_two_le (k + 2) (by omega)
    linarith
  have hzero : Tendsto (fun k : ℕ => -b3 (k + 2)) atTop (𝓝 0) := by
    have h := (tendsto_b3_zero.comp (Filter.tendsto_add_atTop_nat 2)).neg
    simpa [Function.comp_def] using h
  rcases Monotone.tendsto_alternating_series_of_tendsto_zero hmono hzero with ⟨l, hl⟩
  have hTail : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, term3 0 (i + 2))
      atTop (𝓝 l) := by
    refine Filter.Tendsto.congr (fun n => ?_) hl
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hsign : (-1 : ℝ) ^ (i + 3) = -(-1) ^ i := by
      rw [show i + 3 = i + 1 + 1 + 1 by ring, pow_add, pow_add, pow_add]
      norm_num
    unfold term3 b3
    rw [show (0 : ℝ) - 1 = (-1 : ℝ) by norm_num, hsign]
    ring
  have hTailSummable : Summable (fun n : ℕ => term3 0 (n + 2))
      (SummationFilter.conditional ℕ) :=
    conditional_summable_iff.mpr ⟨l, hTail⟩
  exact (conditional_summable_nat_add_iff (f := fun n : ℕ => term3 0 n) 2).mpr hTailSummable

theorem p3_1 : p3_1_stmt := by
  intro x
  constructor
  · intro hsum
    by_contra hbad
    have hcases : x < 0 ∨ 2 ≤ x := by
      by_contra h
      have h1 : ¬ x < 0 := fun hx => h (Or.inl hx)
      have h2 : ¬ 2 ≤ x := fun hx => h (Or.inr hx)
      exact hbad ⟨le_of_not_gt h1, lt_of_not_ge h2⟩
    rcases hcases with hxneg | hxge2
    · have hx : 1 < |x - 1| := by
        rw [abs_of_neg (by linarith)]
        linarith
      exact not_tendsto_zero_of_abs_gt_one x hx (conditional_tendsto_zero hsum)
    · rcases (eq_or_lt_of_le hxge2) with rfl | hxgt2
      · have hnonneg : ∀ n, 0 ≤ term3 2 n := by
          intro n
          rw [term3_two]
          exact b3_nonneg n
        have huncond := conditional_summable_to_unconditional_of_nonneg hnonneg hsum
        have hfun : term3 2 = b3 := funext term3_two
        rw [hfun] at huncond
        exact not_summable_b3 huncond
      · have hx : 1 < |x - 1| := by
          rw [abs_of_pos (by linarith)]
          linarith
        exact not_tendsto_zero_of_abs_gt_one x hx (conditional_tendsto_zero hsum)
  · rintro ⟨hx0, hx2⟩
    rcases hx0.eq_or_lt with rfl | hxpos
    · exact conditional_summable_term3_zero
    · have hxabs : |x - 1| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      have habs := term3_abs_lt_one_summable (x := x) hxabs
      have huncond : Summable (fun n : ℕ => term3 x n) := by
        apply Summable.of_norm
        simpa [Real.norm_eq_abs] using habs
      exact huncond.mono_filter SummationFilter.le_atTop

theorem p3_2 : p3_2_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx0 hx2
    have hxabs : |x - 1| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    exact term3_abs_lt_one_summable (x := x) hxabs
  · intro h
    have hfun : (fun n : ℕ => |term3 0 n|) = b3 := funext abs_term3_zero
    rw [hfun] at h
    exact not_summable_b3 h
  · exact conditional_summable_term3_zero
  · intro h
    have hnonneg : ∀ n, 0 ≤ term3 2 n := by
      intro n
      rw [term3_two]
      exact b3_nonneg n
    have huncond := conditional_summable_to_unconditional_of_nonneg hnonneg h
    have hfun : term3 2 = b3 := funext term3_two
    rw [hfun] at huncond
    exact not_summable_b3 huncond

end

end awesome_exams.ma127.midterm.y2023_spring.p3
