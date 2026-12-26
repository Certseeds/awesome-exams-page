module

public import awesome_exams.ma127.midterm.y2019_spring.p4.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p4

open Filter
open scoped Topology

@[expose] public section

private lemma hasSum_conditional_iff_range {f : ℕ → ℝ} {l : ℝ} :
    HasSum f l (SummationFilter.conditional ℕ) ↔
      Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  simp [Function.comp_def]

private lemma tendsto_partial_of_conditional {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := hf
  exact ⟨l, hasSum_conditional_iff_range.mp hl⟩

private lemma summable_conditional_of_partial {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l)) :
    Summable f (SummationFilter.conditional ℕ) :=
  ⟨l, hasSum_conditional_iff_range.mpr h⟩

private lemma tendsto_terms_zero_of_conditional {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    Tendsto f atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨l, hl⟩ := tendsto_partial_of_conditional hf
  have hshift : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) atTop (𝓝 l) :=
    (tendsto_add_atTop_iff_nat 1).mpr hl
  have hdiff := hshift.sub hl
  have hfun : (fun n : ℕ => f n) =
      fun n : ℕ => (∑ i ∈ Finset.range (n + 1), f i) -
        (∑ i ∈ Finset.range n, f i) := by
    funext n
    rw [Finset.sum_range_succ]
    ring
  change Tendsto (fun n : ℕ => f n) atTop (𝓝 (0 : ℝ))
  rw [hfun]
  simpa using hdiff

private noncomputable def D4 (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1)

private noncomputable def u4 (n : ℕ) : ℝ := 1 / D4 n

private lemma D4_pos (n : ℕ) : 0 < D4 n := by
  unfold D4
  positivity

private lemma D4_ge_one (n : ℕ) : 1 ≤ D4 n := by
  unfold D4
  calc
    (1 : ℝ) = Real.sqrt 1 := by rw [Real.sqrt_one]
    _ ≤ Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
      apply Real.sqrt_le_sqrt
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      nlinarith [sq_nonneg (n : ℝ)]

private lemma D4_le_succ (n : ℕ) : D4 n ≤ ((n + 1 : ℕ) : ℝ) := by
  unfold D4
  have hq : (n : ℝ) ^ 2 + (n : ℝ) + 1 ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := by
    push_cast
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith [hn0]
  calc
    Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1)
        ≤ Real.sqrt ((((n + 1 : ℕ) : ℝ)) ^ 2) := Real.sqrt_le_sqrt hq
    _ = ((n + 1 : ℕ) : ℝ) := Real.sqrt_sq (by positivity)

private lemma D4_ge_n (n : ℕ) : (n : ℝ) ≤ D4 n := by
  unfold D4
  calc
    (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
      apply Real.sqrt_le_sqrt
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      nlinarith [hn0]

private lemma term4_abs_eq (x : ℝ) (n : ℕ) :
    |term4 x n| = |2 * x| ^ n / D4 n := by
  unfold term4 D4
  have hDpos : 0 < Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by positivity
  rw [abs_div, abs_of_pos hDpos, abs_mul, abs_mul]
  have hneg : |(-1 : ℝ) ^ (n + 1)| = 1 := by
    rw [abs_pow]
    norm_num
  have htwo : |(2 : ℝ) ^ n| = (2 : ℝ) ^ n := by
    rw [abs_pow]
    norm_num
  have hxpow : |x ^ n| = |x| ^ n := abs_pow x n
  rw [hneg, htwo, hxpow, one_mul]
  have hmul : (2 : ℝ) ^ n * |x| ^ n = |2 * x| ^ n := by
    rw [← mul_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hmul]

private lemma u4_nonneg (n : ℕ) : 0 ≤ u4 n := by
  unfold u4
  exact div_nonneg zero_le_one (le_of_lt (D4_pos n))

private lemma u4_pos (n : ℕ) : 0 < u4 n := by
  unfold u4
  exact one_div_pos.mpr (D4_pos n)

private lemma u4_antitone : Antitone u4 := by
  intro a b hab
  unfold u4
  have hq : (a : ℝ) ^ 2 + (a : ℝ) + 1 ≤ (b : ℝ) ^ 2 + (b : ℝ) + 1 := by
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    nlinarith [mul_nonneg (sub_nonneg.mpr hab') (by positivity :
      (0 : ℝ) ≤ (b : ℝ) + (a : ℝ) + 1)]
  have hpos : 0 < D4 a := D4_pos a
  have hle : D4 a ≤ D4 b := Real.sqrt_le_sqrt hq
  exact one_div_le_one_div_of_le hpos hle

private lemma u4_tendsto_zero : Tendsto u4 atTop (𝓝 (0 : ℝ)) := by
  have hle : ∀ n : ℕ, u4 n ≤ (2 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    unfold u4
    have hhalf_pos : 0 < ((n : ℝ) + 1) / 2 := by positivity
    have hhalf_le : ((n : ℝ) + 1) / 2 ≤ D4 n := by
      unfold D4
      calc
        ((n : ℝ) + 1) / 2 = Real.sqrt ((((n : ℝ) + 1) / 2) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
          apply Real.sqrt_le_sqrt
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
          nlinarith [sq_nonneg (n : ℝ)]
    have hrec : (1 : ℝ) / D4 n ≤ 1 / (((n : ℝ) + 1) / 2) :=
      one_div_le_one_div_of_le hhalf_pos hhalf_le
    calc
      (1 : ℝ) / D4 n ≤ 1 / (((n : ℝ) + 1) / 2) := hrec
      _ = (2 : ℝ) / ((n : ℝ) + 1) := by field_simp
  have h0 : ∀ n : ℕ, 0 ≤ u4 n := u4_nonneg
  have hinv : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
    convert h using 1
    · funext n
      ring
    · simp
  exact squeeze_zero h0 hle hinv

private lemma absSeries4_of_abs_lt_half {x : ℝ} (hx : |x| < (1 / 2 : ℝ)) :
    absSeries4 x := by
  unfold absSeries4
  have ht : |2 * x| < 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hgeom : Summable (fun n : ℕ => |2 * x| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg _) ht
  have hle : ∀ n : ℕ, |term4 x n| ≤ |2 * x| ^ n := by
    intro n
    rw [term4_abs_eq]
    have hpow0 : 0 ≤ |2 * x| ^ n := pow_nonneg (abs_nonneg _) n
    exact div_le_self hpow0 (D4_ge_one n)
  exact Summable.of_nonneg_of_le (fun n => abs_nonneg _) hle hgeom

private lemma series4_of_abs_lt_half {x : ℝ} (hx : |x| < (1 / 2 : ℝ)) :
    series4 x := by
  unfold series4
  have habs : absSeries4 x := absSeries4_of_abs_lt_half hx
  unfold absSeries4 at habs
  have huncond : Summable (fun n : ℕ => term4 x n) := by
    apply Summable.of_norm
    simpa [Real.norm_eq_abs] using habs
  refine Summable.mono_filter (f := fun n : ℕ => term4 x n)
    (L₁ := SummationFilter.conditional ℕ) (L₂ := SummationFilter.unconditional ℕ)
    huncond ?_
  simpa using (SummationFilter.le_atTop :
    (SummationFilter.conditional ℕ).filter ≤ atTop)

private lemma term4_half_abs_eq (n : ℕ) :
    |term4 (1 / 2 : ℝ) n| = u4 n := by
  rw [term4_abs_eq]
  have h : |2 * (1 / 2 : ℝ)| = 1 := by norm_num
  rw [h, one_pow]
  rfl

private lemma term4_half_eq (n : ℕ) :
    term4 (1 / 2 : ℝ) n = -((-1 : ℝ) ^ n * u4 n) := by
  unfold term4 u4 D4
  have hpow : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hsign : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by
    rw [pow_succ]
    ring
  rw [hsign]
  calc
    (-((-1 : ℝ) ^ n)) * (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n /
        Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1)
        = (-((-1 : ℝ) ^ n)) * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) /
            Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by ring
    _ = -((-1 : ℝ) ^ n * (1 / Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1))) := by
      rw [hpow]
      ring

private lemma term4_neg_half_eq (n : ℕ) :
    term4 (-(1 / 2 : ℝ)) n = -u4 n := by
  unfold term4 u4 D4
  have hpow : (2 : ℝ) ^ n * (-(1 / 2 : ℝ)) ^ n = (-1 : ℝ) ^ n := by
    rw [← mul_pow]
    have h : (2 : ℝ) * (-(1 / 2 : ℝ)) = -1 := by norm_num
    rw [h]
  have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 := by
    rw [← pow_add]
    have hodd : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
      rw [show 2 * n + 1 = 2 * n + 1 by rfl, pow_succ, pow_mul]
      norm_num
    have : n + 1 + n = 2 * n + 1 := by omega
    rw [this, hodd]
  calc
    (-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * (-(1 / 2 : ℝ)) ^ n /
        Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1)
        = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n) /
            Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
      rw [mul_assoc, hpow]
    _ = -(1 / Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1)) := by
      rw [hsign]
      ring

private lemma not_absSeries4_one_half : ¬ absSeries4 (1 / 2 : ℝ) := by
  intro hs
  unfold absSeries4 at hs
  have hu_summable : Summable u4 :=
    Summable.congr hs (fun n => term4_half_abs_eq n)
  have hg_nonneg : ∀ n : ℕ, 0 ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    positivity
  have hg_le : ∀ n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ u4 n := by
    intro n
    unfold u4
    have hpos : 0 < D4 n := D4_pos n
    have hDle : D4 n ≤ ((n + 1 : ℕ) : ℝ) := D4_le_succ n
    exact one_div_le_one_div_of_le hpos hDle
  have hg_summable : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le hg_nonneg hg_le hu_summable
  have hharm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) 1).mp hg_summable
  exact Real.not_summable_one_div_natCast hharm

private lemma series4_one_half : series4 (1 / 2 : ℝ) := by
  unfold series4
  obtain ⟨l, hl⟩ := u4_antitone.tendsto_alternating_series_of_tendsto_zero u4_tendsto_zero
  have hfun : (fun n : ℕ => ∑ i ∈ Finset.range n, term4 (1 / 2 : ℝ) i) =
      fun n : ℕ => -(∑ i ∈ Finset.range n, ((-1 : ℝ) ^ i * u4 i)) := by
    funext n
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact term4_half_eq i
  have hpartial : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, term4 (1 / 2 : ℝ) i)
      atTop (𝓝 (-l)) := by
    rw [hfun]
    simpa using hl.neg
  exact summable_conditional_of_partial hpartial

private lemma not_series4_neg_half : ¬ series4 (-(1 / 2 : ℝ)) := by
  intro hs
  unfold series4 at hs
  obtain ⟨l, hl⟩ := tendsto_partial_of_conditional hs
  have hfun : (fun n : ℕ => ∑ i ∈ Finset.range n, u4 i) =
      fun n : ℕ => -(∑ i ∈ Finset.range n, term4 (-(1 / 2 : ℝ)) i) := by
    funext n
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [term4_neg_half_eq i]
    ring
  have hpartial : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, u4 i) atTop (𝓝 (-l)) := by
    rw [hfun]
    simpa using hl.neg
  have hu_sum : Summable u4 := by
    have hhas : HasSum u4 (-l) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun n => u4_nonneg n) (-l)).mpr hpartial
    exact hhas.summable
  have habs : absSeries4 (1 / 2 : ℝ) := by
    unfold absSeries4
    exact Summable.congr hu_sum (fun n => (term4_half_abs_eq n).symm)
  exact not_absSeries4_one_half habs

private lemma not_series4_of_abs_gt_half {x : ℝ} (hx : (1 / 2 : ℝ) < |x|) :
    ¬ series4 x := by
  intro hs
  have hterm : Tendsto (fun n : ℕ => term4 x n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_terms_zero_of_conditional hs
  set t : ℝ := |2 * x| with htdef
  have ht : 1 < t := by
    rw [htdef, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have htpos : 0 < t := lt_trans zero_lt_one ht
  have hlittle : (fun n : ℕ => (n : ℝ)) =o[atTop] fun n : ℕ => t ^ n :=
    isLittleO_coe_const_pow_of_one_lt ht
  have hdiv0 : Tendsto (fun n : ℕ => (n : ℝ) / t ^ n) atTop (𝓝 (0 : ℝ)) :=
    hlittle.tendsto_div_nhds_zero
  have hratio : ∀ᶠ n : ℕ in atTop, (n : ℝ) / t ^ n < 1 / 2 :=
    hdiv0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hbig : ∀ᶠ n : ℕ in atTop, 1 ≤ |term4 x n| := by
    filter_upwards [hratio, eventually_ge_atTop 1] with n hn hn1
    rw [term4_abs_eq]
    have htp : 0 < t ^ n := pow_pos htpos n
    have hn_le : (n : ℝ) ≤ (1 / 2) * t ^ n := by
      have h := (div_lt_iff₀ htp).mp hn
      linarith
    have hn1le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hDpos : 0 < D4 n := D4_pos n
    have hDle : D4 n ≤ (n : ℝ) + 1 := by
      have := D4_le_succ n
      push_cast at this
      exact this
    have hinv_le : 1 / ((n : ℝ) + 1) ≤ 1 / D4 n :=
      one_div_le_one_div_of_le hDpos hDle
    have h1 : 1 ≤ t ^ n * (1 / ((n : ℝ) + 1)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h2 : t ^ n * (1 / ((n : ℝ) + 1)) ≤ t ^ n * (1 / D4 n) :=
      mul_le_mul_of_nonneg_left hinv_le (le_of_lt htp)
    have hfinal : 1 ≤ t ^ n / D4 n := by
      have : t ^ n * (1 / D4 n) = t ^ n / D4 n := by rw [mul_one_div]
      linarith
    rw [← htdef]
    exact hfinal
  have hsmall : ∀ᶠ n : ℕ in atTop, ‖term4 x n‖ < 1 / 2 :=
    hterm.norm.eventually (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2))
  have hcontra : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hsmall, hbig] with n hn1 hn2
    rw [Real.norm_eq_abs] at hn1
    linarith
  obtain ⟨n, hn⟩ := hcontra.exists
  exact hn

private lemma series4_iff_interval (x : ℝ) :
    series4 x ↔ -(1 / 2 : ℝ) < x ∧ x ≤ (1 / 2 : ℝ) := by
  constructor
  · intro hx
    by_cases hgt : (1 / 2 : ℝ) < x
    · exfalso
      have habs : (1 / 2 : ℝ) < |x| := by
        rw [abs_of_pos (by linarith)]
        exact hgt
      exact not_series4_of_abs_gt_half habs hx
    by_cases heq : x = 1 / 2
    · subst x
      constructor <;> norm_num
    · have hxlt : x < 1 / 2 := by
        exact lt_of_le_of_ne (le_of_not_gt hgt) heq
      by_cases hneg : x = -(1 / 2)
      · exfalso
        subst x
        exact not_series4_neg_half hx
      · constructor
        · by_contra hle
          have hxle : x ≤ -(1 / 2) := le_of_not_gt hle
          have hlt : x < -(1 / 2) := lt_of_le_of_ne hxle hneg
          have habs : (1 / 2 : ℝ) < |x| := by
            rw [abs_of_neg (by linarith)]
            linarith
          exact not_series4_of_abs_gt_half habs hx
        · exact le_of_lt hxlt
  · rintro ⟨hlo, hhi⟩
    by_cases heq : x = 1 / 2
    · subst x
      exact series4_one_half
    · have hlt : x < 1 / 2 := lt_of_le_of_ne hhi heq
      have habs : |x| < 1 / 2 := by
        rw [abs_lt]
        constructor <;> linarith
      exact series4_of_abs_lt_half habs

theorem p4_1 : p4_1_stmt := by
  intro x
  exact series4_iff_interval x

theorem p4_2 : p4_2_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact absSeries4_of_abs_lt_half hx
  · exact series4_one_half
  · exact not_absSeries4_one_half
  · exact not_series4_neg_half

end

end awesome_exams.ma127.midterm.y2019_spring.p4
