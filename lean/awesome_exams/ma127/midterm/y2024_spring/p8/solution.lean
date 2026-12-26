module

public import awesome_exams.ma127.midterm.y2024_spring.p8.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p8

open Filter
open scoped Topology

@[expose] public section

private lemma conditional_of_tendsto {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l)) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine ⟨l, ?_⟩
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  simpa [Function.comp_def] using h

private lemma conditional_of_unconditional {f : ℕ → ℝ} (h : Summable f) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine Summable.mono_filter (f := f)
    (L₁ := SummationFilter.conditional ℕ)
    (L₂ := SummationFilter.unconditional ℕ) h ?_
  simpa using (SummationFilter.le_atTop : (SummationFilter.conditional ℕ).filter ≤ atTop)

private lemma denom_factor (m : ℕ) :
    (3 : ℝ) ^ m + (-2 : ℝ) ^ m = (3 : ℝ) ^ m * (1 + (-2 / 3 : ℝ) ^ m) := by
  have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
  rw [show (-2 / 3 : ℝ) = (-2) / 3 by norm_num, div_pow]
  field_simp [h3]

private lemma factor_bounds (m : ℕ) (hm : 1 ≤ m) :
    (1 / 3 : ℝ) ≤ 1 + (-2 / 3 : ℝ) ^ m ∧
      1 + (-2 / 3 : ℝ) ^ m ≤ (5 / 3 : ℝ) := by
  have habs : |(-2 / 3 : ℝ) ^ m| ≤ 2 / 3 := by
    rw [abs_pow]
    have hbase : |(-2 / 3 : ℝ)| = 2 / 3 := by norm_num
    rw [hbase]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm 1 k, pow_add, pow_one]
    have hk_le : (2 / 3 : ℝ) ^ k ≤ 1 :=
      pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1)
    calc
      (2 / 3 : ℝ) ^ k * (2 / 3) ≤ 1 * (2 / 3) :=
        mul_le_mul_of_nonneg_right hk_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
      _ = 2 / 3 := by norm_num
  have hb := abs_le.mp habs
  constructor <;> linarith [hb.1, hb.2]

private lemma denom_pos (m : ℕ) (hm : 1 ≤ m) :
    0 < (3 : ℝ) ^ m + (-2 : ℝ) ^ m := by
  rw [denom_factor]
  have h3 : 0 < (3 : ℝ) ^ m := by positivity
  have hb := (factor_bounds m hm).1
  exact mul_pos h3 (by linarith)

private lemma denom_lower (m : ℕ) (hm : 1 ≤ m) :
    (1 / 3 : ℝ) * (3 : ℝ) ^ m ≤ (3 : ℝ) ^ m + (-2 : ℝ) ^ m := by
  rw [denom_factor]
  have h3 : 0 < (3 : ℝ) ^ m := by positivity
  have hb := (factor_bounds m hm).1
  calc
    (1 / 3 : ℝ) * (3 : ℝ) ^ m = (3 : ℝ) ^ m * (1 / 3) := by ring
    _ ≤ (3 : ℝ) ^ m * (1 + (-2 / 3 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left hb h3.le

private lemma denom_upper (m : ℕ) (hm : 1 ≤ m) :
    (3 : ℝ) ^ m + (-2 : ℝ) ^ m ≤ (5 / 3 : ℝ) * (3 : ℝ) ^ m := by
  rw [denom_factor]
  have h3 : 0 < (3 : ℝ) ^ m := by positivity
  have hb := (factor_bounds m hm).2
  calc
    (3 : ℝ) ^ m * (1 + (-2 / 3 : ℝ) ^ m) ≤ (3 : ℝ) ^ m * (5 / 3) :=
      mul_le_mul_of_nonneg_left hb h3.le
    _ = (5 / 3 : ℝ) * (3 : ℝ) ^ m := by ring

private lemma abs_term8_le {x : ℝ} (n : ℕ) :
    |term8 x n| ≤ 3 * ((|x| / 3) ^ (n + 1)) := by
  unfold term8
  have hmpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hDpos := denom_pos (n + 1) (by omega)
  have hDlow := denom_lower (n + 1) (by omega)
  rw [abs_div, abs_pow, abs_mul, abs_of_pos hmpos, abs_of_pos hDpos]
  have hden_low_pos : 0 < ((n + 1 : ℕ) : ℝ) * ((1 / 3 : ℝ) * (3 : ℝ) ^ (n + 1)) := by
    positivity
  calc
    |x| ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((3 : ℝ) ^ (n + 1) + (-2 : ℝ) ^ (n + 1)))
        ≤ |x| ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * ((1 / 3 : ℝ) * (3 : ℝ) ^ (n + 1))) := by
              gcongr
    _ = 3 * ((|x| / 3) ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) := by
              rw [div_pow]
              field_simp [hmpos.ne']
    _ ≤ 3 * ((|x| / 3) ^ (n + 1)) := by
              have hnum : 0 ≤ 3 * ((|x| / 3) ^ (n + 1)) := by positivity
              have hmge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
                have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
                push_cast
                linarith
              rw [div_le_iff₀ hmpos]
              nlinarith

private lemma summable_open_interval {x : ℝ} (hx : |x| < 3) :
    Summable (fun n : ℕ => term8 x n) (SummationFilter.conditional ℕ) := by
  have hρ0 : 0 ≤ |x| / 3 := by positivity
  have hρ1 : |x| / 3 < 1 := by
    rw [div_lt_one (by norm_num : (0 : ℝ) < 3)]
    exact hx
  have hgeom : Summable (fun n : ℕ => (|x| / 3) ^ (n + 1)) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (|x| / 3) ^ n) 1).mpr
      (summable_geometric_of_lt_one hρ0 hρ1)
    simpa using h
  have hbound : Summable (fun n : ℕ => 3 * ((|x| / 3) ^ (n + 1))) :=
    hgeom.mul_left 3
  have habs : Summable (fun n : ℕ => |term8 x n|) :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => abs_term8_le n) hbound
  have hnorm : Summable (fun n : ℕ => ‖term8 x n‖) := by
    simpa [Real.norm_eq_abs] using habs
  exact conditional_of_unconditional (Summable.of_norm hnorm)

private lemma summable_unconditional_of_conditional_of_nonneg {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (h : Summable f (SummationFilter.conditional ℕ)) : Summable f := by
  rw [summable_iff_not_tendsto_nat_atTop_of_nonneg hf]
  intro htop
  obtain ⟨A, hA⟩ := h
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hA
  exact not_tendsto_nhds_of_tendsto_atTop htop A hA

private lemma not_converges_ge_three {x : ℝ} (hx : 3 ≤ x) :
    ¬ Summable (fun n : ℕ => term8 x n) (SummationFilter.conditional ℕ) := by
  intro hs
  have hnonneg : ∀ n : ℕ, 0 ≤ term8 x n := by
    intro n
    unfold term8
    have hmpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hDpos := denom_pos (n + 1) (by omega)
    exact div_nonneg (pow_nonneg (by linarith) _) (mul_pos hmpos hDpos).le
  have hu : Summable (fun n : ℕ => term8 x n) :=
    summable_unconditional_of_conditional_of_nonneg hnonneg hs
  have hlow : ∀ n : ℕ, (3 / 5 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ term8 x n := by
    intro n
    unfold term8
    have hmpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hDpos := denom_pos (n + 1) (by omega)
    have hDup := denom_upper (n + 1) (by omega)
    have hxm : (3 : ℝ) ^ (n + 1) ≤ x ^ (n + 1) := pow_le_pow_left₀ (by norm_num) hx _
    have hCpos : 0 < (5 / 3 : ℝ) * (3 : ℝ) ^ (n + 1) := by positivity
    have hleft_eq : (3 / 5 : ℝ) / ((n + 1 : ℕ) : ℝ) =
        (3 : ℝ) ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * ((5 / 3 : ℝ) * (3 : ℝ) ^ (n + 1))) := by
      have h3pos : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      field_simp [hmpos.ne', h3pos]
    have hden_pos_left : 0 < ((n + 1 : ℕ) : ℝ) * ((5 / 3 : ℝ) * (3 : ℝ) ^ (n + 1)) :=
      mul_pos hmpos hCpos
    have hden_pos_right : 0 <
        ((n + 1 : ℕ) : ℝ) * ((3 : ℝ) ^ (n + 1) + (-2 : ℝ) ^ (n + 1)) :=
      mul_pos hmpos hDpos
    rw [hleft_eq, div_le_div_iff₀ hden_pos_left hden_pos_right]
    have h1 : (3 : ℝ) ^ (n + 1) * ((3 : ℝ) ^ (n + 1) + (-2 : ℝ) ^ (n + 1)) ≤
        x ^ (n + 1) * ((3 : ℝ) ^ (n + 1) + (-2 : ℝ) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_right hxm hDpos.le
    have h2 : x ^ (n + 1) * ((3 : ℝ) ^ (n + 1) + (-2 : ℝ) ^ (n + 1)) ≤
        x ^ (n + 1) * ((5 / 3 : ℝ) * (3 : ℝ) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left hDup (pow_nonneg (by linarith) _)
    have hmul := mul_le_mul_of_nonneg_left (le_trans h1 h2) hmpos.le
    convert hmul using 1 <;> ring
  have hlow_summ : Summable (fun n : ℕ => (3 / 5 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hlow hu
  have hscaled := hlow_summ.mul_left (5 / 3)
  have hshift : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    refine hscaled.congr ?_
    intro n
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  have hharm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) 1).mp hshift
  exact Real.not_summable_one_div_natCast hharm

private lemma tendsto_terms_zero_of_conditional {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    Tendsto f atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨l, hl⟩ := hf
  have hl' : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l) := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hl
    simpa [Function.comp_def] using hl
  have hshift : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) atTop (𝓝 l) :=
    (tendsto_add_atTop_iff_nat 1).mpr hl'
  have hdiff := hshift.sub hl'
  have hfun : f =
      fun n : ℕ => (∑ i ∈ Finset.range (n + 1), f i) -
        (∑ i ∈ Finset.range n, f i) := by
    funext n
    rw [Finset.sum_range_succ]
    ring
  rw [hfun]
  simpa using hdiff

private lemma tendsto_pow_div_nat_atTop {t : ℝ} (ht : 1 < t) :
    Tendsto (fun m : ℕ => t ^ m / (m : ℝ)) atTop atTop := by
  have hlog : 0 < Real.log t := Real.log_pos ht
  let c : ℝ := Real.log t / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have h2c : 2 * c = Real.log t := by dsimp [c]; ring
  have hnat : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop (R := ℝ)
  have harg : Tendsto (fun m : ℕ => c * (m : ℝ)) atTop atTop :=
    hnat.const_mul_atTop hc
  have hexpdiv : Tendsto (fun x : ℝ => Real.exp x / x) atTop atTop := by
    simpa using (Real.tendsto_exp_div_pow_atTop 1)
  have hcomp := hexpdiv.comp harg
  have hcomp' : Tendsto (fun m : ℕ => Real.exp (c * (m : ℝ)) / (c * (m : ℝ)))
      atTop atTop := by simpa [Function.comp_def] using hcomp
  have hev : ∀ᶠ m : ℕ in atTop, c * (m : ℝ) ≤ Real.exp (c * (m : ℝ)) := by
    have hge : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤
        Real.exp (c * (m : ℝ)) / (c * (m : ℝ)) :=
      hcomp'.eventually (eventually_ge_atTop 1)
    filter_upwards [hge, eventually_ge_atTop 1] with m hm hm1
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm1
    have hcmpos : 0 < c * (m : ℝ) := mul_pos hc hmpos
    have hle := (le_div_iff₀ hcmpos).mp hm
    simpa using hle
  have hev2 : ∀ᶠ m : ℕ in atTop, c ^ 2 * (m : ℝ) ≤ t ^ m / (m : ℝ) := by
    filter_upwards [hev, eventually_ge_atTop 1] with m hm hm1
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm1
    have hcmpos : 0 < c * (m : ℝ) := mul_pos hc hmpos
    have hsquare : (c * (m : ℝ)) ^ 2 ≤ Real.exp (c * (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hcmpos.le hm 2
    have hexp_sq : Real.exp (c * (m : ℝ)) ^ 2 = t ^ m := by
      rw [pow_two, ← Real.exp_add, show c * (m : ℝ) + c * (m : ℝ) = (m : ℝ) * (2 * c) by ring,
        h2c, Real.exp_nat_mul, Real.exp_log (by linarith)]
    have hsqle : (c * (m : ℝ)) ^ 2 ≤ t ^ m := by
      rw [← hexp_sq]
      exact hsquare
    rw [le_div_iff₀ hmpos]
    nlinarith [hsqle]
  have hlow_tendsto : Tendsto (fun m : ℕ => c ^ 2 * (m : ℝ)) atTop atTop :=
    hnat.const_mul_atTop (by positivity : 0 < c ^ 2)
  exact tendsto_atTop_mono' atTop hev2 hlow_tendsto

private lemma not_converges_lt_neg_three {x : ℝ} (hx : x < -3) :
    ¬ Summable (fun n : ℕ => term8 x n) (SummationFilter.conditional ℕ) := by
  intro hs
  have hterm0 : Tendsto (fun n : ℕ => term8 x n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_terms_zero_of_conditional hs
  have habs0 : Tendsto (fun n : ℕ => |term8 x n|) atTop (𝓝 (0 : ℝ)) := by
    have hcont : Continuous (fun y : ℝ => |y|) := continuous_abs
    have h := (hcont.tendsto (0 : ℝ)).comp hterm0
    simpa [Function.comp_def] using h
  let t : ℝ := |x| / 3
  have ht : 1 < t := by
    dsimp [t]
    rw [one_lt_div (by norm_num : (0 : ℝ) < 3)]
    have hxneg : x < 0 := by linarith
    rw [abs_of_neg hxneg]
    linarith
  have hmag_low : ∀ n : ℕ,
      (3 / 5 : ℝ) * (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) ≤ |term8 x n| := by
    intro n
    unfold term8
    have hmpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hDpos := denom_pos (n + 1) (by omega)
    have hDup := denom_upper (n + 1) (by omega)
    have hCpos : 0 < (5 / 3 : ℝ) * (3 : ℝ) ^ (n + 1) := by positivity
    rw [abs_div, abs_pow, abs_mul, abs_of_pos hmpos, abs_of_pos hDpos]
    have hleft_eq : (3 / 5 : ℝ) * (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
        |x| ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * ((5 / 3 : ℝ) * (3 : ℝ) ^ (n + 1))) := by
      dsimp [t]
      rw [div_pow]
      have h3ne : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      field_simp [hmpos.ne', h3ne]
    rw [hleft_eq]
    have hDleC : ((n + 1 : ℕ) : ℝ) *
          ((3 : ℝ) ^ (n + 1) + (-2 : ℝ) ^ (n + 1)) ≤
        ((n + 1 : ℕ) : ℝ) * ((5 / 3 : ℝ) * (3 : ℝ) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left hDup hmpos.le
    have hden_pos_right : 0 <
        ((n + 1 : ℕ) : ℝ) * ((3 : ℝ) ^ (n + 1) + (-2 : ℝ) ^ (n + 1)) :=
      mul_pos hmpos hDpos
    exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) _) hden_pos_right hDleC
  have hn1 : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (g := fun n : ℕ => n + 1)
      (fun n => by omega) tendsto_id
  have hg_atTop : Tendsto (fun n : ℕ => t ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
      atTop atTop := by
    have h := (tendsto_pow_div_nat_atTop ht).comp hn1
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  have hlow_atTop : Tendsto
      (fun n : ℕ => (3 / 5 : ℝ) * (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
      atTop atTop :=
    hg_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 5)
  have hAtTop : Tendsto (fun n : ℕ => |term8 x n|) atTop atTop :=
    tendsto_atTop_mono' atTop (Eventually.of_forall hmag_low) hlow_atTop
  exact not_tendsto_nhds_of_tendsto_atTop hAtTop 0 habs0

private lemma alt_harmonic_conditional :
    Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
      (SummationFilter.conditional ℕ) := by
  let b : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hb_antitone : Antitone b := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp [b]
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) := by positivity
    have hle : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith
    exact one_div_le_one_div_of_le hpos hle
  have hb_zero : Tendsto b atTop (𝓝 (0 : ℝ)) := by
    dsimp [b]
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨l, hl⟩ := hb_antitone.tendsto_alternating_series_of_tendsto_zero hb_zero
  have hfun : (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ => - ((-1 : ℝ) ^ n * b n) := by
    funext n
    dsimp [b]
    rw [pow_succ]
    push_cast
    ring
  apply conditional_of_tendsto (l := -l)
  have hpartial : (fun N : ℕ => ∑ i ∈ Finset.range N,
        (-1 : ℝ) ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) =
      fun N : ℕ => -(∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * b i) := by
    funext N
    rw [hfun, ← Finset.sum_neg_distrib]
  rw [hpartial]
  simpa using hl.neg

private lemma term8_neg_three_eq (n : ℕ) :
    term8 (-3) n =
      (-1 : ℝ) ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * (1 + (-2 / 3 : ℝ) ^ (n + 1))) := by
  unfold term8
  rw [denom_factor (n + 1)]
  have h3 : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac : 1 + (-2 / 3 : ℝ) ^ (n + 1) ≠ 0 := by
    have hb := (factor_bounds (n + 1) (by omega)).1
    linarith
  have hneg3 : (-3 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * (3 : ℝ) ^ (n + 1) := by
    rw [show (-3 : ℝ) = (-1) * 3 by norm_num, mul_pow]
  rw [hneg3]
  field_simp [h3, hm, hfac]

private lemma term8_neg_three_diff_abs_bound (n : ℕ) :
    |term8 (-3) n - (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)| ≤
      3 * (2 / 3 : ℝ) ^ (n + 1) := by
  rw [term8_neg_three_eq n]
  have hmpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    push_cast
    linarith
  have hfac_ge : (1 / 3 : ℝ) ≤ 1 + (-2 / 3 : ℝ) ^ (n + 1) :=
    (factor_bounds (n + 1) (by omega)).1
  have hfac_pos : 0 < 1 + (-2 / 3 : ℝ) ^ (n + 1) := by linarith
  have habs_r : |(-2 / 3 : ℝ) ^ (n + 1)| = (2 / 3 : ℝ) ^ (n + 1) := by
    rw [abs_pow]
    have hbase : |(-2 / 3 : ℝ)| = 2 / 3 := by norm_num
    rw [hbase]
  let r : ℝ := (-2 / 3 : ℝ) ^ (n + 1)
  have hfac_r_pos : 0 < 1 + r := by dsimp [r]; exact hfac_pos
  have hkey : (1 : ℝ) / (1 + r) - 1 = -r / (1 + r) := by
    field_simp [hfac_r_pos.ne']
    ring
  have hdiff_eq :
      (-1 : ℝ) ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * (1 + r)) -
        (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) =
      (-1 : ℝ) ^ (n + 1) * ((-r) / (((n + 1 : ℕ) : ℝ) * (1 + r))) := by
    calc
      (-1 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (1 + r)) -
            (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
          = ((-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (1 / (1 + r) - 1) := by
              field_simp [hmpos.ne', hfac_r_pos.ne']
      _ = ((-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (-r / (1 + r)) := by rw [hkey]
      _ = (-1 : ℝ) ^ (n + 1) * ((-r) / (((n + 1 : ℕ) : ℝ) * (1 + r))) := by
              field_simp [hmpos.ne', hfac_r_pos.ne']
  have hdiff_eq' :
      (-1 : ℝ) ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * (1 + (-2 / 3 : ℝ) ^ (n + 1))) -
        (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) =
      (-1 : ℝ) ^ (n + 1) *
        ((-((-2 / 3 : ℝ) ^ (n + 1))) /
          (((n + 1 : ℕ) : ℝ) * (1 + (-2 / 3 : ℝ) ^ (n + 1)))) := by
    simpa [r] using hdiff_eq
  rw [hdiff_eq', abs_mul, abs_pow]
  have hnegabs : |(-1 : ℝ)| = 1 := by norm_num
  rw [hnegabs, one_pow, one_mul, abs_div, abs_neg, abs_mul, abs_of_pos hmpos,
    abs_of_pos hfac_pos, habs_r]
  have hmul_ge : (1 / 3 : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * (1 + (-2 / 3 : ℝ) ^ (n + 1)) := by
    have h := mul_le_mul hm1 hfac_ge (by norm_num : (0 : ℝ) ≤ 1 / 3) hmpos.le
    simpa using h
  have hden_pos : 0 < ((n + 1 : ℕ) : ℝ) * (1 + (-2 / 3 : ℝ) ^ (n + 1)) :=
    mul_pos hmpos hfac_pos
  have hinv_le : 1 / (((n + 1 : ℕ) : ℝ) * (1 + (-2 / 3 : ℝ) ^ (n + 1))) ≤ 3 := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have hmain := mul_le_mul_of_nonneg_left hinv_le
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) (n + 1))
  calc
    (2 / 3 : ℝ) ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * (1 + (-2 / 3 : ℝ) ^ (n + 1)))
        = (2 / 3 : ℝ) ^ (n + 1) *
          (1 / (((n + 1 : ℕ) : ℝ) * (1 + (-2 / 3 : ℝ) ^ (n + 1)))) := by
            rw [div_eq_mul_one_div]
    _ ≤ (2 / 3 : ℝ) ^ (n + 1) * 3 := hmain
    _ = 3 * (2 / 3 : ℝ) ^ (n + 1) := by ring

private lemma term8_neg_three_diff_summable :
    Summable (fun n : ℕ =>
      term8 (-3) n - (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
  have hgeo0 : Summable (fun n : ℕ => (2 / 3 : ℝ) ^ (n + 1)) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (2 / 3 : ℝ) ^ n) 1).mpr
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (2 / 3 : ℝ) < 1))
    simpa using h
  have hgeo : Summable (fun n : ℕ => 3 * (2 / 3 : ℝ) ^ (n + 1)) :=
    hgeo0.mul_left 3
  have habs : Summable (fun n : ℕ =>
      |term8 (-3) n - (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)|) :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _)
      (fun n => term8_neg_three_diff_abs_bound n) hgeo
  have hnorm : Summable (fun n : ℕ =>
      ‖term8 (-3) n - (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)‖) := by
    simpa [Real.norm_eq_abs] using habs
  exact Summable.of_norm hnorm

private lemma term8_neg_three_converges :
    Summable (fun n : ℕ => term8 (-3) n) (SummationFilter.conditional ℕ) := by
  have h1 := alt_harmonic_conditional
  have h2 := conditional_of_unconditional term8_neg_three_diff_summable
  have hsum := h1.add h2
  refine hsum.congr ?_
  intro n
  ring

theorem p8 : p8_stmt := by
  unfold p8_stmt
  intro x
  constructor
  · intro hsum
    constructor
    · by_contra h
      have hxlt : x < -3 := not_le.mp h
      exact not_converges_lt_neg_three hxlt hsum
    · by_contra h
      have hxge : 3 ≤ x := not_lt.mp h
      exact not_converges_ge_three hxge hsum
  · rintro ⟨hge, hlt⟩
    rcases lt_or_eq_of_le hge with hgt | heq
    · have habs : |x| < 3 := by
        rw [abs_lt]
        exact ⟨by linarith, hlt⟩
      exact summable_open_interval habs
    · rw [← heq]
      exact term8_neg_three_converges

end

end awesome_exams.ma127.midterm.y2024_spring.p8
