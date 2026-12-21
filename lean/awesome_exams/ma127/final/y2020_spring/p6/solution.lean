module

public import awesome_exams.ma127.final.y2020_spring.p6.statement

import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p6

open Filter
open scoped Topology

public section

private lemma summable_conditional_of_tendsto {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l)) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine ⟨l, ?_⟩
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  simpa [Function.comp_def] using h

private lemma tendsto_partial_of_summable_conditional {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := hf
  refine ⟨l, ?_⟩
  unfold HasSum at hl
  rw [SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hl
  simpa [Function.comp_def] using hl

private lemma tendsto_terms_zero_of_conditional {f : ℕ → ℝ}
    (hf : Summable f (SummationFilter.conditional ℕ)) :
    Tendsto f atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨l, hl⟩ := tendsto_partial_of_summable_conditional hf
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

private lemma summable_to_conditional {f : ℕ → ℝ} (hf : Summable f) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine Summable.mono_filter (L₁ := SummationFilter.conditional ℕ)
    (L₂ := SummationFilter.unconditional ℕ) hf ?_
  simpa using (SummationFilter.le_atTop : (SummationFilter.conditional ℕ).filter ≤ atTop)

private noncomputable def vSeq (c : ℝ) (n : ℕ) : ℝ :=
  c ^ (n + 1) / (n + 1 : ℝ)

private lemma vSeq_pos (c : ℝ) (hc : 0 < c) (n : ℕ) : 0 < vSeq c n := by
  unfold vSeq
  positivity

private lemma vSeq_step (c : ℝ) (n : ℕ) :
    vSeq c (n + 1) = (c * ((n + 1 : ℝ) / (n + 2 : ℝ))) * vSeq c n := by
  unfold vSeq
  push_cast
  rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private lemma tendsto_ratio_seq (c : ℝ) :
    Tendsto (fun n : ℕ => c * ((n + 1 : ℝ) / (n + 2 : ℝ))) atTop (𝓝 c) := by
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1 : Tendsto (fun n : ℕ => n + 1) atTop atTop)
    convert h using 1
    funext n
    congr 1
    push_cast
    ring
  have hfrac : Tendsto (fun n : ℕ => (n + 1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    have hEq : (fun n : ℕ => (n + 1 : ℝ) / (n + 2 : ℝ)) =
        fun n : ℕ => (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 2) := by
      funext n
      have hd : ((n : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hd]
      ring
    rw [hEq]
    simpa using hsub
  have hmul := (tendsto_const_nhds (x := c)).mul hfrac
  simpa using hmul

private lemma tendsto_abs_pow_div_atTop (c : ℝ) (hc : 1 < c) :
    Tendsto (fun n : ℕ => c ^ (n + 1) / (n + 1 : ℝ)) atTop atTop := by
  rcases exists_between hc with ⟨q, hq1, hqc⟩
  have hratio := tendsto_ratio_seq c
  have hev : ∀ᶠ n : ℕ in atTop, q ≤ c * ((n + 1 : ℝ) / (n + 2 : ℝ)) :=
    hratio.eventually_const_le hqc
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  let w : ℕ → ℝ := fun n => vSeq c (n + N)
  have hcpos : 0 < c := by linarith
  have hw0 : 0 < w 0 := by
    dsimp [w]
    simpa [zero_add] using vSeq_pos c hcpos N
  have hstep : ∀ n : ℕ, q * w n ≤ w (n + 1) := by
    intro n
    dsimp [w]
    have hidx : n + 1 + N = (n + N) + 1 := by omega
    rw [hidx, vSeq_step]
    have hge : q ≤ c * (((n + N : ℕ) + 1 : ℝ) / ((n + N : ℕ) + 2 : ℝ)) :=
      hN (n + N) (Nat.le_add_left N n)
    exact mul_le_mul_of_nonneg_right hge (le_of_lt (vSeq_pos c hcpos (n + N)))
  have hwach : Tendsto w atTop atTop := tendsto_atTop_of_geom_le hw0 hq1 hstep
  have hshift : Tendsto (fun n : ℕ => vSeq c (n + N)) atTop atTop := by
    simpa [w] using hwach
  have hv : Tendsto (vSeq c) atTop atTop := (tendsto_add_atTop_iff_nat N).mp hshift
  exact hv

private lemma tendsto_pow_div_nat_atTop (c : ℝ) (hc : 1 < c) :
    Tendsto (fun n : ℕ => c ^ n / ((n : ℝ) + 1)) atTop atTop := by
  have hcpos : 0 < c := by linarith
  have hv := tendsto_abs_pow_div_atTop c hc
  have hprod : Tendsto (fun n : ℕ => c⁻¹ * vSeq c n) atTop atTop :=
    hv.const_mul_atTop (inv_pos.mpr hcpos)
  have heq : (fun n : ℕ => c⁻¹ * vSeq c n) =
      fun n : ℕ => c ^ n / ((n : ℝ) + 1) := by
    funext n
    unfold vSeq
    have hcne : c ≠ 0 := hcpos.ne'
    rw [show c ^ (n + 1) = c ^ n * c by rw [pow_succ]]
    field_simp [hcne]
  rwa [heq] at hprod

private lemma log_arg_pos (n : ℕ) : 0 < Real.log ((n : ℝ) + 2) := by
  apply Real.log_pos
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private lemma log_arg_ge_log_two (n : ℕ) :
    Real.log 2 ≤ Real.log ((n : ℝ) + 2) := by
  apply Real.log_le_log (by norm_num : (0 : ℝ) < 2)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private lemma log_arg_le_linear (n : ℕ) :
    Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h := Real.log_le_sub_one_of_pos hpos
  linarith

private lemma term_eq (x : ℝ) (n : ℕ) :
    seriesTerm6 x n = (2 * x) ^ n / Real.log ((n : ℝ) + 2) := by
  unfold seriesTerm6
  rw [div_mul_eq_mul_div, ← mul_pow]

private lemma summable_abs_lt_half {x : ℝ} (hx : |2 * x| < 1) :
    Summable (fun n : ℕ => seriesTerm6 x n) (SummationFilter.conditional ℕ) := by
  have hgeom : Summable (fun n : ℕ => |2 * x| ^ n) :=
    summable_geometric_of_abs_lt_one (r := |2 * x|) (by simpa using hx)
  let C : ℝ := 1 / Real.log 2
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgeomC : Summable (fun n : ℕ => C * |2 * x| ^ n) := hgeom.mul_left C
  have hbound : ∀ n : ℕ, ‖seriesTerm6 x n‖ ≤ C * |2 * x| ^ n := by
    intro n
    rw [term_eq x n, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (log_arg_pos n)]
    have hlogle : Real.log 2 ≤ Real.log ((n : ℝ) + 2) := log_arg_ge_log_two n
    have hinv : 1 / Real.log ((n : ℝ) + 2) ≤ 1 / Real.log 2 :=
      one_div_le_one_div_of_le hlog2pos hlogle
    calc
      |2 * x| ^ n / Real.log ((n : ℝ) + 2)
          = |2 * x| ^ n * (1 / Real.log ((n : ℝ) + 2)) := by rw [div_eq_mul_one_div]
      _ ≤ |2 * x| ^ n * (1 / Real.log 2) :=
            mul_le_mul_of_nonneg_left hinv (pow_nonneg (abs_nonneg _) n)
      _ = C * |2 * x| ^ n := by dsimp only [C]; ring
  have huncond : Summable (fun n : ℕ => seriesTerm6 x n) :=
    Summable.of_norm_bounded hgeomC hbound
  exact summable_to_conditional huncond

private lemma not_summable_one :
    ¬ Summable (fun n : ℕ => seriesTerm6 (1 / 2) n) (SummationFilter.conditional ℕ) := by
  intro hs
  obtain ⟨l, hl⟩ := tendsto_partial_of_summable_conditional hs
  have hterm : ∀ n : ℕ, seriesTerm6 (1 / 2) n = 1 / Real.log ((n : ℝ) + 2) := by
    intro n
    rw [term_eq]
    norm_num
  have hlower : ∀ n : ℕ,
      (∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)) ≤
        ∑ i ∈ Finset.range n, seriesTerm6 (1 / 2) i := by
    intro n
    apply Finset.sum_le_sum
    intro i _
    rw [hterm i]
    have hlogpos := log_arg_pos i
    have hle := log_arg_le_linear i
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hinv : 1 / ((i : ℝ) + 1) ≤ 1 / Real.log ((i : ℝ) + 2) :=
      one_div_le_one_div_of_le hlogpos hle
    simpa using hinv
  have hharm : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1))
      atTop atTop := by
    simpa using Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hpartTend : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, seriesTerm6 (1 / 2) i)
      atTop atTop := tendsto_atTop_mono hlower hharm
  exact (not_tendsto_nhds_of_tendsto_atTop hpartTend l) hl

private lemma summable_neg_half :
    Summable (fun n : ℕ => seriesTerm6 (-(1 / 2)) n) (SummationFilter.conditional ℕ) := by
  have hanti : Antitone (fun n : ℕ => (1 : ℝ) / Real.log ((n : ℝ) + 2)) := by
    intro a b hab
    have hlog_a : 0 < Real.log ((a : ℝ) + 2) := log_arg_pos a
    have hle_cast : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by
      exact_mod_cast Nat.add_le_add_right hab 2
    have hlog_le : Real.log ((a : ℝ) + 2) ≤ Real.log ((b : ℝ) + 2) :=
      Real.log_le_log (by positivity) hle_cast
    exact one_div_le_one_div_of_le hlog_a hlog_le
  have hf0 : Tendsto (fun n : ℕ => (1 : ℝ) / Real.log ((n : ℝ) + 2))
      atTop (𝓝 (0 : ℝ)) := by
    have harg : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
      simpa using (tendsto_atTop_add_const_right atTop (2 : ℝ)
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp harg
    have hinv := tendsto_inv_atTop_zero.comp hlog
    simpa [one_div, Function.comp_def] using hinv
  obtain ⟨l, hl⟩ := Antitone.tendsto_alternating_series_of_tendsto_zero hanti hf0
  have hterm : ∀ n : ℕ,
      seriesTerm6 (-(1 / 2)) n = (-1 : ℝ) ^ n * (1 / Real.log ((n : ℝ) + 2)) := by
    intro n
    rw [term_eq]
    have harg : (2 : ℝ) * (-(1 / 2)) = -1 := by norm_num
    rw [harg]
    ring
  have hfun : (fun n : ℕ => ∑ i ∈ Finset.range n, seriesTerm6 (-(1 / 2)) i) =
      fun n : ℕ => ∑ i ∈ Finset.range n,
        ((-1 : ℝ) ^ i * (1 / Real.log ((i : ℝ) + 2))) := by
    funext n
    apply Finset.sum_congr rfl
    intro i _
    exact hterm i
  exact summable_conditional_of_tendsto (l := l) (by rw [hfun]; exact hl)

private lemma not_summable_of_one_lt_abs {x : ℝ} (hx : 1 < |2 * x|) :
    ¬ Summable (fun n : ℕ => seriesTerm6 x n) (SummationFilter.conditional ℕ) := by
  intro hs
  have hzero := (tendsto_terms_zero_of_conditional hs).norm
  have hnorm_eq : (fun n : ℕ => ‖seriesTerm6 x n‖) =
      fun n : ℕ => |2 * x| ^ n / Real.log ((n : ℝ) + 2) := by
    funext n
    rw [term_eq x n, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (log_arg_pos n)]
  have hzero' : Tendsto (fun n : ℕ => |2 * x| ^ n / Real.log ((n : ℝ) + 2))
      atTop (𝓝 (0 : ℝ)) := by
    rw [← hnorm_eq]
    simpa using hzero
  have hgeomTop : Tendsto (fun n : ℕ => |2 * x| ^ n / ((n : ℝ) + 1)) atTop atTop :=
    tendsto_pow_div_nat_atTop |2 * x| hx
  have hlower : ∀ n : ℕ,
      |2 * x| ^ n / ((n : ℝ) + 1) ≤ |2 * x| ^ n / Real.log ((n : ℝ) + 2) := by
    intro n
    have hlogpos := log_arg_pos n
    have hle := log_arg_le_linear n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / Real.log ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le hlogpos hle
    calc
      |2 * x| ^ n / ((n : ℝ) + 1) = |2 * x| ^ n * (1 / ((n : ℝ) + 1)) := by
        rw [div_eq_mul_one_div]
      _ ≤ |2 * x| ^ n * (1 / Real.log ((n : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hinv (pow_nonneg (abs_nonneg _) n)
      _ = |2 * x| ^ n / Real.log ((n : ℝ) + 2) := by ring
  have hnormTop : Tendsto (fun n : ℕ => |2 * x| ^ n / Real.log ((n : ℝ) + 2))
      atTop atTop := tendsto_atTop_mono hlower hgeomTop
  exact (not_tendsto_nhds_of_tendsto_atTop hnormTop (0 : ℝ)) hzero'

theorem p6 : p6_stmt := by
  intro x
  unfold convergesAt6
  constructor
  · intro hs
    constructor
    · by_contra hlt
      have hxlt : x < -(1 / 2 : ℝ) := lt_of_not_ge hlt
      have h2xneg : 2 * x < 0 := by linarith
      have h_abs : 1 < |2 * x| := by
        rw [abs_of_neg h2xneg]
        linarith
      exact not_summable_of_one_lt_abs h_abs hs
    · by_contra hlt
      have hge : (1 / 2 : ℝ) ≤ x := le_of_not_gt hlt
      rcases lt_or_eq_of_le hge with hgt | heq
      · have h2xpos : 0 < 2 * x := by linarith
        have h_abs : 1 < |2 * x| := by
          rw [abs_of_pos h2xpos]
          linarith
        exact not_summable_of_one_lt_abs h_abs hs
      · rw [← heq] at hs
        exact not_summable_one hs
  · rintro ⟨hlo, hhi⟩
    rcases eq_or_lt_of_le hlo with heq | hgt
    · rw [← heq]
      exact summable_neg_half
    · have habs : |2 * x| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      exact summable_abs_lt_half habs

end

end awesome_exams.ma127.final.y2020_spring.p6
