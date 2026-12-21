module

public import awesome_exams.ma127.final.y2022_spring.p1_1.statement
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p1_1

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

private lemma norm_term_eq (y : ℝ) (n : ℕ) :
    ‖y ^ (n + 1) / (n + 1 : ℝ)‖ = |y| ^ (n + 1) / (n + 1 : ℝ) := by
  rw [Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]

private lemma not_summable_of_one_lt_abs {y : ℝ} (hy : 1 < |y|) :
    ¬ Summable (fun n : ℕ => y ^ (n + 1) / (n + 1 : ℝ))
      (SummationFilter.conditional ℕ) := by
  intro hs
  have hzero := (tendsto_terms_zero_of_conditional hs).norm
  have hEq : (fun n : ℕ => ‖y ^ (n + 1) / (n + 1 : ℝ)‖) =
      fun n : ℕ => |y| ^ (n + 1) / (n + 1 : ℝ) := funext fun n => norm_term_eq y n
  have hnorm0 : Tendsto (fun n : ℕ => |y| ^ (n + 1) / (n + 1 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    rw [hEq] at hzero
    simpa using hzero
  have htop := tendsto_abs_pow_div_atTop |y| hy
  exact (not_tendsto_nhds_of_tendsto_atTop htop (0 : ℝ)) hnorm0

private lemma not_summable_one :
    ¬ Summable (fun n : ℕ => (1 : ℝ) ^ (n + 1) / (n + 1 : ℝ))
      (SummationFilter.conditional ℕ) := by
  intro hs
  have hharm : Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) ^ (i + 1) / (i + 1 : ℝ))
      atTop atTop := by
    simpa [one_pow] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨l, hl⟩ := tendsto_partial_of_summable_conditional hs
  exact (not_tendsto_nhds_of_tendsto_atTop hharm l) hl

private lemma summable_div_succ_iff (y : ℝ) :
    Summable (fun n : ℕ => y ^ (n + 1) / (n + 1 : ℝ))
        (SummationFilter.conditional ℕ) ↔ -1 ≤ y ∧ y < 1 := by
  constructor
  · intro hs
    constructor
    · by_contra hlt
      have hlt' : y < -1 := lt_of_not_ge hlt
      have hneg : (1 : ℝ) < |y| := by
        rw [abs_of_neg (by linarith)]
        linarith
      exact not_summable_of_one_lt_abs hneg hs
    · by_contra hnot
      have h1le : (1 : ℝ) ≤ y := le_of_not_gt hnot
      rcases lt_or_eq_of_le h1le with hygt | hyeq
      · have hypos : 0 < y := by linarith
        have hposabs : (1 : ℝ) < |y| := by
          rw [abs_of_pos hypos]
          exact hygt
        exact not_summable_of_one_lt_abs hposabs hs
      · rw [← hyeq] at hs
        exact not_summable_one hs
  · rintro ⟨hy1, hy2⟩
    rcases eq_or_lt_of_le hy1 with hyeq | hygt
    · rw [← hyeq]
      have hanti : Antitone (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) := by
        intro a b hab
        have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
        have hle : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by
          have h := Nat.add_le_add_right hab 1
          exact_mod_cast h
        exact one_div_le_one_div_of_le ha hle
      have hf0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      obtain ⟨l, hl⟩ := Antitone.tendsto_alternating_series_of_tendsto_zero hanti hf0
      have hsum : Tendsto
          (fun n : ℕ => ∑ i ∈ Finset.range n, ((-1 : ℝ) ^ (i + 1) / (i + 1 : ℝ)))
          atTop (𝓝 (-l)) := by
        have h := hl.neg
        convert h using 1
        · funext n
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_succ]
          ring
      exact summable_conditional_of_tendsto hsum
    · have habs : |y| < 1 := abs_lt.mpr ⟨hygt, hy2⟩
      have hgeom : Summable (fun n : ℕ => |y| ^ n) :=
        summable_geometric_of_abs_lt_one (by simpa using habs)
      have hgeom' : Summable (fun n : ℕ => |y| * |y| ^ n) := hgeom.mul_left |y|
      have hbound : ∀ n : ℕ, ‖y ^ (n + 1) / (n + 1 : ℝ)‖ ≤ |y| * |y| ^ n := by
        intro n
        rw [norm_term_eq, pow_succ']
        have hden : (1 : ℝ) ≤ (n + 1 : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        exact div_le_self (by positivity) hden
      have huncond : Summable (fun n : ℕ => y ^ (n + 1) / (n + 1 : ℝ)) :=
        Summable.of_norm_bounded hgeom' hbound
      refine Summable.mono_filter (f := fun n : ℕ => y ^ (n + 1) / (n + 1 : ℝ))
        (L₁ := SummationFilter.conditional ℕ)
        (L₂ := SummationFilter.unconditional ℕ) huncond ?_
      simpa using (SummationFilter.le_atTop : (SummationFilter.conditional ℕ).filter ≤ atTop)

private lemma term_eq (x : ℝ) (n : ℕ) :
    term x n = (x / 3) ^ (n + 1) / (n + 1 : ℝ) := by
  unfold term
  have h3 : (3 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [div_pow]
  field_simp

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt
  intro x
  unfold convergesAt
  have hfun : (fun n : ℕ => term x n) =
      fun n : ℕ => (x / 3) ^ (n + 1) / (n + 1 : ℝ) := by
    funext n
    exact term_eq x n
  rw [hfun, summable_div_succ_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Set.mem_Ico]
    constructor <;> linarith
  · intro hx
    rw [Set.mem_Ico] at hx
    constructor <;> linarith

end

end awesome_exams.ma127.final.y2022_spring.p1_1
