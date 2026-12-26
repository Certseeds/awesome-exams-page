module

public import awesome_exams.ma127.midterm.y2019_spring.p1_2.statement
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p1_2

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

private lemma series12_of_closer {a : ℕ → ℝ} {x y : ℝ}
    (hx : series12 a x) (hx1 : x ≠ 1) (hy : |y - 1| < |x - 1|) :
    series12 a y := by
  set f : ℕ → ℝ := fun n : ℕ => a (n + 1) * (x - 1) ^ (n + 1) with hfdef
  set g : ℕ → ℝ := fun n : ℕ => a (n + 1) * (y - 1) ^ (n + 1) with hgdef
  have hxsum : Summable f (SummationFilter.conditional ℕ) := hx
  have hzero : Tendsto f atTop (𝓝 (0 : ℝ)) := tendsto_terms_zero_of_conditional hxsum
  have hsmall : ∀ᶠ n in atTop, ‖f n‖ < 1 :=
    hzero.norm.eventually (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  have hxden : |x - 1| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hx1)
  set r : ℝ := |y - 1| / |x - 1| with hrdef
  have hr0 : 0 ≤ r := div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hr1 : r < 1 := by
    rw [hrdef, div_lt_one (abs_pos.mpr (sub_ne_zero.mpr hx1))]
    exact hy
  have hgeom : Summable (fun n : ℕ => |y - 1| / |x - 1| * (|y - 1| / |x - 1|) ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left r
  have hbound : ∀ᶠ n in atTop,
      ‖g n‖ ≤ |y - 1| / |x - 1| * (|y - 1| / |x - 1|) ^ n := by
    filter_upwards [hsmall] with n hn
    have hxd : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have hp : (y - 1) ^ (n + 1) =
        (x - 1) ^ (n + 1) * ((y - 1) / (x - 1)) ^ (n + 1) := by
      rw [← mul_pow]
      field_simp [hxd]
    have hratio : g n = f n * ((y - 1) / (x - 1)) ^ (n + 1) := by
      simp only [hfdef, hgdef]
      rw [hp]
      ring
    have hnorm_ratio : ‖((y - 1) / (x - 1)) ^ (n + 1)‖ =
        (|y - 1| / |x - 1|) ^ (n + 1) := by
      calc
        ‖((y - 1) / (x - 1)) ^ (n + 1)‖
            = ‖(y - 1) / (x - 1)‖ ^ (n + 1) := norm_pow _ _
        _ = (|y - 1| / |x - 1|) ^ (n + 1) := by
          rw [Real.norm_eq_abs, abs_div]
    calc
      ‖g n‖ = ‖f n‖ * ‖((y - 1) / (x - 1)) ^ (n + 1)‖ := by
        rw [hratio, norm_mul]
      _ = ‖f n‖ * r ^ (n + 1) := by rw [hnorm_ratio]
      _ ≤ 1 * r ^ (n + 1) := by
        exact mul_le_mul_of_nonneg_right hn.le (pow_nonneg hr0 _)
      _ = r * r ^ n := by
        rw [one_mul, pow_succ]
        ring
  have hgs : Summable g := Summable.of_norm_bounded_eventually_nat hgeom hbound
  refine Summable.mono_filter (f := g) (L₁ := SummationFilter.conditional ℕ)
    (L₂ := SummationFilter.unconditional ℕ) hgs ?_
  simpa using (SummationFilter.le_atTop :
    (SummationFilter.conditional ℕ).filter ≤ atTop)

theorem p1_2 : p1_2_stmt := by
  intro a h0 h2 x
  constructor
  · intro hx
    by_cases hxeq1 : x = 1
    · subst x
      norm_num
    rcases lt_trichotomy |x - 1| (1 : ℝ) with hlt | heq | hgt
    · rw [abs_lt] at hlt
      constructor <;> linarith
    · have hsq : (x - 1) ^ 2 = 1 := by
        have := congrArg (fun t : ℝ => t ^ 2) heq
        simpa [sq_abs] using this
      rcases sq_eq_one_iff.mp hsq with h | h
      · exfalso
        have hx2 : x = 2 := by linarith
        exact h2 (by rwa [← hx2])
      · have hx0 : x = 0 := by linarith
        subst x
        constructor <;> norm_num
    · exfalso
      have h2series : series12 a 2 := by
        refine series12_of_closer hx hxeq1 ?_
        have h21 : |(2 : ℝ) - 1| = 1 := by norm_num
        rw [h21]
        exact hgt
      exact h2 h2series
  · rintro ⟨hx0, hx2⟩
    by_cases hxzero : x = 0
    · subst x
      exact h0
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxzero)
      have hdist : |x - 1| < |(0 : ℝ) - 1| := by
        have h : |x - 1| < 1 := by
          rw [abs_lt]
          constructor <;> linarith
        simpa using h
      exact series12_of_closer h0 (by norm_num) hdist

end

end awesome_exams.ma127.midterm.y2019_spring.p1_2
