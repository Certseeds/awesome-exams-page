module

public import awesome_exams.ma102a.midterm.y2021_spring.p4.statement

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2021_spring.p4

open Set Topology

public section

private noncomputable def polarF (rt : ℝ × ℝ) : ℝ × ℝ :=
  (rt.1 * Real.cos rt.2, rt.1 * Real.sin rt.2)

private lemma continuous_polarF : Continuous polarF := by
  unfold polarF
  fun_prop

private lemma norm_complex_mk (x y : ℝ) :
    ‖(⟨x, y⟩ : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_mk]
  congr 1
  ring

private lemma mem_E1_iff {p : ℝ × ℝ} :
    p ∈ E1 ↔ p.1 ^ 2 + p.2 ^ 2 < 1 ∧ (p.2 ≠ 0 ∨ p.1 < 0) := by
  constructor
  · rintro ⟨r, θ, hr0, hr1, hθ0, hθ2, hx, hy⟩
    have hr2 : r ^ 2 < 1 := by nlinarith
    have hnorm : p.1 ^ 2 + p.2 ^ 2 = r ^ 2 := by
      rw [hx, hy]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    refine ⟨by rw [hnorm]; exact hr2, ?_⟩
    by_contra h
    simp only [not_or, not_not] at h
    have hsin : Real.sin θ = 0 := by
      have hmul : r * Real.sin θ = 0 := by rw [← hy, h.1]
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hr0)
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    have h0n : (0 : ℝ) < (n : ℝ) := by
      by_contra hle
      push Not at hle
      have := mul_nonpos_of_nonpos_of_nonneg hle Real.pi_pos.le
      nlinarith
    have h2n : (n : ℝ) < 2 := by
      have hmul : (n : ℝ) * Real.pi < 2 * Real.pi := by rw [hn]; exact hθ2
      nlinarith [Real.pi_pos]
    have hnZ : n = 1 := by
      have h1 : (0 : ℤ) < n := by exact_mod_cast h0n
      have h2 : n < (2 : ℤ) := by exact_mod_cast h2n
      omega
    subst hnZ
    simp only [Int.cast_one, one_mul] at hn
    rw [← hn, Real.cos_pi] at hx
    nlinarith [h.2]
  · rintro ⟨hR, hcond⟩
    set r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2) with hrdef
    have hsum_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      rcases hcond with h | h
      · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg p.1]
      · have hx : p.1 ≠ 0 := ne_of_lt h
        have := sq_pos_of_ne_zero hx; nlinarith [sq_nonneg p.2]
    have hr0 : 0 < r := Real.sqrt_pos.mpr hsum_pos
    have hr1 : r < 1 := by
      rw [hrdef, Real.sqrt_lt' zero_lt_one]
      nlinarith [hR]
    set z : ℂ := ⟨p.1, p.2⟩ with hzdef
    have hnorm : ‖z‖ = r := by rw [hzdef, norm_complex_mk, ← hrdef]
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hnorm
      linarith
    have hsin : Real.sin z.arg = p.2 / r := by rw [Complex.sin_arg, hnorm]
    have hcos : Real.cos z.arg = p.1 / r := by rw [Complex.cos_arg hz0, hnorm]
    have hmul_sin : ∀ t : ℝ, Real.sin t = Real.sin z.arg → r * Real.sin t = p.2 := by
      intro t ht
      rw [ht, hsin]
      field_simp [ne_of_gt hr0]
    have hmul_cos : ∀ t : ℝ, Real.cos t = Real.cos z.arg → r * Real.cos t = p.1 := by
      intro t ht
      rw [ht, hcos]
      field_simp [ne_of_gt hr0]
    by_cases harg : 0 < z.arg
    · refine ⟨r, z.arg, hr0, hr1, harg, ?_, (hmul_cos _ rfl).symm, (hmul_sin _ rfl).symm⟩
      have := Complex.arg_le_pi z
      linarith [Real.pi_pos]
    · push Not at harg
      by_cases hy : p.2 ≠ 0
      · have harg_ne : z.arg ≠ 0 := by
          intro h0
          have := Complex.arg_eq_zero_iff.mp h0
          exact hy this.2
        have harg_lt : z.arg < 0 := lt_of_le_of_ne harg harg_ne
        have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
        refine ⟨r, z.arg + 2 * Real.pi, hr0, hr1, by linarith [Real.pi_pos],
          by linarith, ?_, ?_⟩
        · rw [Real.cos_add_two_pi]
          exact (hmul_cos _ rfl).symm
        · rw [Real.sin_add_two_pi]
          exact (hmul_sin _ rfl).symm
      · have hy0 : p.2 = 0 := not_not.mp hy
        have hx : p.1 < 0 := by
          rcases hcond with h | h
          · exact absurd hy0 h
          · exact h
        refine ⟨r, Real.pi, hr0, hr1, Real.pi_pos, by linarith [Real.pi_pos], ?_, ?_⟩
        · rw [Real.cos_pi, mul_neg, mul_one]
          have hr_eq : r = -p.1 := by
            have hsq : r ^ 2 = (-p.1) ^ 2 := by
              rw [show r ^ 2 = p.1 ^ 2 + p.2 ^ 2 from Real.sq_sqrt hsum_pos.le, hy0]
              ring
            nlinarith [hr0]
          rw [hr_eq]
          ring
        · rw [Real.sin_pi, mul_zero]
          exact hy0

private lemma isOpen_E1 : IsOpen E1 := by
  have heq : E1 = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} ∩
      ({p : ℝ × ℝ | p.2 ≠ 0} ∪ {p : ℝ × ℝ | p.1 < 0}) := by
    ext p
    simp only [mem_E1_iff, mem_inter_iff, mem_ofPred_eq, mem_union]
  rw [heq]
  apply IsOpen.inter
  · exact isOpen_lt (by fun_prop) continuous_const
  · apply IsOpen.union
    · exact isOpen_ne_fun continuous_snd continuous_const
    · exact isOpen_lt continuous_fst continuous_const

private lemma E1_eq_image :
    E1 = polarF '' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
  ext p
  constructor
  · rintro ⟨r, θ, hr0, hr1, hθ0, hθ2, hx, hy⟩
    refine ⟨(r, θ), ⟨⟨hr0, hr1⟩, ⟨hθ0, hθ2⟩⟩, ?_⟩
    simp only [Prod.ext_iff, polarF]
    exact ⟨hx.symm, hy.symm⟩
  · rintro ⟨⟨r, θ⟩, ⟨⟨hr0, hr1⟩, ⟨hθ0, hθ2⟩⟩, h⟩
    exact ⟨r, θ, hr0, hr1, hθ0, hθ2, (congrArg Prod.fst h).symm,
      (congrArg Prod.snd h).symm⟩

private lemma image_closure_polarF :
    polarF '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  ext p
  constructor
  · rintro ⟨⟨r, θ⟩, ⟨⟨hr0, hr1⟩, hθ⟩, rfl⟩
    change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 ≤ 1
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq θ]
    rw [hsq]
    nlinarith
  · intro hp
    simp only [mem_ofPred_eq] at hp
    set r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2) with hrdef
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hr1 : r ≤ 1 := by
      rw [hrdef, Real.sqrt_le_left zero_lt_one.le]
      nlinarith
    by_cases hr : r = 0
    · have hx : p.1 = 0 := by nlinarith [sq_nonneg p.2]
      have hy : p.2 = 0 := by nlinarith [sq_nonneg p.1]
      refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by positivity⟩⟩, ?_⟩
      simp only [Prod.ext_iff, polarF, zero_mul]
      exact ⟨hx.symm, hy.symm⟩
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      set z : ℂ := ⟨p.1, p.2⟩ with hzdef
      have hnorm : ‖z‖ = r := by rw [hzdef, norm_complex_mk, ← hrdef]
      have hz0 : z ≠ 0 := by
        intro h
        rw [h, norm_zero] at hnorm
        linarith
      have hsin : Real.sin z.arg = p.2 / r := by rw [Complex.sin_arg, hnorm]
      have hcos : Real.cos z.arg = p.1 / r := by rw [Complex.cos_arg hz0, hnorm]
      by_cases harg : 0 ≤ z.arg
      · refine ⟨(r, z.arg), ⟨⟨hr0, hr1⟩,
          ⟨harg, le_trans (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩⟩, ?_⟩
        simp only [Prod.ext_iff, polarF]
        constructor
        · rw [hcos]; field_simp [ne_of_gt hrpos]
        · rw [hsin]; field_simp [ne_of_gt hrpos]
      · push Not at harg
        have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
        refine ⟨(r, z.arg + 2 * Real.pi), ⟨⟨hr0, hr1⟩,
          ⟨by linarith [Real.pi_pos], by linarith⟩⟩, ?_⟩
        simp only [Prod.ext_iff, polarF, Real.cos_add_two_pi, Real.sin_add_two_pi]
        constructor
        · rw [hcos]; field_simp [ne_of_gt hrpos]
        · rw [hsin]; field_simp [ne_of_gt hrpos]

private lemma closure_E1 :
    closure E1 = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  have hclU : closure (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) =
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    rw [closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1),
      closure_Ioo (by positivity : (0 : ℝ) ≠ 2 * Real.pi)]
  have hcompact : IsCompact (polarF ''
      closure (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) := by
    rw [hclU]
    exact (isCompact_Icc.prod isCompact_Icc).image continuous_polarF
  rw [E1_eq_image]
  have hcl_img : closure (polarF ''
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) =
      polarF '' closure (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
    apply Subset.antisymm
    · exact closure_minimal (Set.image_mono subset_closure) hcompact.isClosed
    · exact image_closure_subset_closure_image continuous_polarF
  rw [hcl_img, hclU, image_closure_polarF]

theorem p4_1 : p4_1_stmt := by
  refine ⟨isOpen_E1.interior_eq, closure_E1, ?_⟩
  have hfr : frontier E1 = closure E1 \ interior E1 := rfl
  rw [hfr, closure_E1, isOpen_E1.interior_eq]
  ext p
  simp only [mem_sdiff, mem_ofPred_eq, mem_E1_iff]
  constructor
  · rintro ⟨hD, hnot⟩
    push Not at hnot
    by_cases hlt : p.1 ^ 2 + p.2 ^ 2 < 1
    · obtain ⟨hy, hx0⟩ := hnot hlt
      have hx1 : p.1 < 1 := by
        nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      exact Or.inl ⟨hx0, hx1, hy⟩
    · exact Or.inr (le_antisymm hD (le_of_not_gt hlt))
  · rintro (⟨hx0, hx1, hy⟩ | hC)
    · refine ⟨by nlinarith [sq_nonneg p.2], ?_⟩
      rintro ⟨hlt, hcond⟩
      rcases hcond with h1 | h1
      · exact h1 hy
      · nlinarith
    · exact ⟨by linarith, by rintro ⟨hlt, _⟩; linarith⟩

theorem p4_2 : p4_2_stmt := by
  have hint : interior E2 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
    obtain ⟨ε, hε, hball⟩ := hz
    obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn
      (show z.1 - ε / 2 < z.1 + ε / 2 by linarith)
    obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn
      (show z.2 - ε / 2 < z.2 + ε / 2 by linarith)
    have hmem : ((q1 : ℝ), (q2 : ℝ)) ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      constructor <;> rw [abs_lt] <;> constructor <;> linarith
    have hE2 := hball hmem
    rcases hE2.1 with h | h
    · exact Rat.not_irrational q1 h
    · exact Rat.not_irrational q2 h
  have hclosure : closure E2 = {p : ℝ × ℝ | |p.1| ≤ 1 ∧ |p.2| ≤ 1} := by
    have hclosed : IsClosed {p : ℝ × ℝ | |p.1| ≤ 1 ∧ |p.2| ≤ 1} := by
      have heq : {p : ℝ × ℝ | |p.1| ≤ 1 ∧ |p.2| ≤ 1} =
          {p : ℝ × ℝ | |p.1| ≤ 1} ∩ {p : ℝ × ℝ | |p.2| ≤ 1} := rfl
      rw [heq]
      apply IsClosed.inter
      · exact isClosed_le (by fun_prop) continuous_const
      · exact isClosed_le (by fun_prop) continuous_const
    apply Subset.antisymm
    · apply closure_minimal _ hclosed
      intro p hp
      obtain ⟨h1, h2⟩ := abs_lt.mp hp.2.1
      obtain ⟨h3, h4⟩ := abs_lt.mp hp.2.2
      exact ⟨abs_le.mpr ⟨h1.le, h2.le⟩, abs_le.mpr ⟨h3.le, h4.le⟩⟩
    · intro z hz
      simp only [mem_ofPred_eq] at hz
      have hz1 := abs_le.mp hz.1
      have hz2 := abs_le.mp hz.2
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hL1 : max (-1) (z.1 - ε / 2) < min 1 (z.1 + ε / 2) := by
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hL2 : max (-1) (z.2 - ε / 2) < min 1 (z.2 + ε / 2) := by
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      obtain ⟨a1, ha1irr, ha1l, ha1u⟩ := exists_irrational_btwn hL1
      obtain ⟨a2, ha2irr, ha2l, ha2u⟩ := exists_irrational_btwn hL2
      have hlow1 : -1 < a1 := lt_of_le_of_lt (le_max_left _ _) ha1l
      have hup1 : a1 < 1 := lt_of_lt_of_le ha1u (min_le_left _ _)
      have hlow2 : -1 < a2 := lt_of_le_of_lt (le_max_left _ _) ha2l
      have hup2 : a2 < 1 := lt_of_lt_of_le ha2u (min_le_left _ _)
      have hlow1' : z.1 - ε / 2 < a1 := lt_of_le_of_lt (le_max_right _ _) ha1l
      have hup1' : a1 < z.1 + ε / 2 := lt_of_lt_of_le ha1u (min_le_right _ _)
      have hlow2' : z.2 - ε / 2 < a2 := lt_of_le_of_lt (le_max_right _ _) ha2l
      have hup2' : a2 < z.2 + ε / 2 := lt_of_lt_of_le ha2u (min_le_right _ _)
      refine ⟨(a1, a2), ⟨Or.inl ha1irr, abs_lt.mpr ⟨hlow1, hup1⟩,
        abs_lt.mpr ⟨hlow2, hup2⟩⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      constructor <;> rw [abs_lt] <;> constructor <;> linarith
  refine ⟨hint, hclosure, ?_⟩
  have hfr : frontier E2 = closure E2 \ interior E2 := rfl
  rw [hfr, hclosure, hint, sdiff_empty]

theorem p4 : p4_stmt := ⟨p4_1, p4_2⟩

end

end awesome_exams.ma102a.midterm.y2021_spring.p4
