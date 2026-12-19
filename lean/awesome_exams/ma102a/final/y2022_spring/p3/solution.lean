module

public import awesome_exams.ma102a.final.y2022_spring.p3.statement
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2022_spring.p3

open Set Filter Topology
open scoped Topology Convex

public section

/-! # 第 3 题解答 -/

private noncomputable def g1 (z : ℂ) : ℝ := z.im - (z.re ^ 2 / 4 - 1)
private noncomputable def g2 (z : ℂ) : ℝ := 2 - z.re - z.im
private def gC (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

private lemma g1_cont : Continuous g1 := by
  unfold g1
  fun_prop

private lemma g2_cont : Continuous g2 := by
  unfold g2
  fun_prop

private lemma gC_cont : Continuous gC := by
  unfold gC
  fun_prop

private lemma gC_eq_norm_sq (z : ℂ) : gC z = ‖z‖ ^ 2 := by
  rw [gC, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma convex_strict_comb {a b u v u0 v0 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u0 < u) (hv : v0 < v) : a * u0 + b * v0 < a * u + b * v := by
  have hpos : 0 < a * (u - u0) + b * (v - v0) := by
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hb1 : b = 1 := by linarith
      rw [← ha0, zero_mul, zero_add, hb1, one_mul]
      linarith
    · have h1 : 0 < a * (u - u0) := mul_pos hapos (sub_pos.mpr hu)
      have h2 : 0 ≤ b * (v - v0) := mul_nonneg hb (sub_pos.mpr hv).le
      linarith
  linarith

private lemma square_convex_comb {a b X Y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * X + b * Y) ^ 2 ≤ a * X ^ 2 + b * Y ^ 2 := by
  have hb' : b = 1 - a := by linarith
  have hnonneg : 0 ≤ a * (1 - a) * (X - Y) ^ 2 := by
    apply mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
  have hid : a * X ^ 2 + b * Y ^ 2 - (a * X + b * Y) ^ 2 =
      a * (1 - a) * (X - Y) ^ 2 := by
    rw [hb']; ring
  linarith

private lemma E1_eq_ineq : E1 = {z : ℂ | 0 ≤ g1 z ∧ 0 ≤ g2 z} := by
  ext z
  simp only [E1, mem_ofPred_eq, g1, g2]
  constructor
  · intro h
    constructor <;> linarith [h.1, h.2]
  · intro h
    constructor <;> linarith [h.1, h.2]

private lemma E1Int_eq_ineq : E1Int = {z : ℂ | 0 < g1 z ∧ 0 < g2 z} := by
  ext z
  simp only [E1Int, mem_ofPred_eq, g1, g2]
  constructor
  · intro h
    constructor <;> linarith [h.1, h.2]
  · intro h
    constructor <;> linarith [h.1, h.2]

private lemma E1Cl_eq_ineq : E1Cl = {z : ℂ | 0 ≤ g1 z ∧ 0 ≤ g2 z} := by
  ext z
  simp only [E1Cl, mem_ofPred_eq, g1, g2]
  constructor
  · intro h
    constructor <;> linarith [h.1, h.2]
  · intro h
    constructor <;> linarith [h.1, h.2]

private lemma E1_eq_E1Cl : E1Cl = E1 := by
  rw [E1Cl_eq_ineq, ← E1_eq_ineq]

private lemma E1Int_open : IsOpen E1Int := by
  rw [E1Int_eq_ineq]
  have h1 : IsOpen {z : ℂ | 0 < g1 z} := by
    simpa only [Set.preimage, Set.mem_Ioi] using (isOpen_Ioi (a := (0 : ℝ))).preimage g1_cont
  have h2 : IsOpen {z : ℂ | 0 < g2 z} := by
    simpa only [Set.preimage, Set.mem_Ioi] using (isOpen_Ioi (a := (0 : ℝ))).preimage g2_cont
  simpa [Set.ofPred_and] using h1.inter h2

private lemma E1Int_subset_E1 : E1Int ⊆ E1 := by
  intro z hz
  rw [E1_eq_ineq, E1Int_eq_ineq] at *
  exact ⟨le_of_lt hz.1, le_of_lt hz.2⟩

private lemma E1Int_convex : Convex ℝ E1Int := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  rw [E1Int_eq_ineq] at hx hy ⊢
  change 0 < g1 x ∧ 0 < g2 x at hx
  change 0 < g1 y ∧ 0 < g2 y at hy
  have hx' : (x.re ^ 2 / 4 - 1 < x.im) ∧ (x.im < 2 - x.re) := by
    simp only [g1, g2] at hx
    constructor <;> linarith [hx.1, hx.2]
  have hy' : (y.re ^ 2 / 4 - 1 < y.im) ∧ (y.im < 2 - y.re) := by
    simp only [g1, g2] at hy
    constructor <;> linarith [hy.1, hy.2]
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by
    rw [Complex.add_re, Complex.smul_re, Complex.smul_re]
    simp only [smul_eq_mul]
  have him : (a • x + b • y).im = a * x.im + b * y.im := by
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im]
    simp only [smul_eq_mul]
  change 0 < g1 (a • x + b • y) ∧ 0 < g2 (a • x + b • y)
  simp only [g1, g2]
  rw [hre, him]
  constructor
  · have hstrict : a * (x.re ^ 2 / 4 - 1) + b * (y.re ^ 2 / 4 - 1) <
        a * x.im + b * y.im :=
      convex_strict_comb ha.le hb.le hab hx'.1 hy'.1
    have hconv : (a * x.re + b * y.re) ^ 2 ≤ a * x.re ^ 2 + b * y.re ^ 2 :=
      square_convex_comb ha.le hb.le hab
    nlinarith
  · have hstrict : a * x.im + b * y.im < a * (2 - x.re) + b * (2 - y.re) :=
      convex_strict_comb ha.le hb.le hab hx'.2 hy'.2
    nlinarith

private lemma E1Int_nonempty : E1Int.Nonempty := by
  refine ⟨0, ?_⟩
  simp only [E1Int, mem_ofPred_eq, Complex.zero_re, Complex.zero_im]
  norm_num

private lemma interior_E1 : interior E1 = E1Int := by
  apply Subset.antisymm
  · intro z hz
    have hzE : z ∈ E1 := interior_subset hz
    rw [E1_eq_ineq] at hzE
    have hnhd : E1 ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hz
    obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp hnhd
    rw [E1Int_eq_ineq]
    constructor
    · by_contra hnot
      have hg1le : g1 z ≤ 0 := le_of_not_gt hnot
      have hg1zero : g1 z = 0 := le_antisymm hg1le hzE.1
      let w : ℂ := z - ((ε / 2 : ℝ) : ℂ) * Complex.I
      have hwball : w ∈ Metric.ball z ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hwz : w - z = -(((ε / 2 : ℝ) : ℂ) * Complex.I) := by
          dsimp [w]; ring
        rw [hwz, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
        have hnorm : ‖(ε / 2 : ℝ)‖ = ε / 2 := by
          rw [Real.norm_eq_abs, abs_of_pos (half_pos hεpos)]
        rw [hnorm]
        linarith
      have hwE : w ∈ E1 := hball hwball
      rw [E1_eq_ineq] at hwE
      have hg1w : g1 w = g1 z - ε / 2 := by
        dsimp [w, g1]
        simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      linarith [hwE.1, hg1w]
    · by_contra hnot
      have hg2le : g2 z ≤ 0 := le_of_not_gt hnot
      have hg2zero : g2 z = 0 := le_antisymm hg2le hzE.2
      let w : ℂ := z + ((ε / 2 : ℝ) : ℂ)
      have hwball : w ∈ Metric.ball z ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hwz : w - z = ((ε / 2 : ℝ) : ℂ) := by
          dsimp [w]; abel
        rw [hwz, Complex.norm_real]
        rw [Real.norm_eq_abs, abs_of_pos (half_pos hεpos)]
        linarith
      have hwE : w ∈ E1 := hball hwball
      rw [E1_eq_ineq] at hwE
      have hg2w : g2 w = g2 z - ε / 2 := by
        dsimp [w, g2]
        ring
      linarith [hwE.2, hg2w]
  · exact interior_maximal E1Int_subset_E1 E1Int_open


private lemma E1_convex : Convex ℝ E1 := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  rw [E1_eq_ineq] at hx hy ⊢
  change 0 ≤ g1 x ∧ 0 ≤ g2 x at hx
  change 0 ≤ g1 y ∧ 0 ≤ g2 y at hy
  have hx' : (x.re ^ 2 / 4 - 1 ≤ x.im) ∧ (x.im ≤ 2 - x.re) := by
    simp only [g1, g2] at hx
    constructor <;> linarith [hx.1, hx.2]
  have hy' : (y.re ^ 2 / 4 - 1 ≤ y.im) ∧ (y.im ≤ 2 - y.re) := by
    simp only [g1, g2] at hy
    constructor <;> linarith [hy.1, hy.2]
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by
    rw [Complex.add_re, Complex.smul_re, Complex.smul_re]
    simp only [smul_eq_mul]
  have him : (a • x + b • y).im = a * x.im + b * y.im := by
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im]
    simp only [smul_eq_mul]
  change 0 ≤ g1 (a • x + b • y) ∧ 0 ≤ g2 (a • x + b • y)
  simp only [g1, g2]
  rw [hre, him]
  constructor
  · have hcomb : a * (x.re ^ 2 / 4 - 1) + b * (y.re ^ 2 / 4 - 1) ≤
        a * x.im + b * y.im :=
      add_le_add (mul_le_mul_of_nonneg_left hx'.1 ha.le)
        (mul_le_mul_of_nonneg_left hy'.1 hb.le)
    have hconv : (a * x.re + b * y.re) ^ 2 ≤ a * x.re ^ 2 + b * y.re ^ 2 :=
      square_convex_comb ha.le hb.le hab
    nlinarith
  · have hcomb : a * x.im + b * y.im ≤ a * (2 - x.re) + b * (2 - y.re) :=
      add_le_add (mul_le_mul_of_nonneg_left hx'.2 ha.le)
        (mul_le_mul_of_nonneg_left hy'.2 hb.le)
    nlinarith

private lemma E1_closed : IsClosed E1 := by
  rw [E1_eq_ineq]
  have h1 : IsClosed {z : ℂ | 0 ≤ g1 z} := by
    simpa only [Set.preimage, Set.mem_Ici] using (isClosed_Ici (a := (0 : ℝ))).preimage g1_cont
  have h2 : IsClosed {z : ℂ | 0 ≤ g2 z} := by
    simpa only [Set.preimage, Set.mem_Ici] using (isClosed_Ici (a := (0 : ℝ))).preimage g2_cont
  simpa [Set.ofPred_and] using h1.inter h2

private lemma E1_closure : closure E1 = E1Cl := by
  rw [E1_eq_E1Cl]
  exact E1_closed.closure_eq

private lemma E1_closure_int : closure E1Int = E1 := by
  calc closure E1Int = closure (interior E1) := by rw [interior_E1]
    _ = closure E1 := E1_convex.closure_interior_eq_closure_of_nonempty_interior (by
      rw [interior_E1]; exact E1Int_nonempty)
    _ = E1 := E1_closed.closure_eq

private lemma E1_closedRegion : IsClosedRegion E1 := by
  refine ⟨E1Int, ⟨E1Int_open, ?_⟩, E1_closure_int.symm⟩
  exact E1Int_convex.isConnected E1Int_nonempty

private lemma E1_not_region : ¬ IsRegion E1 := by
  intro hreg
  have hopen : IsOpen E1 := hreg.1
  have hEq : E1 = E1Int := by
    calc E1 = interior E1 := hopen.interior_eq.symm
      _ = E1Int := interior_E1
  have h2E : (2 : ℂ) ∈ E1 := by
    simp [E1]
    norm_num
  have h2I : (2 : ℂ) ∈ E1Int := hEq ▸ h2E
  norm_num [E1Int] at h2I


private lemma norm_eq_one_of_gC_eq_one {z : ℂ} (hz : gC z = 1) : ‖z‖ = 1 := by
  have hsq : ‖z‖ ^ 2 = 1 := by rw [← gC_eq_norm_sq]; exact hz
  have h := congrArg Real.sqrt hsq
  simpa [Real.sqrt_sq (norm_nonneg z)] using h

private lemma E2_eq_compl : E2 = (gC ⁻¹' {1})ᶜ := by
  ext z
  simp [E2, gC]

private lemma E2_open : IsOpen E2 := by
  rw [E2_eq_compl]
  exact isOpen_compl_iff.mpr (isClosed_singleton.preimage gC_cont)

private lemma E2Int_eq_E2 : E2Int = E2 := rfl

private lemma interior_E2 : interior E2 = E2Int := by
  rw [E2Int_eq_E2]
  exact E2_open.interior_eq

private lemma E2_closure : closure E2 = Set.univ := by
  rw [eq_univ_iff_forall]
  intro z
  by_cases hz : z ∈ E2
  · exact subset_closure hz
  · have hg : gC z = 1 := by
      have h : ¬ (z.re ^ 2 + z.im ^ 2 ≠ 1) := hz
      have h' : z.re ^ 2 + z.im ^ 2 = 1 := by
        by_contra hne; exact h hne
      simpa [gC] using h'
    have hnorm : ‖z‖ = 1 := norm_eq_one_of_gC_eq_one hg
    rw [Metric.mem_closure_iff]
    intro ε hε
    let w : ℂ := ((1 + ε / 2 : ℝ) : ℂ) * z
    refine ⟨w, ?_, ?_⟩
    · have hw_norm : ‖w‖ = 1 + ε / 2 := by
        dsimp [w]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [half_pos hε]), hnorm, mul_one]
      have hgw : gC w = (1 + ε / 2) ^ 2 := by
        rw [gC_eq_norm_sq, hw_norm]
      change w ∈ E2
      change gC w ≠ 1
      rw [hgw]
      have hpos : 1 < (1 + ε / 2) ^ 2 := by
        nlinarith [half_pos hε, sq_nonneg (ε / 2)]
      linarith
    · rw [dist_eq_norm]
      have hwz : z - w = -(((ε / 2 : ℝ) : ℂ) * z) := by
        dsimp [w]
        push_cast
        ring
      rw [hwz, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hε), hnorm, mul_one]
      linarith [half_lt_self hε]

private lemma E2_not_region : ¬ IsRegion E2 := by
  let U : Set ℂ := {z : ℂ | gC z < 1}
  let V : Set ℂ := {z : ℂ | 1 < gC z}
  have hUopen : IsOpen U := by
    have := (isOpen_Iio (a := (1 : ℝ))).preimage gC_cont
    simpa only [U, Set.preimage, Set.mem_Iio] using this
  have hVopen : IsOpen V := by
    have := (isOpen_Ioi (a := (1 : ℝ))).preimage gC_cont
    simpa only [V, Set.preimage, Set.mem_Ioi] using this
  have hsub : E2 ⊆ U ∪ V := by
    intro z hz
    have hg : gC z ≠ 1 := by
      intro h; apply hz; simpa [E2, gC] using h
    rcases lt_or_gt_of_ne hg with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hUn : (E2 ∩ U).Nonempty := by
    refine ⟨0, ?_, ?_⟩
    · simp [E2]
    · simp [U, gC]
  have hVn : (E2 ∩ V).Nonempty := by
    refine ⟨(2 : ℂ), ?_, ?_⟩
    · simp [E2]
      norm_num
    · simp [V, gC]
  have hnotpre : ¬ IsPreconnected E2 := by
    intro hp
    have h := hp U V hUopen hVopen hsub hUn hVn
    rcases h with ⟨z, hzE, hzUV⟩
    rcases hzUV with ⟨hzU, hzV⟩
    simp only [U, V, mem_ofPred_eq] at hzU hzV
    linarith
  intro hreg
  exact hnotpre hreg.2.isPreconnected

private lemma E2_not_closedRegion : ¬ IsClosedRegion E2 := by
  intro hcr
  rcases hcr with ⟨U, hUreg, hEq⟩
  have hclosed : IsClosed E2 := by
    rw [hEq]
    exact isClosed_closure
  have hclosure_eq : closure E2 = E2 := hclosed.closure_eq
  have huniv : E2 = Set.univ := by
    rw [← hclosure_eq, E2_closure]
  have h1mem : (1 : ℂ) ∈ E2 := by
    rw [huniv]; trivial
  have h1not : (1 : ℂ) ∉ E2 := by
    simp [E2]
  exact h1not h1mem


private lemma E3Int_eq_E3 : E3Int = E3 := rfl

private lemma E3_eq_ineq : E3 = {z : ℂ | 0 < gC z ∧ gC z < 1} := by
  ext z
  simp [E3, gC]

private lemma E3_open : IsOpen E3 := by
  rw [E3_eq_ineq]
  have h1 : IsOpen {z : ℂ | 0 < gC z} := by
    simpa only [Set.preimage, Set.mem_Ioi] using (isOpen_Ioi (a := (0 : ℝ))).preimage gC_cont
  have h2 : IsOpen {z : ℂ | gC z < 1} := by
    simpa only [Set.preimage, Set.mem_Iio] using (isOpen_Iio (a := (1 : ℝ))).preimage gC_cont
  simpa [Set.ofPred_and] using h1.inter h2

private lemma interior_E3 : interior E3 = E3Int := by
  rw [E3Int_eq_E3]
  exact E3_open.interior_eq

private lemma E3Cl_eq_ineq : E3Cl = {z : ℂ | gC z ≤ 1} := by
  ext z
  simp [E3Cl, gC]

private lemma E3Cl_closed : IsClosed E3Cl := by
  rw [E3Cl_eq_ineq]
  have h := (isClosed_Iic (a := (1 : ℝ))).preimage gC_cont
  simpa only [Set.preimage, Set.mem_Iic] using h

private lemma E3_subset_E3Cl : E3 ⊆ E3Cl := by
  intro z hz
  rw [E3Cl_eq_ineq]
  change gC z ≤ 1
  rw [E3_eq_ineq] at hz
  exact le_of_lt hz.2

private lemma E3_closure : closure E3 = E3Cl := by
  apply Subset.antisymm
  · exact closure_minimal E3_subset_E3Cl E3Cl_closed
  · intro z hz
    have hgz_le : gC z ≤ 1 := by
      rw [E3Cl_eq_ineq] at hz
      exact hz
    by_cases hg1 : gC z = 1
    · have hnorm : ‖z‖ = 1 := norm_eq_one_of_gC_eq_one hg1
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := min (1 / 2 : ℝ) (ε / 2)
      have htpos : 0 < t := lt_min (by norm_num) (half_pos hε)
      have htle_half : t ≤ 1 / 2 := min_le_left _ _
      have htle_eps : t ≤ ε / 2 := min_le_right _ _
      let w : ℂ := ((1 - t : ℝ) : ℂ) * z
      refine ⟨w, ?_, ?_⟩
      · have hw_norm : ‖w‖ = 1 - t := by
          dsimp [w]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith : 0 < 1 - t), hnorm, mul_one]
        have hgw : gC w = (1 - t) ^ 2 := by rw [gC_eq_norm_sq, hw_norm]
        rw [E3_eq_ineq]
        change 0 < gC w ∧ gC w < 1
        constructor
        · rw [hgw]; nlinarith
        · rw [hgw]; nlinarith [htpos, htle_half]
      · rw [dist_eq_norm]
        have hwz : z - w = ((t : ℝ) : ℂ) * z := by
          dsimp [w]
          push_cast
          ring
        rw [hwz, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos htpos, hnorm, mul_one]
        linarith [half_lt_self hε]
    · by_cases hg0 : gC z = 0
      · have hz0 : z = 0 := by
          have hn : ‖z‖ = 0 := by
            have hsq : ‖z‖ ^ 2 = 0 := by rw [← gC_eq_norm_sq]; exact hg0
            nlinarith [norm_nonneg z]
          exact norm_eq_zero.mp hn
        rw [Metric.mem_closure_iff]
        intro ε hε
        let t : ℝ := min (1 / 2 : ℝ) (ε / 2)
        have htpos : 0 < t := lt_min (by norm_num) (half_pos hε)
        have htlt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have htle_eps : t ≤ ε / 2 := min_le_right _ _
        let w : ℂ := ((t : ℝ) : ℂ)
        refine ⟨w, ?_, ?_⟩
        · rw [E3_eq_ineq]
          change 0 < gC w ∧ gC w < 1
          have hgw : gC w = t ^ 2 := by
            rw [gC_eq_norm_sq]
            dsimp [w]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
          constructor
          · rw [hgw]; nlinarith
          · rw [hgw]; nlinarith [htlt1, htpos]
        · rw [dist_eq_norm, hz0, zero_sub]
          dsimp [w]
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
          linarith [half_lt_self hε]
      · have hgpos : 0 < gC z := by
          have hgCnonneg : 0 ≤ gC z := by
            rw [gC]; positivity
          exact lt_of_le_of_ne hgCnonneg (Ne.symm hg0)
        have hglt : gC z < 1 := lt_of_le_of_ne hgz_le hg1
        have hzE3 : z ∈ E3 := by
          rw [E3_eq_ineq]
          exact ⟨hgpos, hglt⟩
        exact subset_closure hzE3

private lemma E3_radial_join (z : ℂ) (hz : z ∈ E3) :
    ∃ q : ℂ, ‖q‖ = 1 / 2 ∧ q ∈ Metric.sphere (0 : ℂ) (1 / 2) ∧
      JoinedIn E3 z q := by
  rw [E3_eq_ineq] at hz
  have hrpos : 0 < ‖z‖ := by
    have hsq : ‖z‖ ^ 2 = gC z := (gC_eq_norm_sq z).symm
    nlinarith [norm_nonneg z, hz.1, hz.2]
  have hrlt : ‖z‖ < 1 := by
    have hsq : ‖z‖ ^ 2 = gC z := (gC_eq_norm_sq z).symm
    nlinarith [norm_nonneg z, hz.1, hz.2]
  let c : ℝ := (1 / 2) / ‖z‖
  let q : ℂ := (c : ℂ) * z
  have hcpos : 0 < c := div_pos (by norm_num) hrpos
  have hqnorm : ‖q‖ = 1 / 2 := by
    dsimp [q]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos]
    dsimp [c]
    field_simp [ne_of_gt hrpos]
  have hqsphere : q ∈ Metric.sphere (0 : ℂ) (1 / 2) := by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
    exact hqnorm
  have hseg : [z -[ℝ] q] ⊆ E3 := by
    rw [segment_subset_iff]
    intro a b ha hb hab
    let s : ℝ := a + b * c
    have hs_pos : 0 < s := by
      have hb1 : b ≤ 1 := by linarith
      have hcpos' : 0 < c := hcpos
      have ha' : 0 ≤ a := ha
      rcases eq_or_lt_of_le ha' with ha0 | hapos
      · have hb1 : b = 1 := by linarith
        dsimp [s]
        rw [← ha0, zero_add, hb1, one_mul]
        exact hcpos
      · have h1 : 0 < a := hapos
        have h2 : 0 ≤ b * c := mul_nonneg hb hcpos.le
        dsimp [s]
        linarith
    have hw_eq : a • z + b • q = s • z := by
      dsimp [s, q]
      push_cast
      ring
    have hw_norm : ‖a • z + b • q‖ = a * ‖z‖ + b * (1 / 2) := by
      rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      dsimp [s, c]
      field_simp [ne_of_gt hrpos]
    have hn_gt0 : 0 < a * ‖z‖ + b * (1 / 2) := by
      rcases eq_or_lt_of_le ha with ha0 | hapos
      · have hb1 : b = 1 := by linarith
        rw [← ha0, zero_mul, zero_add, hb1, one_mul]
        norm_num
      · have h1 : 0 < a * ‖z‖ := mul_pos hapos hrpos
        have h2 : 0 ≤ b * (1 / 2) := mul_nonneg hb (by norm_num)
        linarith
    have hn_lt1 : a * ‖z‖ + b * (1 / 2) < 1 := by
      have hab_lin : a * ‖z‖ + b * (1 / 2) ≤ a * 1 + b * 1 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hrlt.le ha
        · exact mul_le_mul_of_nonneg_left (by norm_num : (1 / 2 : ℝ) ≤ 1) hb
      have hsum : a * 1 + b * 1 = 1 := by linarith
      rw [hsum] at hab_lin
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        rw [hb0, zero_mul, add_zero, ha1, one_mul]
        exact hrlt
      · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hstrict : b * (1 / 2) < b * 1 := mul_lt_mul_of_pos_left (by norm_num) hbpos
        have hle : a * ‖z‖ ≤ a * 1 := mul_le_mul_of_nonneg_left hrlt.le ha
        linarith
    rw [E3_eq_ineq]
    change 0 < gC (a • z + b • q) ∧ gC (a • z + b • q) < 1
    have hgw : gC (a • z + b • q) = (a * ‖z‖ + b * (1 / 2)) ^ 2 := by
      rw [gC_eq_norm_sq, hw_norm]
    constructor <;> nlinarith [hn_gt0, hn_lt1]
  exact ⟨q, hqnorm, hqsphere, JoinedIn.of_segment_subset hseg⟩

private lemma E3_pathConnected : IsPathConnected E3 := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hsphere_pc : IsPathConnected (Metric.sphere (0 : ℂ) (1 / 2)) :=
    isPathConnected_sphere hrank 0 (by norm_num)
  have hsphere_sub : Metric.sphere (0 : ℂ) (1 / 2) ⊆ E3 := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero] at hz
    rw [E3_eq_ineq]
    change 0 < gC z ∧ gC z < 1
    rw [gC_eq_norm_sq, hz]
    norm_num
  let mid : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hmid_mem : mid ∈ Metric.sphere (0 : ℂ) (1 / 2) := by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
    dsimp [mid]
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hmid_E3 : mid ∈ E3 := hsphere_sub hmid_mem
  have hjoin_mid : ∀ z ∈ E3, JoinedIn E3 z mid := by
    intro z hz
    obtain ⟨q, hqnorm, hqsphere, hzq⟩ := E3_radial_join z hz
    have hqmid : JoinedIn E3 q mid :=
      (hsphere_pc.joinedIn q hqsphere mid hmid_mem).mono hsphere_sub
    exact hzq.trans hqmid
  refine ⟨mid, hmid_E3, ?_⟩
  intro y hy
  exact (hjoin_mid y hy).symm

private lemma E3_region : IsRegion E3 :=
  ⟨E3_open, E3_pathConnected.isConnected⟩

private lemma E3_not_closedRegion : ¬ IsClosedRegion E3 := by
  intro hcr
  rcases hcr with ⟨U, hU, hEq⟩
  have hclosed : IsClosed E3 := by
    rw [hEq]
    exact isClosed_closure
  have hclEq : closure E3 = E3 := hclosed.closure_eq
  have h0cl : (0 : ℂ) ∈ closure E3 := by
    rw [E3_closure, E3Cl_eq_ineq]
    change gC 0 ≤ 1
    simp [gC]
  have h0E : (0 : ℂ) ∈ E3 := by
    rw [hclEq] at h0cl
    exact h0cl
  rw [E3_eq_ineq] at h0E
  change 0 < gC 0 ∧ gC 0 < 1 at h0E
  simp [gC] at h0E


private lemma E4_closed : IsClosed E4 := by
  have hcont : Continuous fun z : ℂ => z.re * z.im := by fun_prop
  rw [show E4 = (fun z : ℂ => z.re * z.im) ⁻¹' {1} by ext z; simp [E4]]
  exact isClosed_singleton.preimage hcont

private lemma E4Cl_eq_E4 : E4Cl = E4 := rfl

private lemma E4_closure : closure E4 = E4Cl := by
  rw [E4Cl_eq_E4]
  exact E4_closed.closure_eq

private lemma E4_interior_empty : interior E4 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  have hzE : z ∈ E4 := interior_subset hz
  have hz4 : z.re * z.im = 1 := by simpa [E4] using hzE
  have him_ne : z.im ≠ 0 := by
    intro him
    rw [him, mul_zero] at hz4
    norm_num at hz4
  have hnhd : E4 ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hz
  obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp hnhd
  let w : ℂ := z + ((ε / 2 : ℝ) : ℂ)
  have hwball : w ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hwz : w - z = ((ε / 2 : ℝ) : ℂ) := by
      dsimp [w]; ring
    rw [hwz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hεpos)]
    linarith
  have hwE : w ∈ E4 := hball hwball
  have hw4 : w.re * w.im = 1 := by simpa [E4] using hwE
  have hwprod : w.re * w.im = 1 + (ε / 2) * z.im := by
    have hwre : w.re = z.re + ε / 2 := by
      dsimp [w]
    have hwim : w.im = z.im := by
      dsimp [w]
      rw [add_zero]
    rw [hwre, hwim, add_mul, hz4]
  have hdelta : (ε / 2) * z.im ≠ 0 := mul_ne_zero (ne_of_gt (half_pos hεpos)) him_ne
  have hzero : (ε / 2) * z.im = 0 := by linarith
  exact hdelta hzero

private lemma E4_not_region : ¬ IsRegion E4 := by
  intro hreg
  have hopen : IsOpen E4 := hreg.1
  have hEq : E4 = interior E4 := hopen.interior_eq.symm
  rw [E4_interior_empty] at hEq
  have hmem : (1 + Complex.I : ℂ) ∈ E4 := by
    simp [E4, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im]
  have hmemEmpty : (1 + Complex.I : ℂ) ∈ (∅ : Set ℂ) := hEq ▸ hmem
  exact hmemEmpty

private lemma E4_not_closedRegion : ¬ IsClosedRegion E4 := by
  intro hcr
  rcases hcr with ⟨U, hUreg, hEq⟩
  have hUopen : IsOpen U := hUreg.1
  have hUne : U.Nonempty := hUreg.2.nonempty
  have hUsub : U ⊆ E4 := by
    intro z hz
    have hzcl : z ∈ closure U := subset_closure hz
    rw [hEq]
    exact hzcl
  have hUint : U ⊆ interior E4 := interior_maximal hUsub hUopen
  rw [E4_interior_empty] at hUint
  rcases hUne with ⟨z, hz⟩
  exact hUint hz


private lemma p3_1_proof : p3_1_stmt :=
  ⟨interior_E1, E1_closure, E1_closedRegion, E1_not_region⟩

private lemma p3_2_proof : p3_2_stmt :=
  ⟨interior_E2, E2_closure, E2_not_region, E2_not_closedRegion⟩

private lemma p3_3_proof : p3_3_stmt :=
  ⟨interior_E3, E3_closure, E3_region, E3_not_closedRegion⟩

private lemma p3_4_proof : p3_4_stmt :=
  ⟨E4_interior_empty, E4_closure, E4_not_region, E4_not_closedRegion⟩

theorem p3_1 : p3_1_stmt := p3_1_proof

theorem p3_2 : p3_2_stmt := p3_2_proof

theorem p3_3 : p3_3_stmt := p3_3_proof

theorem p3_4 : p3_4_stmt := p3_4_proof

theorem p3 : p3_stmt := ⟨p3_1, p3_2, p3_3, p3_4⟩

end

end awesome_exams.ma102a.final.y2022_spring.p3
