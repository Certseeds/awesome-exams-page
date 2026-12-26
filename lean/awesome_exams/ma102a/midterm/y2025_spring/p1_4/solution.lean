module

public import awesome_exams.ma102a.midterm.y2025_spring.p1_4.statement

import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Ring.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2025_spring.p1_4

public section

private lemma cone_isClosed : IsClosed E :=
  isClosed_le (by fun_prop) (by fun_prop)

private lemma exists_small_pos {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 4 ∧ t ∈ Metric.ball (0 : ℝ) ε := by
  have hpos : 0 < min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have hle : min (ε / 2) (1 / 4) ≤ ε / 2 := min_le_left _ _
  refine ⟨min (ε / 2) (1 / 4), hpos, min_le_right _ _, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
  linarith

private lemma coords_eq_zero_of_boundary {x y z : ℝ}
    (hp : z ^ 2 = x ^ 2 + y ^ 2) (hz : z = 0) : x = 0 ∧ y = 0 := by
  subst hz
  have hx2 : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy2 : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact ⟨sq_eq_zero_iff.mp hx2, sq_eq_zero_iff.mp hy2⟩

private lemma boundary_not_mem_interior {x y z : ℝ}
    (hp : z ^ 2 = x ^ 2 + y ^ 2) : (x, y, z) ∉ interior E := by
  intro hpint
  by_cases hz : z = 0
  · obtain ⟨rfl, rfl⟩ := coords_eq_zero_of_boundary hp hz
    subst hz
    have hcont : Continuous (fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ)) := by fun_prop
    have hopen : IsOpen ((fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ)) ⁻¹' interior E) :=
      isOpen_interior.preimage hcont
    have h0 : (0 : ℝ) ∈ (fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ)) ⁻¹' interior E := by
      simpa using hpint
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen 0 h0
    obtain ⟨t, ht_pos, -, ht_ball⟩ := exists_small_pos hε
    have ht_int : (t, 0, 0) ∈ interior E := hsub ht_ball
    have htE : (t, 0, 0) ∈ E := interior_subset ht_int
    have hle : t ^ 2 + 0 ^ 2 ≤ (0 : ℝ) ^ 2 := htE
    nlinarith [sq_pos_of_pos ht_pos]
  · have hz2 : 0 < z ^ 2 := by
      rw [sq]
      exact mul_self_pos.mpr hz
    let f : ℝ → ℝ × ℝ × ℝ := fun t => (x, y, (1 - t) * z)
    have hcont : Continuous f := by dsimp only [f]; fun_prop
    have hopen : IsOpen (f ⁻¹' interior E) := isOpen_interior.preimage hcont
    have h0 : (0 : ℝ) ∈ f ⁻¹' interior E := by
      change (x, y, (1 - 0) * z) ∈ interior E
      simpa using hpint
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen 0 h0
    obtain ⟨t, ht_pos, ht_le, ht_ball⟩ := exists_small_pos hε
    have ht_int : (x, y, (1 - t) * z) ∈ interior E := hsub ht_ball
    have htE : (x, y, (1 - t) * z) ∈ E := interior_subset ht_int
    have hle : x ^ 2 + y ^ 2 ≤ ((1 - t) * z) ^ 2 := htE
    have h1 : (1 - t) ^ 2 < 1 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right h1 hz2]

theorem p1_4 : p1_4_stmt := by
  have h_closed : IsClosed E := cone_isClosed
  have h_closure : closure E = E := h_closed.closure_eq
  have h_interior : interior E = {p : ℝ × ℝ × ℝ | p.2.2 ^ 2 > p.1 ^ 2 + p.2.1 ^ 2} := by
    apply Set.Subset.antisymm
    · intro p hp
      by_contra hnot
      simp only [Set.mem_ofPred_eq, not_lt] at hnot
      have hpE : p.2.2 ^ 2 ≥ p.1 ^ 2 + p.2.1 ^ 2 := interior_subset hp
      have heq : p.2.2 ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 := le_antisymm hnot hpE
      obtain ⟨x, y, z⟩ := p
      exact boundary_not_mem_interior heq hp
    · refine interior_maximal (fun p hp => ?_) (isOpen_lt (by fun_prop) (by fun_prop))
      have hp' : p.2.2 ^ 2 > p.1 ^ 2 + p.2.1 ^ 2 := hp
      exact show p.1 ^ 2 + p.2.1 ^ 2 ≤ p.2.2 ^ 2 from le_of_lt hp'
  have h_derived : derivedSet E = E := by
    apply Set.Subset.antisymm
    · intro p hp
      rw [← h_closure]
      exact derivedSet_subset_closure E hp
    · intro p hp
      apply accPt_iff_nhds.mpr
      intro V hV
      obtain ⟨x, y, z⟩ := p
      have hpE : z ^ 2 ≥ x ^ 2 + y ^ 2 := hp
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
      by_cases hz : z = 0
      · have hx2 : x ^ 2 = 0 := by
          subst hz
          nlinarith [sq_nonneg x, sq_nonneg y]
        have hy2 : y ^ 2 = 0 := by
          subst hz
          nlinarith [sq_nonneg x, sq_nonneg y]
        have hx : x = 0 := sq_eq_zero_iff.mp hx2
        have hy : y = 0 := sq_eq_zero_iff.mp hy2
        subst hx
        subst hy
        subst hz
        have hcont : Continuous (fun t : ℝ => ((0, 0, t) : ℝ × ℝ × ℝ)) := by fun_prop
        let B : Set (ℝ × ℝ × ℝ) := Metric.ball (0, 0, 0) r
        let f : ℝ → ℝ × ℝ × ℝ := fun t => (0, 0, t)
        have hopen : IsOpen (f ⁻¹' B) := Metric.isOpen_ball.preimage hcont
        have h0 : (0 : ℝ) ∈ f ⁻¹' B := by
          change (0, 0, (0 : ℝ)) ∈ Metric.ball (0, 0, 0) r
          rw [Metric.mem_ball, dist_self]
          exact hr
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen 0 h0
        obtain ⟨t, ht_pos, -, ht_ball⟩ := exists_small_pos hε
        have ht_ball' : (0, 0, t) ∈ B := hsub ht_ball
        have htV : (0, 0, t) ∈ V := hball ht_ball'
        refine ⟨(0, 0, t), ⟨htV, ?_⟩, ?_⟩
        · change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ t ^ 2
          nlinarith [sq_nonneg t]
        · intro heq
          exact ht_pos.ne' (congrArg (fun u : ℝ × ℝ × ℝ => u.2.2) heq)
      · let f : ℝ → ℝ × ℝ × ℝ := fun t => ((1 + t) * x, (1 + t) * y, (1 + t) * z)
        have hcont : Continuous f := by dsimp only [f]; fun_prop
        let B : Set (ℝ × ℝ × ℝ) := Metric.ball (x, y, z) r
        have hopen : IsOpen (f ⁻¹' B) := Metric.isOpen_ball.preimage hcont
        have h0 : (0 : ℝ) ∈ f ⁻¹' B := by
          change ((1 + (0 : ℝ)) * x, (1 + (0 : ℝ)) * y, (1 + (0 : ℝ)) * z) ∈
            Metric.ball (x, y, z) r
          simp only [add_zero, one_mul]
          rw [Metric.mem_ball, dist_self]
          exact hr
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen 0 h0
        obtain ⟨t, ht_pos, -, ht_ball⟩ := exists_small_pos hε
        have ht_ball' : ((1 + t) * x, (1 + t) * y, (1 + t) * z) ∈ B := hsub ht_ball
        have htV : ((1 + t) * x, (1 + t) * y, (1 + t) * z) ∈ V := hball ht_ball'
        refine ⟨((1 + t) * x, (1 + t) * y, (1 + t) * z), ⟨htV, ?_⟩, ?_⟩
        · change ((1 + t) * x) ^ 2 + ((1 + t) * y) ^ 2 ≤ ((1 + t) * z) ^ 2
          have hmul := mul_le_mul_of_nonneg_left hpE (sq_nonneg (1 + t))
          nlinarith [hmul]
        · intro heq
          have hzz : (1 + t) * z = z :=
            congrArg (fun u : ℝ × ℝ × ℝ => u.2.2) heq
          ring_nf at hzz
          have htz : t * z = 0 := by linarith
          exact mul_ne_zero ht_pos.ne' hz htz
  have h_frontier : frontier E = {p : ℝ × ℝ × ℝ | p.2.2 ^ 2 = p.1 ^ 2 + p.2.1 ^ 2} := by
    rw [frontier, h_closure, h_interior]
    ext p
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have he1 : p.2.2 ^ 2 ≥ p.1 ^ 2 + p.2.1 ^ 2 := h1
      have he2 : ¬ p.2.2 ^ 2 > p.1 ^ 2 + p.2.1 ^ 2 := h2
      linarith
    · intro h
      constructor
      · exact le_of_eq h.symm
      · intro hgt
        have h' : p.2.2 ^ 2 > p.1 ^ 2 + p.2.1 ^ 2 := hgt
        linarith
  exact ⟨h_interior, h_derived, h_closure, h_frontier⟩

end

end awesome_exams.ma102a.midterm.y2025_spring.p1_4
