module

public import awesome_exams.ma127.final.y2020_spring_2.p2_2.statement

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p2_2

public section

private def root3Set : Set ℝ := {x : ℝ | x ^ 2 = 3 / 16}

private def root1Set : Set ℝ := {x : ℝ | x ^ 2 = 1 / 16}

private def setP : Set (ℝ × ℝ) := root3Set ×ˢ root1Set

private def setQ : Set (ℝ × ℝ) := root1Set ×ˢ root3Set

private lemma mem_setP_iff (x y : ℝ) :
    (x, y) ∈ setP ↔ x ^ 2 = 3 / 16 ∧ y ^ 2 = 1 / 16 := by
  simp [setP, root3Set, root1Set, Set.mem_prod]

private lemma mem_setQ_iff (x y : ℝ) :
    (x, y) ∈ setQ ↔ x ^ 2 = 1 / 16 ∧ y ^ 2 = 3 / 16 := by
  simp [setQ, root3Set, root1Set, Set.mem_prod]

private lemma root3Set_eq : root3Set = {-(Real.sqrt 3) / 4, Real.sqrt 3 / 4} := by
  ext x
  constructor
  · intro hx
    have ha2 : (Real.sqrt 3 / 4 : ℝ) ^ 2 = 3 / 16 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have hx2 : x ^ 2 = (Real.sqrt 3 / 4 : ℝ) ^ 2 := by rw [hx, ha2]
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hx2) with h | h
    · rw [h]
      simp
    · rw [h]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      left
      ring
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · change (-(Real.sqrt 3) / 4 : ℝ) ^ 2 = 3 / 16
      rw [neg_div, neg_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    · change (Real.sqrt 3 / 4 : ℝ) ^ 2 = 3 / 16
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num

private lemma root1Set_eq : root1Set = {-(1 / 4 : ℝ), (1 / 4 : ℝ)} := by
  ext x
  constructor
  · intro hx
    have hx2 : x ^ 2 = (-(1 / 4 : ℝ)) ^ 2 := by
      rw [hx]
      norm_num
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hx2) with h | h
    · rw [h]
      simp
    · rw [h]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      right
      ring
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num [root1Set]

private lemma root3Set_ncard : root3Set.ncard = 2 := by
  rw [root3Set_eq]
  apply Set.ncard_pair
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma root1Set_ncard : root1Set.ncard = 2 := by
  rw [root1Set_eq]
  apply Set.ncard_pair
  norm_num

private lemma root3Set_finite : root3Set.Finite := by
  rw [root3Set_eq]
  exact Set.Finite.insert _ (Set.finite_singleton _)

private lemma root1Set_finite : root1Set.Finite := by
  rw [root1Set_eq]
  exact Set.Finite.insert _ (Set.finite_singleton _)

private lemma setP_finite : setP.Finite :=
  Set.Finite.prod root3Set_finite root1Set_finite

private lemma setQ_finite : setQ.Finite :=
  Set.Finite.prod root1Set_finite root3Set_finite

private lemma mem_intersection_A (x y : ℝ) (hx2 : x ^ 2 = 3 / 16)
    (hy2 : y ^ 2 = 1 / 16) : (x, y) ∈ polarCircle2 ∩ polarRose2 := by
  rw [Set.mem_inter_iff]
  constructor
  · change x ^ 2 + y ^ 2 = (1 / 2 : ℝ) ^ 2
    nlinarith [hx2, hy2]
  · let z : ℂ := ⟨2 * x, 2 * y⟩
    have hnormSq : Complex.normSq z = 1 := by
      simp only [z, Complex.normSq_mk]
      nlinarith [hx2, hy2]
    have hnorm : ‖z‖ = 1 := by
      rw [Complex.norm_def, hnormSq, Real.sqrt_one]
    have hzne : z ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hnorm
      norm_num at hnorm
    let θ : ℝ := Complex.arg z
    have hcosθ : Real.cos θ = 2 * x := by
      change Real.cos (Complex.arg z) = 2 * x
      rw [Complex.cos_arg hzne, hnorm]
      simp [z]
    have hsinθ : Real.sin θ = 2 * y := by
      change Real.sin (Complex.arg z) = 2 * y
      rw [Complex.sin_arg z, hnorm]
      simp [z]
    have hcos2θ : Real.cos (2 * θ) = 1 / 2 := by
      rw [Real.cos_two_mul, hcosθ]
      nlinarith [hx2]
    unfold polarRose2
    refine ⟨θ, ?_⟩
    rw [hcos2θ, hcosθ, hsinθ]
    ext <;> ring

private lemma mem_intersection_B (x y : ℝ) (hx2 : x ^ 2 = 1 / 16)
    (hy2 : y ^ 2 = 3 / 16) : (x, y) ∈ polarCircle2 ∩ polarRose2 := by
  rw [Set.mem_inter_iff]
  constructor
  · change x ^ 2 + y ^ 2 = (1 / 2 : ℝ) ^ 2
    nlinarith [hx2, hy2]
  · let z : ℂ := ⟨-2 * x, -2 * y⟩
    have hnormSq : Complex.normSq z = 1 := by
      simp only [z, Complex.normSq_mk]
      nlinarith [hx2, hy2]
    have hnorm : ‖z‖ = 1 := by
      rw [Complex.norm_def, hnormSq, Real.sqrt_one]
    have hzne : z ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hnorm
      norm_num at hnorm
    let θ : ℝ := Complex.arg z
    have hcosθ : Real.cos θ = -2 * x := by
      change Real.cos (Complex.arg z) = -2 * x
      rw [Complex.cos_arg hzne, hnorm]
      simp [z]
    have hsinθ : Real.sin θ = -2 * y := by
      change Real.sin (Complex.arg z) = -2 * y
      rw [Complex.sin_arg z, hnorm]
      simp [z]
    have hcos2θ : Real.cos (2 * θ) = -1 / 2 := by
      rw [Real.cos_two_mul, hcosθ]
      nlinarith [hx2]
    unfold polarRose2
    refine ⟨θ, ?_⟩
    rw [hcos2θ, hcosθ, hsinθ]
    ext <;> ring

private lemma mem_union_of_mem_intersection {p : ℝ × ℝ}
    (hp : p ∈ polarCircle2 ∩ polarRose2) : p ∈ setP ∪ setQ := by
  rcases p with ⟨x, y⟩
  rw [Set.mem_inter_iff] at hp
  obtain ⟨hcirc, hrose⟩ := hp
  have hcirc' : x ^ 2 + y ^ 2 = (1 / 2 : ℝ) ^ 2 := hcirc
  have hsum : x ^ 2 + y ^ 2 = 1 / 4 := by
    norm_num [hcirc']
  unfold polarRose2 at hrose
  obtain ⟨θ, hθ⟩ := hrose
  simp only [Prod.mk.injEq] at hθ
  obtain ⟨hx, hy⟩ := hθ
  set c : ℝ := Real.cos (2 * θ) with hcdef
  have hx' : x = c * Real.cos θ := by
    simpa [hcdef] using hx
  have hy' : y = c * Real.sin θ := by
    simpa [hcdef] using hy
  have hc2 : c ^ 2 = 1 / 4 := by
    have h1 : x ^ 2 + y ^ 2 = c ^ 2 := by
      rw [hx', hy']
      calc
        (c * Real.cos θ) ^ 2 + (c * Real.sin θ) ^ 2
            = c ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = c ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    rw [← h1]
    exact hsum
  have hdiff : x ^ 2 - y ^ 2 = c ^ 3 := by
    rw [hx', hy']
    calc
      (c * Real.cos θ) ^ 2 - (c * Real.sin θ) ^ 2
          = c ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by ring
      _ = c ^ 2 * Real.cos (2 * θ) := by rw [Real.cos_two_mul']
      _ = c ^ 3 := by
        change c ^ 2 * Real.cos (2 * θ) = c ^ 2 * c
        rw [hcdef]
  have hc2' : c ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [hc2]
    norm_num
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hc2') with hc | hc
  · have hdiff' : x ^ 2 - y ^ 2 = 1 / 8 := by
      rw [hdiff, hc]
      norm_num
    have hx2 : x ^ 2 = 3 / 16 := by linarith
    have hy2 : y ^ 2 = 1 / 16 := by linarith
    rw [Set.mem_union]
    left
    exact (mem_setP_iff x y).mpr ⟨hx2, hy2⟩
  · have hcneg : c = -1 / 2 := by linarith
    have hdiff' : x ^ 2 - y ^ 2 = -1 / 8 := by
      rw [hdiff, hcneg]
      norm_num
    have hx2 : x ^ 2 = 1 / 16 := by linarith
    have hy2 : y ^ 2 = 3 / 16 := by linarith
    rw [Set.mem_union]
    right
    exact (mem_setQ_iff x y).mpr ⟨hx2, hy2⟩

private lemma mem_intersection_of_mem_union {p : ℝ × ℝ}
    (hp : p ∈ setP ∪ setQ) : p ∈ polarCircle2 ∩ polarRose2 := by
  rcases p with ⟨x, y⟩
  rw [Set.mem_union] at hp
  rcases hp with hp | hp
  · rw [mem_setP_iff] at hp
    exact mem_intersection_A x y hp.1 hp.2
  · rw [mem_setQ_iff] at hp
    exact mem_intersection_B x y hp.1 hp.2

private lemma intersection_eq_union :
    polarCircle2 ∩ polarRose2 = setP ∪ setQ := by
  ext p
  exact ⟨mem_union_of_mem_intersection, mem_intersection_of_mem_union⟩

private lemma disjoint_setP_setQ : Disjoint setP setQ := by
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ hpP hpQ
  rw [mem_setP_iff] at hpP
  rw [mem_setQ_iff] at hpQ
  linarith [hpP.1, hpQ.1]

theorem p2_2 : p2_2_stmt := by
  unfold p2_2_stmt
  rw [intersection_eq_union]
  rw [Set.ncard_union_eq disjoint_setP_setQ setP_finite setQ_finite]
  unfold setP setQ
  rw [Set.ncard_prod, Set.ncard_prod, root3Set_ncard, root1Set_ncard]

end

end awesome_exams.ma127.final.y2020_spring_2.p2_2
