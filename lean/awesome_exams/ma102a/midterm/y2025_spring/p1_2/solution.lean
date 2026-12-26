module

public import awesome_exams.ma102a.midterm.y2025_spring.p1_2.statement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2025_spring.p1_2

public section

open Filter Topology

private lemma isOpen_halfplane : IsOpen E := by
  unfold E
  exact isOpen_lt continuous_const continuous_fst

private lemma isClosed_halfplaneCl : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} :=
  isClosed_le continuous_const continuous_fst

private lemma mem_closure_halfplaneCl {z : ℝ × ℝ} (hz : 0 ≤ z.1) : z ∈ closure E := by
  let u : ℕ → ℝ × ℝ := fun n => (z.1 + 1 / ((n : ℝ) + 1), z.2)
  have huE : ∀ n : ℕ, u n ∈ E := by
    intro n
    have hinv : 0 < 1 / ((n : ℝ) + 1) := by positivity
    change 0 < z.1 + 1 / ((n : ℝ) + 1)
    linarith
  have hT1 : Tendsto (fun n : ℕ => z.1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 z.1) := by
    simpa using (tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) :
      Tendsto (fun n : ℕ => z.1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (z.1 + 0)))
  have hT : Tendsto u atTop (𝓝 z) := by
    apply (Prod.tendsto_iff u z).mpr
    constructor
    · change Tendsto (fun n : ℕ => z.1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 z.1)
      exact hT1
    · exact tendsto_const_nhds
  exact mem_closure_of_tendsto hT (Eventually.of_forall huE)

private lemma closure_halfplane_eq : closure E = {p : ℝ × ℝ | 0 ≤ p.1} := by
  apply le_antisymm
  · apply closure_minimal _ isClosed_halfplaneCl
    intro p hp
    have hp' : 0 < p.1 := hp
    exact le_of_lt hp'
  · intro z hz
    exact mem_closure_halfplaneCl hz

private lemma mem_derived_halfplaneCl {z : ℝ × ℝ} (hz : 0 ≤ z.1) :
    z ∈ derivedSet E := by
  rw [mem_derivedSet, accPt_iff_nhds]
  intro U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let s : ℝ := min (r / 2) 1
  have hs0 : 0 < s := lt_min (by linarith) (by norm_num)
  have hsr : s ≤ r / 2 := min_le_left _ _
  have hyU : (z.1 + s, z.2) ∈ U := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    have h1 : dist (z.1 + s) z.1 = s := by
      rw [Real.dist_eq]
      simp [abs_of_pos hs0]
    rw [h1, dist_self, max_eq_left (le_of_lt hs0)]
    linarith
  refine ⟨(z.1 + s, z.2), ⟨hyU, ?_⟩, ?_⟩
  · change 0 < z.1 + s
    linarith
  · intro heq
    have h1 : z.1 + s = z.1 := congrArg Prod.fst heq
    linarith

private lemma derivedSet_halfplane_eq : derivedSet E = {p : ℝ × ℝ | 0 ≤ p.1} := by
  apply le_antisymm
  · rw [← closure_halfplane_eq]
    exact derivedSet_subset_closure E
  · intro z hz
    exact mem_derived_halfplaneCl hz

theorem p1_2 : p1_2_stmt := by
  have hInt : interior E = E := isOpen_halfplane.interior_eq
  have hDer := derivedSet_halfplane_eq
  have hClo := closure_halfplane_eq
  refine ⟨hInt, hDer, hClo, ?_⟩
  rw [← closure_sdiff_interior, hClo, hInt]
  ext p
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  change ((0 ≤ p.1) ∧ ¬0 < p.1) ↔ p.1 = 0
  constructor
  · intro h
    exact le_antisymm (not_lt.mp h.2) h.1
  · intro h
    rw [h]
    exact ⟨le_rfl, lt_irrefl 0⟩

end

end awesome_exams.ma102a.midterm.y2025_spring.p1_2
