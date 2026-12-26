module

public import awesome_exams.ma103.midterm.y2022_fall.p7.statement
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p7

@[expose] public section

lemma li_empty_of_le_one {n : ℕ} (hn : n ≤ 1) (α : Fin n → (Fin n → ℝ)) :
    LinearIndependent ℝ (fun i : Fin (n - 1) => α (headIdx i)) := by
  have : IsEmpty (Fin (n - 1)) := ⟨fun i => by have := i.isLt; omega⟩
  exact linearIndependent_empty_type

lemma mulVec_matA_eq {n : ℕ} (α : Fin n → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix.mulVec (matA α) x = ∑ j : Fin n, x j • α j := by
  funext i
  simp [Matrix.mulVec, dotProduct, matA, Finset.sum_apply, mul_comm]

lemma mulVec_matA_one {n : ℕ} (α : Fin n → (Fin n → ℝ)) :
    Matrix.mulVec (matA α) (fun _ => 1) = beta α := by
  rw [mulVec_matA_eq]
  simp [beta]

lemma head_sum_split {m : ℕ} (α : Fin (m + 2) → (Fin (m + 2) → ℝ))
    (g : Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 1), g i • α (headIdx i) =
      g 0 • α ⟨0, by omega⟩ + ∑ i : Fin m, g i.succ • α (tailIdx i.castSucc) := by
  rw [Fin.sum_univ_succ]
  apply congrArg₂ (· + ·)
  · have h0eq : headIdx (0 : Fin (m + 1)) = (⟨0, by omega⟩ : Fin (m + 2)) := Fin.ext rfl
    rw [h0eq]
  · apply Finset.sum_congr rfl
    intro i _
    have hieq : headIdx (n := m + 2) i.succ = tailIdx (n := m + 2) i.castSucc := by
      apply Fin.ext
      rfl
    rw [hieq]

theorem p7_1 : p7_1_stmt := by
  intro n α hn hHyp
  obtain ⟨hdep, hli⟩ := hHyp
  by_cases hn1 : n = 1
  · subst hn1
    exact absurd (li_empty_of_le_one (by omega) α) hdep
  have hn2 : 2 ≤ n := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨g, hg_sum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let g₁ : Fin (m + 1) → ℝ := g
  have hg_sum₁ : ∑ i : Fin (m + 1), g₁ i • α (headIdx i) = 0 := hg_sum
  have hg_sum' : g₁ 0 • α ⟨0, hn⟩ + ∑ i : Fin m, g₁ i.succ • α (tailIdx i.castSucc) = 0 := by
    rw [head_sum_split α g₁] at hg_sum₁
    exact hg_sum₁
  have hg0 : g₁ 0 ≠ 0 := by
    intro hg0
    apply hi₀
    have htail_zero : ∑ i : Fin (m + 1),
        (Fin.snoc (fun j : Fin m => g₁ j.succ) 0 : Fin (m + 1) → ℝ) i • α (tailIdx i) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
      rw [hg0, zero_smul, zero_add] at hg_sum'
      exact hg_sum'
    have hall := Fintype.linearIndependent_iff.mp hli _ htail_zero
    by_cases hzero : i₀.val = 0
    · have hi₀z : g₁ 0 = 0 := hg0
      have : i₀ = (0 : Fin (m + 1)) := Fin.ext hzero
      rw [this]
      exact hg0
    · have hgi : (Fin.snoc (fun j : Fin m => g₁ j.succ) 0 : Fin (m + 1) → ℝ)
          ⟨i₀.val - 1, by have := i₀.isLt; omega⟩ =
          g₁ ⟨i₀.val - 1 + 1, by have := i₀.isLt; omega⟩ := by
        have heq : (⟨i₀.val - 1, by have := i₀.isLt; omega⟩ : Fin (m + 1)) =
            (⟨i₀.val - 1, by omega⟩ : Fin m).castSucc := rfl
        rw [heq, Fin.snoc_castSucc]
        congr 1
      have h1 := hall ⟨i₀.val - 1, by have := i₀.isLt; omega⟩
      rw [hgi] at h1
      have hidx : (⟨i₀.val - 1 + 1, by have := i₀.isLt; omega⟩ : Fin (m + 1)) = i₀ := by
        apply Fin.ext
        simp only
        have := i₀.isLt
        omega
      rw [hidx] at h1
      exact h1
  refine ⟨Fin.snoc (fun i : Fin m => -(g₁ 0)⁻¹ * g₁ i.succ) 0, ?_⟩
  change α ⟨0, hn⟩ = ∑ i : Fin (m + 1),
    (Fin.snoc (fun i : Fin m => -(g₁ 0)⁻¹ * g₁ i.succ) 0 : Fin (m + 1) → ℝ) i • α (tailIdx i)
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero, mul_smul]
  rw [← Finset.smul_sum]
  have hneg : ∑ i : Fin m, g₁ i.succ • α (tailIdx i.castSucc) = -(g₁ 0 • α ⟨0, hn⟩) := by
    linear_combination hg_sum'
  rw [hneg]
  simp [smul_smul, hg0]

theorem p7_2 : p7_2_stmt := by
  intro n α hHyp
  by_cases hn1 : n ≤ 1
  · exact absurd (li_empty_of_le_one hn1 α) hHyp.1
  have hn : 0 < n := by omega
  obtain ⟨k, hk⟩ := p7_1 n α hn hHyp
  let v : Fin n → ℝ := fun j =>
    if h : j.val = 0 then -1 else k ⟨j.val - 1, by have := j.isLt; omega⟩
  have hv0 : v ⟨0, hn⟩ = -1 := by simp [v]
  have htail_v : ∀ i : Fin (n - 1), v (tailIdx i) = k i := by
    intro i
    simp [v, tailIdx]
  have hmul_v : Matrix.mulVec (matA α) v = 0 := by
    rw [mulVec_matA_eq]
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    subst hm
    have h1 : ∑ j : Fin (m + 1), v j • α j = v 0 • α 0 +
        ∑ i : Fin m, v (tailIdx i) • α (tailIdx i) := by
      rw [Fin.sum_univ_succ (f := fun j : Fin (m + 1) => v j • α j)]
      rfl
    rw [h1, show v 0 = -1 from by simpa using hv0]
    simp only [htail_v, neg_one_smul]
    have hk' : α 0 = ∑ i : Fin m, k i • α (tailIdx i) := hk
    rw [hk']
    simp
  have hf_mem : ∀ t : ℝ, (fun _ => (1 : ℝ)) + t • v ∈
      {x : Fin n → ℝ | Matrix.mulVec (matA α) x = beta α} := by
    intro t
    change Matrix.mulVec (matA α) _ = beta α
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_matA_one, hmul_v, smul_zero, add_zero]
  apply Set.infinite_of_injective_forall_mem (f := fun t : ℝ => (fun _ => (1 : ℝ)) + t • v)
  · intro t₁ t₂ h
    have h0 := congrFun h ⟨0, hn⟩
    simp only [Pi.add_apply, Pi.smul_apply, hv0, smul_eq_mul] at h0
    linarith
  · exact hf_mem

theorem p7_3 : p7_3_stmt := by
  intro n α hHyp hn2 hA2
  have hn : 0 < n := by omega
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.mulVecLin (matA α)
  have hL_eq : ∀ x, L x = Matrix.mulVec (matA α) x := fun _ => rfl
  have hLL : ∀ y, L (L y) = 0 := by
    intro y
    rw [hL_eq, hL_eq, Matrix.mulVec_mulVec]
    have : matA α * matA α = 0 := by simpa [pow_two] using hA2
    rw [this]
    simp
  have hrange_ker : L.range ≤ L.ker := by
    rintro _ ⟨z, rfl⟩
    exact LinearMap.mem_ker.mpr (hLL z)
  have hrn := L.finrank_range_add_finrank_ker
  have hmono := Submodule.finrank_mono hrange_ker
  have hdim : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  rw [hdim] at hrn
  let fker : L.ker →ₗ[ℝ] ℝ :=
    { toFun := fun x => (x : Fin n → ℝ) ⟨0, hn⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hfker_inj : Function.Injective fker := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    have hx0 : (x : Fin n → ℝ) ⟨0, hn⟩ = 0 := hx
    have hLx : Matrix.mulVec (matA α) (x : Fin n → ℝ) = 0 := LinearMap.mem_ker.mp x.property
    rw [mulVec_matA_eq] at hLx
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    subst hm
    have hsplit : ∑ j : Fin (m + 1), (x : Fin (m + 1) → ℝ) j • α j =
        (x : Fin (m + 1) → ℝ) 0 • α 0 +
        ∑ i : Fin m, (x : Fin (m + 1) → ℝ) (tailIdx i) • α (tailIdx i) := by
      rw [Fin.sum_univ_succ (f := fun j : Fin (m + 1) => (x : Fin (m + 1) → ℝ) j • α j)]
      rfl
    rw [hsplit] at hLx
    have hx0' : (x : Fin (m + 1) → ℝ) 0 = 0 := hx0
    rw [hx0', zero_smul, zero_add] at hLx
    have hzero := Fintype.linearIndependent_iff.mp hHyp.2 _ hLx
    funext j
    by_cases hj : j.val = 0
    · have hj0 : j = 0 := Fin.ext (by simpa using hj)
      rw [hj0]
      exact hx0'
    · have hjlt : j.val - 1 < m := by have := j.isLt; omega
      have hji : tailIdx (⟨j.val - 1, hjlt⟩ : Fin (m + 1 - 1)) = j := by
        apply Fin.ext
        simp [tailIdx]
        omega
      have hz := hzero ⟨j.val - 1, hjlt⟩
      rw [hji] at hz
      exact hz
  have hker_le := LinearMap.finrank_le_finrank_of_injective hfker_inj
  simp only [Module.finrank_self] at hker_le
  omega

end

end awesome_exams.ma103.midterm.y2022_fall.p7
