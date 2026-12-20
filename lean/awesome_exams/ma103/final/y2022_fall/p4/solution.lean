module

public import awesome_exams.ma103.final.y2022_fall.p4.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p4

open scoped Matrix

public section

private lemma rot_mul (φ ψ : ℝ) : rot φ * rot ψ = rot (φ + ψ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;>
    ring

private lemma rot_pow (φ : ℝ) : ∀ n : ℕ, (rot φ) ^ n = rot ((n : ℝ) * φ) := by
  intro n
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot]
  | succ n ih =>
    rw [pow_succ, ih, rot_mul]
    congr 1
    push_cast
    ring

private lemma rotRight_eq_rot_neg (α : ℝ) : rotRight α = rot (-α) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, rotRight, Real.cos_neg, Real.sin_neg]

private lemma rotRight_pow (α : ℝ) : ∀ n : ℕ, (rotRight α) ^ n = rotRight ((n : ℝ) * α) := by
  intro n
  rw [rotRight_eq_rot_neg α, rot_pow, rotRight_eq_rot_neg]
  congr 1
  ring

private lemma rot_transpose (φ : ℝ) : (rot φ)ᵀ = rotRight φ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, rotRight, Matrix.transpose_apply]

private lemma rot_orth (φ : ℝ) : IsOrthogonal (rot φ) := by
  change (rot φ)ᵀ * rot φ = 1
  rw [rot_transpose, rotRight_eq_rot_neg, rot_mul]
  rw [show -φ + φ = 0 by ring]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

theorem p4_a : p4_a_stmt := by
  intro n θ α hn hθ hα
  unfold An AnClosed
  rw [rot_pow θ n, rotRight_pow α n]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, rotRight, diag94, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;>
    ring

theorem p4_b : p4_b_stmt := by
  intro n θ α hn hθ hα
  unfold IsSVD2
  refine ⟨rot_orth ((n : ℝ) * θ), rot_orth ((n : ℝ) * α), by norm_num, by norm_num, ?_⟩
  change An n θ α = rot ((n : ℝ) * θ) * diag94 * (rot ((n : ℝ) * α))ᵀ
  unfold An
  rw [rot_pow θ n, rotRight_pow α n, rot_transpose]


private lemma sin_zero_of_mem_Ioo {x : ℝ} (h : -Real.pi / 2 < x ∧ x < Real.pi / 2)
    (hs : Real.sin x = 0) : x = 0 := by
  obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.mp hs
  have hz0 : z = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hzle : z ≤ -1 := by omega
      have hzcast : (z : ℝ) ≤ -1 := by exact_mod_cast hzle
      have hneg : (z : ℝ) * Real.pi ≤ -Real.pi := by nlinarith [Real.pi_pos]
      linarith [h.1, hz]
    · have hzge : 1 ≤ z := by omega
      have hzcast : (1 : ℝ) ≤ z := by exact_mod_cast hzge
      have hpos : Real.pi ≤ (z : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
      linarith [h.2, hz]
  rw [hz0] at hz
  norm_num at hz
  linarith [hz]

theorem p4_c : p4_c_stmt := by
  intro θ α hθ hα
  constructor
  · intro hsym
    have h01 : (An 1 θ α) 0 1 = (An 1 θ α) 1 0 := by
      have h := congrFun (congrFun hsym 0) 1
      simp [Matrix.transpose_apply] at h
      exact h.symm
    have ha := p4_a 1 θ α (by norm_num) hθ hα
    have h01' : (AnClosed 1 θ α) 0 1 = (AnClosed 1 θ α) 1 0 := by
      rwa [← ha]
    have h01'' : 9 * Real.cos θ * Real.sin α - 4 * Real.sin θ * Real.cos α =
        9 * Real.sin θ * Real.cos α - 4 * Real.cos θ * Real.sin α := by
      simpa [AnClosed] using h01'
    have hsin : 13 * Real.sin (α - θ) = 0 := by
      rw [Real.sin_sub]
      linarith [h01'']
    have hs : Real.sin (α - θ) = 0 := (mul_eq_zero.mp hsin).resolve_left (by norm_num)
    have hbounds : -Real.pi / 2 < α - θ ∧ α - θ < Real.pi / 2 := by
      constructor <;> linarith [hθ.1, hθ.2, hα.1, hα.2]
    have hzero := sin_zero_of_mem_Ioo hbounds hs
    linarith
  · intro hαθ
    rw [hαθ]
    have ha := p4_a 1 θ θ (by norm_num) hθ hθ
    rw [ha]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [AnClosed, Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      ring

private lemma diag94_posDef : diag94.PosDef := by
  rw [show diag94 = Matrix.diagonal ![(9 : ℝ), 4] from rfl]
  rw [Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

theorem p4_d : p4_d_stmt := by
  intro θ α hθ hα hsym n hn
  have hαθ : α = θ := (p4_c θ α hθ hα).mp hsym
  rw [hαθ]
  have hAn : An n θ θ = rot ((n : ℝ) * θ) * diag94 * (rot ((n : ℝ) * θ))ᵀ := by
    unfold An
    rw [rot_pow θ n, rotRight_pow θ n, ← rot_transpose]
  rw [hAn]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := rot ((n : ℝ) * θ)
  have hQdet : Q.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det (rot_orth ((n : ℝ) * θ))
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have hQ : Q = rot ((n : ℝ) * θ) := rfl
    rw [← hQ] at h
    rw [h0] at h
    simp at h
  have hQunit : IsUnit Q :=
    (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hQdet)
  have hPosQ : (Q * diag94 * star Q).PosDef :=
    (Matrix.IsUnit.posDef_star_right_conjugate_iff (U := Q) (x := diag94) hQunit).mpr diag94_posDef
  have hstar : star Q = Qᵀ := by
    simp [Matrix.star_eq_conjTranspose]
  rw [← hstar]
  exact hPosQ

theorem p4 : p4_stmt := ⟨p4_a, p4_b, p4_c, p4_d⟩

end

end awesome_exams.ma103.final.y2022_fall.p4
