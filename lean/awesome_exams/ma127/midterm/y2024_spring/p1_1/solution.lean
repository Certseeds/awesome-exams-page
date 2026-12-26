module

public import awesome_exams.ma127.midterm.y2024_spring.p1_1.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p1_1

@[expose] public section

private lemma dist_formula (A B C D x0 y0 z0 : ℝ)
    (hnot : ¬ (A = 0 ∧ B = 0 ∧ C = 0)) :
    IsLeast (distToPlane11 A B C D x0 y0 z0)
      (|A * x0 + B * y0 + C * z0 - D| / Real.sqrt (A ^ 2 + B ^ 2 + C ^ 2)) := by
  let S : ℝ := A ^ 2 + B ^ 2 + C ^ 2
  let s0 : ℝ := A * x0 + B * y0 + C * z0
  have hS_eq : S = A ^ 2 + B ^ 2 + C ^ 2 := rfl
  have hSnonneg : 0 ≤ S := by
    dsimp [S]
    positivity
  have hSne : S ≠ 0 := by
    intro h
    apply hnot
    dsimp [S] at h
    have hA2 : A ^ 2 = 0 := by nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg C]
    have hB2 : B ^ 2 = 0 := by nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg C]
    have hC2 : C ^ 2 = 0 := by nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg C]
    exact ⟨sq_eq_zero_iff.mp hA2, sq_eq_zero_iff.mp hB2, sq_eq_zero_iff.mp hC2⟩
  have hSpos : 0 < S := lt_of_le_of_ne hSnonneg hSne.symm
  have habs : |D - s0| = |A * x0 + B * y0 + C * z0 - D| := by
    dsimp [s0]
    rw [← abs_neg]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · -- membership: construct the orthogonal projection
    let t : ℝ := (D - s0) / S
    let Q : Fin 3 → ℝ := ![x0 + t * A, y0 + t * B, z0 + t * C]
    refine ⟨Q, ?_, ?_⟩
    · have htS : t * S = D - s0 := by
        dsimp [t]
        field_simp [hSne]
      have hplane : A * Q 0 + B * Q 1 + C * Q 2 = D := by
        have hcalc : A * Q 0 + B * Q 1 + C * Q 2 = s0 + t * S := by
          dsimp [Q, S, s0]
          ring
        rw [hcalc, htS]
        dsimp [s0]
        ring
      exact hplane
    · have hdist_norm :
          euclidNorm11 (fun i => Q i - point11 x0 y0 z0 i) =
            Real.sqrt (t ^ 2 * S) := by
        unfold euclidNorm11
        have h0 : Q 0 - point11 x0 y0 z0 0 = t * A := by simp [Q, point11]
        have h1 : Q 1 - point11 x0 y0 z0 1 = t * B := by simp [Q, point11]
        have h2 : Q 2 - point11 x0 y0 z0 2 = t * C := by simp [Q, point11]
        simp only [h0, h1, h2]
        congr 1
        dsimp [S]
        ring
      have hsqrt : Real.sqrt (t ^ 2 * S) = |D - s0| / Real.sqrt S := by
        rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
        have ht_abs : |t| = |D - s0| / S := by
          dsimp [t]
          rw [abs_div, abs_of_pos hSpos]
        rw [ht_abs]
        calc
          |D - s0| / S * Real.sqrt S = |D - s0| * (Real.sqrt S / S) := by ring
          _ = |D - s0| * (Real.sqrt S)⁻¹ := by rw [Real.sqrt_div_self]
          _ = |D - s0| / Real.sqrt S := by rw [div_eq_mul_inv]
      rw [habs] at hsqrt
      rw [hS_eq] at hsqrt
      exact hsqrt.symm.trans hdist_norm.symm
  · intro d hd
    rcases hd with ⟨Q, hplane, hdval⟩
    let u : ℝ := Q 0 - x0
    let v : ℝ := Q 1 - y0
    let w : ℝ := Q 2 - z0
    have hdecomp : A * u + B * v + C * w = D - s0 := by
      dsimp [u, v, w, s0]
      have h := hplane
      ring_nf at h ⊢
      linarith
    have hcauchy : (D - s0) ^ 2 ≤ S * (u ^ 2 + v ^ 2 + w ^ 2) := by
      have hcs : (A * u + B * v + C * w) ^ 2 ≤ S * (u ^ 2 + v ^ 2 + w ^ 2) := by
        have hid : S * (u ^ 2 + v ^ 2 + w ^ 2) - (A * u + B * v + C * w) ^ 2 =
            (A * v - B * u) ^ 2 + (A * w - C * u) ^ 2 + (B * w - C * v) ^ 2 := by
          dsimp [S]
          ring
        have hnonneg : 0 ≤ (A * v - B * u) ^ 2 + (A * w - C * u) ^ 2 +
            (B * w - C * v) ^ 2 := by positivity
        linarith
      rw [← hdecomp]
      exact hcs
    have hnorm_sq : (euclidNorm11 (fun i => Q i - point11 x0 y0 z0 i)) ^ 2 =
        u ^ 2 + v ^ 2 + w ^ 2 := by
      unfold euclidNorm11
      rw [Real.sq_sqrt]
      · dsimp [u, v, w, point11]
      · dsimp [point11]
        positivity
    have hleft_sq : (|D - s0| / Real.sqrt S) ^ 2 = (D - s0) ^ 2 / S := by
      have ha_eq : |D - s0| / Real.sqrt S = Real.sqrt ((D - s0) ^ 2 / S) := by
        symm
        rw [Real.sqrt_div (sq_nonneg (D - s0)) S, Real.sqrt_sq_eq_abs]
      rw [ha_eq, Real.sq_sqrt (div_nonneg (sq_nonneg (D - s0)) hSpos.le)]
    have hsq_le :
        (|D - s0| / Real.sqrt S) ^ 2 ≤
          (euclidNorm11 (fun i => Q i - point11 x0 y0 z0 i)) ^ 2 := by
      rw [hleft_sq, hnorm_sq, div_le_iff₀ hSpos]
      simpa [mul_comm] using hcauchy
    have hlhs_nonneg : 0 ≤ |D - s0| / Real.sqrt S := by positivity
    have hrhs_nonneg : 0 ≤ euclidNorm11 (fun i => Q i - point11 x0 y0 z0 i) :=
      Real.sqrt_nonneg _
    have hmain : |D - s0| / Real.sqrt S ≤
        euclidNorm11 (fun i => Q i - point11 x0 y0 z0 i) :=
      (sq_le_sq₀ hlhs_nonneg hrhs_nonneg).mp hsq_le
    rw [hdval]
    have hformula_eq : |A * x0 + B * y0 + C * z0 - D| / Real.sqrt (A ^ 2 + B ^ 2 + C ^ 2) =
        |D - s0| / Real.sqrt S := by
      rw [← habs, ← hS_eq]
    rw [hformula_eq]
    exact hmain

theorem p1_1 : p1_1_stmt := by
  intro A B C D x0 y0 z0 hnot
  exact dist_formula A B C D x0 y0 z0 hnot

end

end awesome_exams.ma127.midterm.y2024_spring.p1_1
