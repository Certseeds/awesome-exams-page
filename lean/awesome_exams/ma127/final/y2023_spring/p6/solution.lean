module

public import awesome_exams.ma127.final.y2023_spring.p6.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p6

open Filter MeasureTheory
open scoped Topology

public section

private lemma phi6_slice0 (p : P3) :
    HasDerivAt (fun t : ℝ => phi6 (Function.update p 0 (p 0 + t)))
      (p 1 * Real.sin (p 2) + 2) 0 := by
  have hfun : (fun t : ℝ => phi6 (Function.update p 0 (p 0 + t))) =
      fun t : ℝ => (p 1 * Real.sin (p 2) + 2) * t +
        (p 0 * p 1 * Real.sin (p 2) + 2 * p 0) := by
    funext t
    simp [phi6, Function.update]
    ring
  rw [hfun]
  simpa using (hasDerivAt_const_mul (x := (0 : ℝ)) (p 1 * Real.sin (p 2) + 2)).add_const
    (p 0 * p 1 * Real.sin (p 2) + 2 * p 0)

private lemma phi6_slice1 (p : P3) :
    HasDerivAt (fun t : ℝ => phi6 (Function.update p 1 (p 1 + t)))
      (p 0 * Real.sin (p 2)) 0 := by
  have hfun : (fun t : ℝ => phi6 (Function.update p 1 (p 1 + t))) =
      fun t : ℝ => (p 0 * Real.sin (p 2)) * t +
        (p 0 * p 1 * Real.sin (p 2) + 2 * p 0) := by
    funext t
    simp [phi6, Function.update]
    ring
  rw [hfun]
  simpa using (hasDerivAt_const_mul (x := (0 : ℝ)) (p 0 * Real.sin (p 2))).add_const
    (p 0 * p 1 * Real.sin (p 2) + 2 * p 0)

private lemma phi6_slice2 (p : P3) :
    HasDerivAt (fun t : ℝ => phi6 (Function.update p 2 (p 2 + t)))
      (p 0 * p 1 * Real.cos (p 2)) 0 := by
  have hfun : (fun t : ℝ => phi6 (Function.update p 2 (p 2 + t))) =
      fun t : ℝ => p 0 * p 1 * Real.sin (p 2 + t) + 2 * p 0 := by
    funext t
    simp [phi6, Function.update]
  rw [hfun]
  have harg : HasDerivAt (fun t : ℝ => p 2 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 2)
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (p 2 + t)) (Real.cos (p 2)) 0 := by
    have := harg.sin
    simpa using this
  have hmul := hsin.const_mul (p 0 * p 1)
  have hsum := hmul.add_const (2 * p 0)
  simpa [mul_comm, mul_left_comm, mul_assoc] using hsum

private lemma potential_phi6 : IsPotential6 phi6 := by
  intro i p
  fin_cases i
  · simpa [vecF6] using phi6_slice0 p
  · simpa [vecF6] using phi6_slice1 p
  · simpa [vecF6] using phi6_slice2 p

private lemma update_update_coord (p : P3) (i : Fin 3) (s u : ℝ) :
    Function.update (Function.update p i (p i + s)) i
        ((Function.update p i (p i + s)) i + u) =
      Function.update p i (p i + (s + u)) := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [Function.update]
    ring
  · simp [Function.update, hji]

private lemma line_const {h : P3 → ℝ}
    (H : ∀ i p, HasDerivAt (fun t : ℝ => h (Function.update p i (p i + t))) 0 0)
    (p : P3) (i : Fin 3) (t : ℝ) :
    h (Function.update p i (p i + t)) = h p := by
  let L : ℝ → ℝ := fun s => h (Function.update p i (p i + s))
  have hLderiv : ∀ s : ℝ, HasDerivAt L 0 s := by
    intro s
    let q : P3 := Function.update p i (p i + s)
    have hqi : q i = p i + s := by simp [q]
    have hq0 : HasDerivAt (fun u : ℝ => h (Function.update q i (q i + u))) 0 0 := H i q
    have hq : HasDerivAt (fun u : ℝ => L (s + u)) 0 0 := by
      have hfun : (fun u : ℝ => h (Function.update q i (q i + u))) =
          fun u : ℝ => L (s + u) := by
        funext u
        dsimp [L]
        have hv : Function.update q i (q i + u) =
            Function.update p i (p i + (s + u)) := by
          have := update_update_coord p i s u
          simpa [q] using this
        rw [hv]
      rw [hfun] at hq0
      exact hq0
    have hGs : HasDerivAt (fun u : ℝ => L (s + u)) 0 (s + -s) := by
      simpa using hq
    have hcomp := HasDerivAt.comp_add_const (f := fun u : ℝ => L (s + u)) s (-s) hGs
    have hcomp_fun : (fun x : ℝ => (fun u : ℝ => L (s + u)) (x + -s)) = L := by
      funext v
      dsimp
      congr 1
      ring
    rw [hcomp_fun] at hcomp
    simpa using hcomp
  have hdiff : Differentiable ℝ L := fun s => (hLderiv s).differentiableAt
  have hderiv : ∀ s, deriv L s = 0 := fun s => (hLderiv s).deriv
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv t 0
  have hL0 : L 0 = h p := by
    dsimp [L]
    have hv : Function.update p i (p i + (0 : ℝ)) = p := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp [Function.update]
      · simp [Function.update, hji]
    rw [hv]
  rw [hL0] at hconst
  exact hconst

private lemma potential_const {g : P3 → ℝ} (hg : IsPotential6 g) :
    ∃ c : ℝ, ∀ p : P3, g p = phi6 p + c := by
  let h : P3 → ℝ := fun p => g p - phi6 p
  have H : ∀ i p, HasDerivAt (fun t : ℝ => h (Function.update p i (p i + t))) 0 0 := by
    intro i p
    have hsub := (hg i p).sub (potential_phi6 i p)
    have hfun : ((fun t : ℝ => g (Function.update p i (p i + t))) -
        fun t : ℝ => phi6 (Function.update p i (p i + t))) =
        fun t : ℝ => h (Function.update p i (p i + t)) := by
      funext t
      rfl
    rw [hfun] at hsub
    simpa using hsub
  let zeroP : P3 := 0
  have hconst_all : ∀ p : P3, h p = h zeroP := by
    intro p
    let q1 : P3 := Function.update p 0 0
    let q2 : P3 := Function.update q1 1 0
    let q3 : P3 := Function.update q2 2 0
    have h1 : h p = h q1 := by
      have hc := line_const H p 0 (-(p 0))
      have hv : Function.update p 0 (p 0 + -(p 0)) = q1 := by
        dsimp [q1]
        congr 1
        ring
      rw [hv] at hc
      exact hc.symm
    have h2 : h q1 = h q2 := by
      have hc := line_const H q1 1 (-(q1 1))
      have hv : Function.update q1 1 (q1 1 + -(q1 1)) = q2 := by
        dsimp [q2]
        congr 1
        ring
      rw [hv] at hc
      exact hc.symm
    have h3 : h q2 = h q3 := by
      have hc := line_const H q2 2 (-(q2 2))
      have hv : Function.update q2 2 (q2 2 + -(q2 2)) = q3 := by
        dsimp [q3]
        congr 1
        ring
      rw [hv] at hc
      exact hc.symm
    have hq3 : q3 = zeroP := by
      funext j
      fin_cases j <;> simp [q1, q2, q3, zeroP, Function.update]
    exact h1.trans (h2.trans (h3.trans (by rw [hq3])))
  refine ⟨g zeroP - phi6 zeroP, fun p => ?_⟩
  have hp : h p = h zeroP := hconst_all p
  dsimp [h, zeroP] at hp
  linarith

private lemma hasDerivAt_phi6_comp (γ : ℝ → P3) (t : ℝ) (d : P3)
    (h0 : HasDerivAt (fun s : ℝ => γ s 0) (d 0) t)
    (h1 : HasDerivAt (fun s : ℝ => γ s 1) (d 1) t)
    (h2 : HasDerivAt (fun s : ℝ => γ s 2) (d 2) t) :
    HasDerivAt (fun s : ℝ => phi6 (γ s)) (dot3 (vecF6 (γ t)) d) t := by
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (γ s 2))
      (Real.cos (γ t 2) * d 2) t := by
    simpa using h2.sin
  have hmul01 : HasDerivAt (fun s : ℝ => γ s 0 * γ s 1)
      (d 0 * γ t 1 + γ t 0 * d 1) t := by
    have h := h0.mul h1
    have hfun : ((fun s : ℝ => γ s 0) * fun s : ℝ => γ s 1) =
        fun s : ℝ => γ s 0 * γ s 1 := by
      funext s
      rfl
    rwa [hfun] at h
  have hprod : HasDerivAt (fun s : ℝ => γ s 0 * γ s 1 * Real.sin (γ s 2))
      ((d 0 * γ t 1 + γ t 0 * d 1) * Real.sin (γ t 2) +
        (γ t 0 * γ t 1) * (Real.cos (γ t 2) * d 2)) t := by
    have h := hmul01.mul hsin
    have hfun : ((fun s : ℝ => γ s 0 * γ s 1) *
        fun s : ℝ => Real.sin (γ s 2)) =
        fun s : ℝ => γ s 0 * γ s 1 * Real.sin (γ s 2) := by
      funext s
      rfl
    rw [hfun] at h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hlin : HasDerivAt (fun s : ℝ => 2 * γ s 0) (2 * d 0) t := by
    simpa using h0.const_mul 2
  have hsum := hprod.add hlin
  have hfun : ((fun s : ℝ => γ s 0 * γ s 1 * Real.sin (γ s 2)) +
      fun s : ℝ => 2 * γ s 0) =
      fun s : ℝ => phi6 (γ s) := by
    funext s
    rfl
  rw [hfun] at hsum
  convert hsum using 1
  simp [dot3, Fin.sum_univ_three, vecF6]
  ring

private lemma phi6_contDiff : ContDiff ℝ 1 phi6 := by
  unfold phi6
  fun_prop

private lemma endpoint_value : phi6 end6 - phi6 start6 = Real.sqrt 2 + Real.sqrt 3 + 2 := by
  unfold phi6 end6 start6
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [Real.sin_pi_div_four, Real.sin_pi_div_three]
  ring

private lemma line_integral_value (γ : ℝ → P3) (a b : ℝ) (_hab : a < b)
    (hγ : ContDiff ℝ 1 γ) (ha : γ a = start6) (hb : γ b = end6) :
    lineIntegral6 γ a b = Real.sqrt 2 + Real.sqrt 3 + 2 := by
  let f : ℝ → ℝ := fun t => phi6 (γ t)
  let g : ℝ → ℝ := fun t => dot3 (vecF6 (γ t)) (fun i => deriv (fun s : ℝ => γ s i) t)
  have hderiv_all : ∀ x : ℝ, HasDerivAt f (g x) x := by
    intro x
    let d : P3 := fun i => deriv (fun s : ℝ => γ s i) x
    have hc : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => γ s i) (d i) x := by
      intro i
      have hci : ContDiff ℝ 1 (fun s : ℝ => γ s i) := (contDiff_pi.mp hγ) i
      exact hci.differentiable_one.differentiableAt.hasDerivAt
    have hphi := hasDerivAt_phi6_comp γ x d (hc 0) (hc 1) (hc 2)
    simpa [f, g, d] using hphi
  have hf_diff : ContDiff ℝ 1 f := phi6_contDiff.comp hγ
  have hderiv_eq : deriv f = g := by
    funext x
    exact (hderiv_all x).deriv
  have hg_cont : Continuous g := by
    rw [← hderiv_eq]
    exact hf_diff.continuous_deriv_one
  have hint : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable a b
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (f' := g) (fun x _ => hderiv_all x) hint
  unfold lineIntegral6
  change (∫ t in a..b, g t) = Real.sqrt 2 + Real.sqrt 3 + 2
  rw [hFTC]
  simp only [f, ha, hb]
  exact endpoint_value

theorem p6 : p6_stmt := by
  unfold p6_stmt
  refine ⟨potential_phi6, fun g hg => potential_const hg, ?_⟩
  intro γ a b hab hγ ha hb
  exact line_integral_value γ a b hab hγ ha hb

end
end awesome_exams.ma127.final.y2023_spring.p6
