module

public import awesome_exams.ma127.final.y2024_spring.p7.statement

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p7

open MeasureTheory

public section

private noncomputable def phi7 (p : P3) : ℝ :=
  p 0 ^ 2 * p 1 * p 2 + p 0 * p 2 ^ 2 + p 2 / p 0 - p 1

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hfg : ∀ t, g t = f t) (hder : f' = g') :
    HasDerivAt g g' x :=
  (h.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)).congr_deriv hder

private lemma partial7_eq_fderiv (g : P3 → ℝ) (p : P3) (i : Fin 3)
    (hg : DifferentiableAt ℝ g p) :
    partial7 g i p = fderiv ℝ g p (Pi.single i (1 : ℝ)) := by
  unfold partial7
  have hc : HasDerivAt (fun t : ℝ => Function.update p i (p i + t))
      (Pi.single i (1 : ℝ)) 0 := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hji : j = i
    · subst j
      have hfun : (fun t : ℝ => Function.update p i (p i + t) i) =
          fun t : ℝ => p i + t := by
        funext t
        simp
      rw [hfun]
      have h := ((hasDerivAt_id' (0 : ℝ)).const_add (p i))
      simpa [Pi.single_eq_same] using h
    · have hfun : (fun t : ℝ => Function.update p i (p i + t) j) =
          fun _ : ℝ => p j := by
        funext t
        simp [Function.update, hji]
      rw [hfun]
      have hzero : (Pi.single i (1 : ℝ) : P3) j = 0 :=
        Pi.single_eq_of_ne (M := fun _ : Fin 3 => ℝ) hji (1 : ℝ)
      rw [hzero]
      simpa using hasDerivAt_const (0 : ℝ) (p j)
  have hF : HasFDerivAt g (fderiv ℝ g p)
      ((fun t : ℝ => Function.update p i (p i + t)) 0) := by
    simpa using hg.hasFDerivAt
  have hcomp := hF.comp_hasDerivAt 0 hc
  simpa [Function.comp_def] using hcomp.deriv

private lemma fderiv_apply_eq_sum (g : P3 → ℝ) (p v : P3)
    (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ g p v = ∑ i : Fin 3, v i * partial7 g i p := by
  have hdecomp : v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul]
  have hsym := partial7_eq_fderiv g p i hg
  rw [hsym]

private lemma phi7_partial0 (p : P3) (hp : 0 < p 0) :
    partial7 phi7 0 p = vecF7 p 0 := by
  unfold partial7 phi7 vecF7
  simp only [Function.update_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    Matrix.cons_val_zero]
  have hlin : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add (p 0)
  have hpow : HasDerivAt (fun t : ℝ => (p 0 + t) ^ 2) (2 * p 0) 0 := by
    refine hasDerivAt_congr (hlin.pow 2) ?_ (by ring_nf)
    intro t
    simp [Pi.pow_apply]
  have hterm1 : HasDerivAt (fun t : ℝ => (p 0 + t) ^ 2 * p 1 * p 2)
      (2 * p 0 * p 1 * p 2) 0 := by
    refine hasDerivAt_congr ((hpow.mul_const (p 1)).mul_const (p 2)) ?_ (by ring)
    intro t
    rfl
  have hterm2 : HasDerivAt (fun t : ℝ => (p 0 + t) * p 2 ^ 2)
      (p 2 ^ 2) 0 := by
    refine hasDerivAt_congr (hlin.mul_const (p 2 ^ 2)) ?_ (by ring)
    intro t
    rfl
  have hterm3 : HasDerivAt (fun t : ℝ => p 2 / (p 0 + t))
      (-(p 2) / p 0 ^ 2) 0 := by
    have hc : HasDerivAt (fun _ : ℝ => p 2) 0 0 := hasDerivAt_const 0 (p 2)
    have h := hc.div hlin (by simpa using hp.ne')
    refine hasDerivAt_congr h ?_ ?_
    · intro t
      rfl
    · field_simp [hp.ne']
      ring
  have hterm4 : HasDerivAt (fun _ : ℝ => p 1) 0 0 := hasDerivAt_const 0 (p 1)
  have htot : HasDerivAt (fun t : ℝ => (p 0 + t) ^ 2 * p 1 * p 2 +
      (p 0 + t) * p 2 ^ 2 + p 2 / (p 0 + t) - p 1)
      (2 * p 0 * p 1 * p 2 + p 2 ^ 2 - p 2 / p 0 ^ 2) 0 := by
    refine hasDerivAt_congr (((hterm1.add hterm2).add hterm3).sub hterm4) ?_ (by ring)
    intro t
    simp only [Pi.add_apply, Pi.sub_apply]
  exact htot.deriv

private lemma phi7_partial1 (p : P3) :
    partial7 phi7 1 p = vecF7 p 1 := by
  unfold partial7 phi7 vecF7
  simp only [Function.update_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    Matrix.cons_val_one]
  have hlin : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add (p 1)
  have hterm1 : HasDerivAt (fun t : ℝ => p 0 ^ 2 * (p 1 + t) * p 2)
      (p 0 ^ 2 * p 2) 0 := by
    refine hasDerivAt_congr (hlin.const_mul (p 0 ^ 2 * p 2)) ?_ (by ring)
    intro t
    ring
  have hrest : HasDerivAt (fun t : ℝ => p 0 * p 2 ^ 2 + p 2 / p 0 - (p 1 + t)) (-1) 0 := by
    have hconst : HasDerivAt (fun _ : ℝ => p 0 * p 2 ^ 2 + p 2 / p 0) 0 0 :=
      hasDerivAt_const 0 _
    refine hasDerivAt_congr (hconst.sub hlin) ?_ (by ring)
    intro t
    simp only [Pi.sub_apply]
  have htot : HasDerivAt (fun t : ℝ => p 0 ^ 2 * (p 1 + t) * p 2 +
      p 0 * p 2 ^ 2 + p 2 / p 0 - (p 1 + t)) (p 0 ^ 2 * p 2 - 1) 0 := by
    refine hasDerivAt_congr (hterm1.add hrest) ?_ (by ring)
    intro t
    simp only [Pi.add_apply]
    ring
  exact htot.deriv

private lemma phi7_partial2 (p : P3) :
    partial7 phi7 2 p = vecF7 p 2 := by
  unfold partial7 phi7 vecF7
  simp only [Function.update_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  have hvec : (![2 * p 0 * p 1 * p 2 + p 2 ^ 2 - p 2 / p 0 ^ 2,
      p 0 ^ 2 * p 2 - 1, p 0 ^ 2 * p 1 + 2 * p 0 * p 2 + 1 / p 0] : P3) 2 =
      p 0 ^ 2 * p 1 + 2 * p 0 * p 2 + 1 / p 0 := by
    simp
  rw [hvec]
  have hlin : HasDerivAt (fun t : ℝ => p 2 + t) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add (p 2)
  have htermA : HasDerivAt (fun t : ℝ => p 0 ^ 2 * p 1 * (p 2 + t))
      (p 0 ^ 2 * p 1) 0 := by
    refine hasDerivAt_congr (hlin.const_mul (p 0 ^ 2 * p 1)) ?_ (by ring)
    intro t
    ring
  have hpow : HasDerivAt (fun t : ℝ => (p 2 + t) ^ 2) (2 * p 2) 0 := by
    refine hasDerivAt_congr (hlin.pow 2) ?_ (by ring_nf)
    intro t
    simp [Pi.pow_apply]
  have htermB : HasDerivAt (fun t : ℝ => p 0 * (p 2 + t) ^ 2)
      (2 * p 0 * p 2) 0 := by
    refine hasDerivAt_congr (hpow.const_mul (p 0)) ?_ (by ring)
    intro t
    ring
  have htermC : HasDerivAt (fun t : ℝ => (p 2 + t) / p 0)
      (1 / p 0) 0 := by
    have h := hlin.div_const (p 0)
    refine hasDerivAt_congr h ?_ (by ring)
    intro t
    rfl
  have htermD : HasDerivAt (fun _ : ℝ => p 1) 0 0 := hasDerivAt_const 0 (p 1)
  have htot : HasDerivAt (fun t : ℝ => p 0 ^ 2 * p 1 * (p 2 + t) +
      p 0 * (p 2 + t) ^ 2 + (p 2 + t) / p 0 - p 1)
      (p 0 ^ 2 * p 1 + 2 * p 0 * p 2 + 1 / p 0) 0 := by
    refine hasDerivAt_congr (((htermA.add htermB).add htermC).sub htermD) ?_ (by ring)
    intro t
    simp only [Pi.add_apply, Pi.sub_apply]
  exact htot.deriv

private lemma phi7_differentiableAt (p : P3) (hp : p 0 ≠ 0) :
    DifferentiableAt ℝ phi7 p := by
  unfold phi7
  have hnum : DifferentiableAt ℝ (fun p : P3 => p 2) p := by fun_prop
  have hden : DifferentiableAt ℝ (fun p : P3 => p 0) p := by fun_prop
  have hinv : DifferentiableAt ℝ (fun p : P3 => (p 0)⁻¹) p :=
    DifferentiableAt.inv (h := fun p : P3 => p 0) (z := p) hden hp
  have hdiv : DifferentiableAt ℝ (fun p : P3 => p 2 / p 0) p := by
    have hmul := hnum.mul hinv
    convert hmul using 1
    ext q
    simp [div_eq_mul_inv]
  have hpoly : DifferentiableAt ℝ
      (fun p : P3 => p 0 ^ 2 * p 1 * p 2 + p 0 * p 2 ^ 2 - p 1) p := by
    fun_prop
  have hsum := hpoly.add hdiv
  convert hsum using 1
  ext q
  simp only [Pi.add_apply]
  ring

private lemma isPotential7_phi7 : IsPotential7 phi7 := by
  refine ⟨fun p hp => phi7_differentiableAt p hp.ne', fun p hp i => ?_⟩
  fin_cases i
  · exact phi7_partial0 p hp
  · exact phi7_partial1 p
  · exact phi7_partial2 p

private lemma phi7_fderiv_dot (p : P3) (hp : 0 < p 0) (v : P3) :
    fderiv ℝ phi7 p v = dot3 (vecF7 p) v := by
  have hdiff : DifferentiableAt ℝ phi7 p := phi7_differentiableAt p hp.ne'
  rw [fderiv_apply_eq_sum phi7 p v hdiff]
  unfold dot3
  apply Finset.sum_congr rfl
  intro i _
  rw [isPotential7_phi7.2 p hp i]
  rw [mul_comm]

private noncomputable def curveDeriv7 (t : ℝ) : P3 :=
  ![-Real.sin t, Real.cos t, Real.exp (t - 1) + t * Real.exp (t - 1)]

private lemma hasDerivAt_curve7 (t : ℝ) : HasDerivAt curve7 (curveDeriv7 t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [curve7, curveDeriv7] using Real.hasDerivAt_cos t
  · simpa [curve7, curveDeriv7] using Real.hasDerivAt_sin t
  · simp only [curve7, curveDeriv7, Fin.reduceFinMk, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hlin : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id' t).sub_const 1
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (s - 1)) (Real.exp (t - 1) * 1) t :=
      hlin.exp
    have hmul : HasDerivAt (fun s : ℝ => s * Real.exp (s - 1))
        (1 * Real.exp (t - 1) + t * (Real.exp (t - 1) * 1)) t :=
      (hasDerivAt_id' t).mul hexp
    refine hasDerivAt_congr hmul ?_ ?_
    · intro s
      rfl
    · ring

private lemma deriv_curve7_eq (t : ℝ) (i : Fin 3) :
    deriv (fun s : ℝ => curve7 s i) t = curveDeriv7 t i := by
  exact (hasDerivAt_pi.mp (hasDerivAt_curve7 t) i).deriv

private lemma hasDerivAt_phi7_curve7 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => phi7 (curve7 s))
      (dot3 (vecF7 (curve7 t)) (curveDeriv7 t)) t := by
  have hcospos : 0 < Real.cos t := by
    have hmem : t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      refine ⟨?_, ?_⟩
      · have hpi : 0 < Real.pi / 2 := by linarith [Real.pi_gt_three]
        linarith [ht.1, hpi]
      · linarith [ht.2, Real.pi_gt_three]
    exact Real.cos_pos_of_mem_Ioo hmem
  have hcur0 : 0 < curve7 t 0 := by
    simpa [curve7] using hcospos
  have hdiff : DifferentiableAt ℝ phi7 (curve7 t) :=
    phi7_differentiableAt (curve7 t) hcur0.ne'
  have hF := hdiff.hasFDerivAt
  have hcomp := hF.comp_hasDerivAt t (hasDerivAt_curve7 t)
  have hfd : fderiv ℝ phi7 (curve7 t) (curveDeriv7 t) =
      dot3 (vecF7 (curve7 t)) (curveDeriv7 t) :=
    phi7_fderiv_dot (curve7 t) hcur0 (curveDeriv7 t)
  have hcomp2 := hcomp.congr_deriv hfd
  simpa [Function.comp_def] using hcomp2

private lemma dot3_curveDeriv7_formula (t : ℝ) :
    dot3 (vecF7 (curve7 t)) (curveDeriv7 t) =
      (2 * Real.cos t * Real.sin t * (t * Real.exp (t - 1)) +
        (t * Real.exp (t - 1)) ^ 2 -
        (t * Real.exp (t - 1)) / (Real.cos t) ^ 2) * (-Real.sin t) +
      ((Real.cos t) ^ 2 * (t * Real.exp (t - 1)) - 1) * Real.cos t +
      ((Real.cos t) ^ 2 * Real.sin t +
        2 * Real.cos t * (t * Real.exp (t - 1)) + 1 / Real.cos t) *
        (Real.exp (t - 1) + t * Real.exp (t - 1)) := by
  simp [dot3, vecF7, curve7, curveDeriv7, Fin.sum_univ_three]

private lemma continuousOn_integrand :
    ContinuousOn (fun t : ℝ => dot3 (vecF7 (curve7 t)) (curveDeriv7 t))
      (Set.uIcc (0 : ℝ) 1) := by
  have hrewrite : (fun t : ℝ => dot3 (vecF7 (curve7 t)) (curveDeriv7 t)) =
      fun t : ℝ =>
        (2 * Real.cos t * Real.sin t * (t * Real.exp (t - 1)) +
          (t * Real.exp (t - 1)) ^ 2 -
          (t * Real.exp (t - 1)) / (Real.cos t) ^ 2) * (-Real.sin t) +
        ((Real.cos t) ^ 2 * (t * Real.exp (t - 1)) - 1) * Real.cos t +
        ((Real.cos t) ^ 2 * Real.sin t +
          2 * Real.cos t * (t * Real.exp (t - 1)) + 1 / Real.cos t) *
          (Real.exp (t - 1) + t * Real.exp (t - 1)) := by
    funext t
    exact dot3_curveDeriv7_formula t
  rw [hrewrite, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcospos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Real.cos t := by
    intro t ht
    have hmem : t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      refine ⟨?_, ?_⟩
      · have hpi : 0 < Real.pi / 2 := by linarith [Real.pi_gt_three]
        linarith [ht.1, hpi]
      · linarith [ht.2, Real.pi_gt_three]
    exact Real.cos_pos_of_mem_Ioo hmem
  have hcos : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.cos t ≠ 0 := fun t ht => (hcospos t ht).ne'
  have hcos2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.cos t ^ 2 ≠ 0 :=
    fun t ht => pow_ne_zero 2 (hcos t ht)
  fun_prop

private lemma phi7_curve_endpoint :
    phi7 (curve7 1) - phi7 (curve7 0) =
      Real.cos 1 + 1 / Real.cos 1 - (Real.sin 1) ^ 3 := by
  simp only [phi7, curve7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  have h := Real.sin_sq_add_cos_sq 1
  field_simp [Real.cos_one_pos.ne']
  linear_combination (Real.cos 1 * Real.sin 1) * h

theorem p7 : p7_stmt := by
  unfold p7_stmt
  constructor
  · exact ⟨phi7, isPotential7_phi7⟩
  · unfold lineIntegral7
    have hfun : (fun t : ℝ => dot3 (vecF7 (curve7 t))
        (fun i : Fin 3 => deriv (fun s : ℝ => curve7 s i) t)) =
        fun t : ℝ => dot3 (vecF7 (curve7 t)) (curveDeriv7 t) := by
      funext t
      congr 1
      funext i
      exact deriv_curve7_eq t i
    rw [hfun]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => phi7 (curve7 s))
          (dot3 (vecF7 (curve7 t)) (curveDeriv7 t)) t := by
      intro t ht
      have htI : t ∈ Set.Icc (0 : ℝ) 1 := by
        have hui : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 :=
          Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)
        rwa [hui] at ht
      exact hasDerivAt_phi7_curve7 t htI
    have hint : IntervalIntegrable
        (fun t : ℝ => dot3 (vecF7 (curve7 t)) (curveDeriv7 t)) volume 0 1 :=
      continuousOn_integrand.intervalIntegrable
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hFTC]
    exact phi7_curve_endpoint

end

end awesome_exams.ma127.final.y2024_spring.p7
