module

public import awesome_exams.ma102a.final.y2023_spring.p8.statement
import Mathlib.Tactic.Lemma
import Aesop.Main

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2023_spring.p8

open MeasureTheory Set Filter
open scoped Interval

public section

/-! # 第 8 题解答（符号修正后的两个正确结论） -/

private lemma exists_lt_zero_of_intervalIntegral_neg (g : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) (h : (∫ t in a..b, g t) < 0) :
    ∃ t ∈ Set.Icc a b, g t < 0 := by
  by_contra hno
  have hnonneg : 0 ≤ ∫ t in a..b, g t :=
    intervalIntegral.integral_nonneg hab (fun t ht =>
      le_of_not_gt (fun hgt => hno ⟨t, ht, hgt⟩))
  linarith

private lemma exists_gt_zero_of_intervalIntegral_pos (g : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) (h : 0 < (∫ t in a..b, g t)) :
    ∃ t ∈ Set.Icc a b, 0 < g t := by
  by_contra hno
  have hnonneg : 0 ≤ ∫ t in a..b, (-g t) :=
    intervalIntegral.integral_nonneg hab (fun t ht => by
      have hle : g t ≤ 0 := le_of_not_gt (fun hgt => hno ⟨t, ht, hgt⟩)
      linarith)
  rw [intervalIntegral.integral_neg] at hnonneg
  linarith

private lemma real_volume_ball_pos (p : P2) {r : ℝ} (hr : 0 < r) :
    0 < (volume : Measure P2).real (Metric.ball p r) := by
  have hpos : (0 : ENNReal) < (volume : Measure P2) (Metric.ball p r) := by
    rw [← ball_prod_same p.1 p.2 r]
    have hv : (volume : Measure P2) =
        (volume : Measure ℝ).prod (volume : Measure ℝ) :=
      Measure.volume_eq_prod ℝ ℝ
    rw [hv, Measure.prod_prod, Real.volume_ball, Real.volume_ball]
    simp [ENNReal.ofReal_pos.mpr (by linarith [hr])]
  rw [Measure.real_def]
  exact ENNReal.toReal_pos hpos.ne' measure_ball_lt_top.ne

private lemma setIntegral_neg_of_nonpos_strict
    (D : Set P2) (g : P2 → ℝ)
    (hDopen : IsOpen D) (hgcont : ContinuousOn g D)
    (hgint : MeasureTheory.IntegrableOn g D volume)
    (hnonpos : ∀ p ∈ D, g p ≤ 0)
    (p0 : P2) (hp0 : p0 ∈ D) (hstrict : g p0 < 0) :
    (∫ p in D, g p) < 0 := by
  obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp hDopen p0 hp0
  have hcontAt : ContinuousAt g p0 := hgcont.continuousAt (hDopen.mem_nhds hp0)
  have hε : 0 < -(g p0) / 2 := by linarith
  obtain ⟨δ1, hδ1pos, hδ1⟩ :=
    Metric.continuousAt_iff.mp hcontAt (-(g p0) / 2) hε
  let ρ : ℝ := min δ1 r
  have hρpos : 0 < ρ := lt_min hδ1pos hrpos
  have hρδ : ρ ≤ δ1 := min_le_left _ _
  have hρr : ρ ≤ r := min_le_right _ _
  have hBsubD : Metric.ball p0 ρ ⊆ D :=
    (Metric.ball_subset_ball hρr).trans hball
  have hBmeas : MeasurableSet (Metric.ball p0 ρ) := Metric.isOpen_ball.measurableSet
  have hDmeas : MeasurableSet D := hDopen.measurableSet
  have hgnegB : ∀ x ∈ Metric.ball p0 ρ, g x ≤ g p0 / 2 := by
    intro x hx
    have hdist : dist x p0 < δ1 :=
      lt_of_lt_of_le (Metric.mem_ball.mp hx) hρδ
    have h := hδ1 hdist
    rw [Real.dist_eq] at h
    have h2 : g x - g p0 < -(g p0) / 2 := (abs_lt.mp h).2
    linarith
  have hgintB : MeasureTheory.IntegrableOn g (Metric.ball p0 ρ) volume :=
    hgint.mono_set hBsubD
  have hBvol_lt_top : (volume : Measure P2) (Metric.ball p0 ρ) < ⊤ :=
    measure_ball_lt_top
  have hconstint : MeasureTheory.IntegrableOn
      (fun _ : P2 => g p0 / 2) (Metric.ball p0 ρ) volume :=
    MeasureTheory.integrableOn_const (C := g p0 / 2)
      (hs := hBvol_lt_top.ne) (hC := by finiteness)
  have hleB : (∫ x in Metric.ball p0 ρ, g x) ≤
      ∫ x in Metric.ball p0 ρ, (fun _ : P2 => g p0 / 2) x :=
    setIntegral_mono_on hgintB hconstint hBmeas hgnegB
  have hconstval : (∫ x in Metric.ball p0 ρ, (fun _ : P2 => g p0 / 2) x) =
      (volume : Measure P2).real (Metric.ball p0 ρ) * (g p0 / 2) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]
  have hcneg : g p0 / 2 < 0 := by linarith
  have hBlt : (∫ x in Metric.ball p0 ρ, g x) < 0 := by
    refine lt_of_le_of_lt hleB ?_
    rw [hconstval]
    exact mul_neg_of_pos_of_neg (real_volume_ball_pos p0 hρpos) hcneg
  have hrestmeas : MeasurableSet (D \ Metric.ball p0 ρ) :=
    hDmeas.diff hBmeas
  have hgintRest : MeasureTheory.IntegrableOn g (D \ Metric.ball p0 ρ) volume :=
    hgint.mono_set (fun x hx => hx.1)
  have hdisj : Disjoint (D \ Metric.ball p0 ρ) (Metric.ball p0 ρ) := by
    rw [Set.disjoint_left]
    intro x hx hxB
    exact hx.2 hxB
  have hunion : (D \ Metric.ball p0 ρ) ∪ Metric.ball p0 ρ = D := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hBsubD hx
    · intro hx
      by_cases hxB : x ∈ Metric.ball p0 ρ
      · exact Or.inr hxB
      · exact Or.inl ⟨hx, hxB⟩
  have hsplit : (∫ p in D, g p) =
      (∫ p in D \ Metric.ball p0 ρ, g p) +
        ∫ p in Metric.ball p0 ρ, g p := by
    conv_lhs => rw [← hunion]
    exact MeasureTheory.setIntegral_union hdisj hBmeas hgintRest hgintB
  have hrestnonpos : (∫ p in D \ Metric.ball p0 ρ, g p) ≤ 0 :=
    MeasureTheory.setIntegral_nonpos hrestmeas (fun x hx => hnonpos x hx.1)
  linarith

private lemma setIntegral_pos_of_nonneg_strict
    (D : Set P2) (g : P2 → ℝ)
    (hDopen : IsOpen D) (hgcont : ContinuousOn g D)
    (hgint : MeasureTheory.IntegrableOn g D volume)
    (hnonneg : ∀ p ∈ D, 0 ≤ g p)
    (p0 : P2) (hp0 : p0 ∈ D) (hstrict : 0 < g p0) :
    0 < (∫ p in D, g p) := by
  have h := setIntegral_neg_of_nonpos_strict D (fun p => -g p) hDopen
    hgcont.neg hgint.neg
    (fun p hp => by
      have := hnonneg p hp
      linarith)
    p0 hp0 (by linarith)
  rw [MeasureTheory.integral_neg] at h
  linarith

private lemma continuous_curl {P Q : P2 → ℝ} (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) :
    Continuous (fun p => partialX Q p - partialY P p) := by
  have hn : (1 : WithTop ℕ∞) ≠ 0 := by simp
  have hQx : Continuous (partialX Q) := by
    change Continuous (fun p : P2 => fderiv ℝ Q p (1, 0))
    have h := hQ.continuous_fderiv_apply hn
    have hcomp : Continuous (fun p : P2 => (p, ((1 : ℝ), (0 : ℝ)))) := by fun_prop
    simpa [Function.comp_def] using h.comp hcomp
  have hPy : Continuous (partialY P) := by
    change Continuous (fun p : P2 => fderiv ℝ P p (0, 1))
    have h := hP.continuous_fderiv_apply hn
    have hcomp : Continuous (fun p : P2 => (p, ((0 : ℝ), (1 : ℝ)))) := by fun_prop
    simpa [Function.comp_def] using h.comp hcomp
  exact hQx.sub hPy

theorem p8_obtuse : p8_obtuse_stmt := by
  intro dom P Q hP hQ hnonpos hstrict
  let g : P2 → ℝ := fun p => partialX Q p - partialY P p
  have hgcont_global : Continuous g := continuous_curl hP hQ
  have hgint : IntegrableOn g dom.D volume :=
    (hgcont_global.continuousOn.integrableOn_compact
      dom.isBounded_D.isCompact_closure).mono_set subset_closure
  have hnonpos' : ∀ p ∈ dom.D, g p ≤ 0 := by
    intro p hp
    have h := hnonpos p hp
    dsimp [g]
    linarith
  obtain ⟨p0, hp0, hp0gt⟩ := hstrict
  have hstrict' : g p0 < 0 := by
    dsimp [g]
    linarith
  have hdouble : (∫ p in dom.D, g p) < 0 :=
    setIntegral_neg_of_nonpos_strict dom.D g dom.isOpen_D hgcont_global.continuousOn hgint
      hnonpos' p0 hp0 hstrict'
  have hbint : boundaryIntegral dom P Q < 0 := by
    rw [boundaryIntegral, vector_calculus.green_theorem_smoothDiskDomain dom hP hQ]
    exact hdouble
  unfold boundaryIntegral at hbint
  exact exists_lt_zero_of_intervalIntegral_neg
    (fun t => dot2 (vectorField P Q (dom.γ t)) (dom.tangent t))
    (by positivity) hbint

theorem p8_acute_reversed : p8_acute_reversed_stmt := by
  intro dom P Q hP hQ hnonpos hstrict
  let g : P2 → ℝ := fun p => partialX Q p - partialY P p
  have hgcont_global : Continuous g := continuous_curl hP hQ
  have hgint : IntegrableOn g dom.D volume :=
    (hgcont_global.continuousOn.integrableOn_compact
      dom.isBounded_D.isCompact_closure).mono_set subset_closure
  have hnonneg' : ∀ p ∈ dom.D, 0 ≤ g p := by
    intro p hp
    have h := hnonpos p hp
    dsimp [g]
    linarith
  obtain ⟨p0, hp0, hp0lt⟩ := hstrict
  have hstrict' : 0 < g p0 := by
    dsimp [g]
    linarith
  have hdouble : 0 < (∫ p in dom.D, g p) :=
    setIntegral_pos_of_nonneg_strict dom.D g dom.isOpen_D hgcont_global.continuousOn hgint
      hnonneg' p0 hp0 hstrict'
  have hbint : 0 < boundaryIntegral dom P Q := by
    rw [boundaryIntegral, vector_calculus.green_theorem_smoothDiskDomain dom hP hQ]
    exact hdouble
  unfold boundaryIntegral at hbint
  exact exists_gt_zero_of_intervalIntegral_pos
    (fun t => dot2 (vectorField P Q (dom.γ t)) (dom.tangent t))
    (by positivity) hbint

theorem p8 : p8_stmt := ⟨p8_obtuse, p8_acute_reversed⟩

end

end awesome_exams.ma102a.final.y2023_spring.p8
