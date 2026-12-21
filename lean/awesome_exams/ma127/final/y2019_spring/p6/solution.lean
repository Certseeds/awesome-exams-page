module

public import awesome_exams.ma127.final.y2019_spring.p6.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p6

public section

private lemma amgm3_identity (u v w : ℝ) :
    (u + v + w) ^ 3 - 27 * u * v * w =
      (u - v) ^ 2 * ((u + v) / 2 + (7 / 2) * w) +
      (v - w) ^ 2 * ((v + w) / 2 + (7 / 2) * u) +
      (w - u) ^ 2 * ((w + u) / 2 + (7 / 2) * v) := by
  ring

private lemma amgm3_le_cube (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    27 * u * v * w ≤ (u + v + w) ^ 3 := by
  have h := amgm3_identity u v w
  have h1 : 0 ≤ (u - v) ^ 2 * ((u + v) / 2 + (7 / 2) * w) := by
    apply mul_nonneg (sq_nonneg _)
    nlinarith [hu, hv, hw]
  have h2 : 0 ≤ (v - w) ^ 2 * ((v + w) / 2 + (7 / 2) * u) := by
    apply mul_nonneg (sq_nonneg _)
    nlinarith [hu, hv, hw]
  have h3 : 0 ≤ (w - u) ^ 2 * ((w + u) / 2 + (7 / 2) * v) := by
    apply mul_nonneg (sq_nonneg _)
    nlinarith [hu, hv, hw]
  linarith [h, h1, h2, h3]

private lemma amgm3_eq_of_eq {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hpos : 0 < u * v * w) (hsum : u + v + w = 1) (hprod : 27 * u * v * w = 1) :
    u = 1 / 3 ∧ v = 1 / 3 ∧ w = 1 / 3 := by
  have hu_pos : 0 < u := by
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0] at hpos
      nlinarith
    exact lt_of_le_of_ne hu (Ne.symm hu0)
  have hv_pos : 0 < v := by
    have hv0 : v ≠ 0 := by
      intro h0
      rw [h0] at hpos
      nlinarith
    exact lt_of_le_of_ne hv (Ne.symm hv0)
  have hw_pos : 0 < w := by
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0] at hpos
      nlinarith
    exact lt_of_le_of_ne hw (Ne.symm hw0)
  have hP : (u + v + w) ^ 3 - 27 * u * v * w = 0 := by
    rw [hsum, hprod]
    norm_num
  let t1 : ℝ := (u - v) ^ 2 * ((u + v) / 2 + (7 / 2) * w)
  let t2 : ℝ := (v - w) ^ 2 * ((v + w) / 2 + (7 / 2) * u)
  let t3 : ℝ := (w - u) ^ 2 * ((w + u) / 2 + (7 / 2) * v)
  have hid : (u + v + w) ^ 3 - 27 * u * v * w = t1 + t2 + t3 := by
    dsimp [t1, t2, t3]
    exact amgm3_identity u v w
  have hsum0 : t1 + t2 + t3 = 0 := by
    rw [← hid]
    exact hP
  have ht1n : 0 ≤ t1 := by
    dsimp [t1]
    apply mul_nonneg (sq_nonneg _)
    nlinarith [hu, hv, hw]
  have ht2n : 0 ≤ t2 := by
    dsimp [t2]
    apply mul_nonneg (sq_nonneg _)
    nlinarith [hu, hv, hw]
  have ht3n : 0 ≤ t3 := by
    dsimp [t3]
    apply mul_nonneg (sq_nonneg _)
    nlinarith [hu, hv, hw]
  have ht1 : t1 = 0 := by linarith
  have ht2 : t2 = 0 := by linarith
  have ht3 : t3 = 0 := by linarith
  have c1pos : 0 < (u + v) / 2 + (7 / 2) * w := by linarith
  have c2pos : 0 < (v + w) / 2 + (7 / 2) * u := by linarith
  have c3pos : 0 < (w + u) / 2 + (7 / 2) * v := by linarith
  have huv_sq : (u - v) ^ 2 = 0 := by
    have ht1' : (u - v) ^ 2 * ((u + v) / 2 + (7 / 2) * w) = 0 := by
      simpa [t1] using ht1
    rcases mul_eq_zero.mp ht1' with h | h
    · exact h
    · exact absurd h (ne_of_gt c1pos)
  have hvw_sq : (v - w) ^ 2 = 0 := by
    have ht2' : (v - w) ^ 2 * ((v + w) / 2 + (7 / 2) * u) = 0 := by
      simpa [t2] using ht2
    rcases mul_eq_zero.mp ht2' with h | h
    · exact h
    · exact absurd h (ne_of_gt c2pos)
  have hwu_sq : (w - u) ^ 2 = 0 := by
    have ht3' : (w - u) ^ 2 * ((w + u) / 2 + (7 / 2) * v) = 0 := by
      simpa [t3] using ht3
    rcases mul_eq_zero.mp ht3' with h | h
    · exact h
    · exact absurd h (ne_of_gt c3pos)
  have huv : u = v := by
    have h := sq_eq_zero_iff.mp huv_sq
    linarith
  have hvw : v = w := by
    have h := sq_eq_zero_iff.mp hvw_sq
    linarith
  have h3u : 3 * u = 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · rw [← huv]
    linarith
  · rw [← hvw, ← huv]
    linarith

private lemma eq_div_sqrt_three_of_sq {x a : ℝ} (hx : 0 < x) (ha : 0 < a)
    (h : x ^ 2 / a ^ 2 = 1 / 3) : x = a / Real.sqrt 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha2 : a ^ 2 ≠ 0 := by positivity
  have hx2 : x ^ 2 = a ^ 2 / 3 := by
    field_simp [ha2] at h
    linarith
  have hy2 : (a / Real.sqrt 3) ^ 2 = a ^ 2 / 3 := by
    rw [div_pow, h3]
  have hsquares : x ^ 2 = (a / Real.sqrt 3) ^ 2 := by
    rw [hx2, hy2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquares with hxeq | hxeq
  · exact hxeq
  · exfalso
    have hypos : 0 < a / Real.sqrt 3 := by positivity
    linarith

private lemma halfBoxVolume6_sqrt3 (a b c : ℝ) :
    halfBoxVolume6 (a / Real.sqrt 3) (b / Real.sqrt 3) (c / Real.sqrt 3) =
      8 * a * b * c / (3 * Real.sqrt 3) := by
  unfold halfBoxVolume6
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hcube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [h3]
  calc
    halfBoxVolume6 (a / Real.sqrt 3) (b / Real.sqrt 3) (c / Real.sqrt 3)
        = 8 * (a * b * c) /
            (Real.sqrt 3 * Real.sqrt 3 * Real.sqrt 3) := by
          unfold halfBoxVolume6
          field_simp [hs]
    _ = 8 * a * b * c / (3 * Real.sqrt 3) := by
          have hsss : Real.sqrt 3 * Real.sqrt 3 * Real.sqrt 3 =
              3 * Real.sqrt 3 := by
            calc
              Real.sqrt 3 * Real.sqrt 3 * Real.sqrt 3 =
                  Real.sqrt 3 ^ 3 := by ring
              _ = 3 * Real.sqrt 3 := hcube
          rw [hsss]
          ring

private lemma optimal_boxInsideEllipsoid6 {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    BoxInsideEllipsoid6 a b c (a / Real.sqrt 3) (b / Real.sqrt 3) (c / Real.sqrt 3) := by
  unfold BoxInsideEllipsoid6
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha0 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  have hb0 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
  have hc0 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  rw [div_pow, div_pow, div_pow, h3]
  have hsum :
      a ^ 2 / 3 / a ^ 2 + b ^ 2 / 3 / b ^ 2 + c ^ 2 / 3 / c ^ 2 = 1 := by
    field_simp [ha0, hb0, hc0]
    ring
  linarith

private lemma p6_half {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbox : BoxInsideEllipsoid6 a b c x y z) :
    halfBoxVolume6 x y z ≤ 8 * a * b * c / (3 * Real.sqrt 3) ∧
      (halfBoxVolume6 x y z = 8 * a * b * c / (3 * Real.sqrt 3) ↔
        x = a / Real.sqrt 3 ∧ y = b / Real.sqrt 3 ∧
          z = c / Real.sqrt 3) := by
  unfold BoxInsideEllipsoid6 at hbox
  rcases hbox with ⟨hx, hy, hz, hle⟩
  let u : ℝ := x ^ 2 / a ^ 2
  let v : ℝ := y ^ 2 / b ^ 2
  let w : ℝ := z ^ 2 / c ^ 2
  let R : ℝ := x * y * z / (a * b * c)
  have hu : 0 ≤ u := by
    dsimp [u]
    exact div_nonneg (sq_nonneg x) (sq_nonneg a)
  have hv : 0 ≤ v := by
    dsimp [v]
    exact div_nonneg (sq_nonneg y) (sq_nonneg b)
  have hw : 0 ≤ w := by
    dsimp [w]
    exact div_nonneg (sq_nonneg z) (sq_nonneg c)
  have hsum_le : u + v + w ≤ 1 := by
    dsimp [u, v, w]
    exact hle
  have h27 : 27 * u * v * w ≤ 1 := by
    have h1 := amgm3_le_cube u v w hu hv hw
    have hsum_nonneg : 0 ≤ u + v + w := by linarith
    have hcube_le : (u + v + w) ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ hsum_nonneg hsum_le 3
    linarith
  have huvw_eq : u * v * w = R ^ 2 := by
    dsimp [u, v, w, R]
    have ha0 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
    have hb0 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
    have hc0 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    have habc : a * b * c ≠ 0 := by positivity
    field_simp [ha0, hb0, hc0, habc]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hTpos : 0 < 1 / (3 * Real.sqrt 3) := by positivity
  have hEsq : (1 / (3 * Real.sqrt 3)) ^ 2 = 1 / 27 := by
    rw [div_pow, mul_pow, h3]
    norm_num
  have hRpos : 0 < R := by
    dsimp [R]
    exact div_pos (mul_pos (mul_pos hx hy) hz) (mul_pos (mul_pos ha hb) hc)
  have hRsq_le : R ^ 2 ≤ (1 / (3 * Real.sqrt 3)) ^ 2 := by
    have h' : 27 * (u * v * w) ≤ 1 := by
      calc
        27 * (u * v * w) = 27 * u * v * w := by ring
        _ ≤ 1 := h27
    have h : u * v * w ≤ 1 / 27 := by linarith
    rw [huvw_eq] at h
    rw [hEsq]
    exact h
  have hR_le : R ≤ 1 / (3 * Real.sqrt 3) := by
    have h := sq_le_sq.mp hRsq_le
    have hRabs : |R| = R := abs_of_nonneg (le_of_lt hRpos)
    have hTabs : |1 / (3 * Real.sqrt 3)| = 1 / (3 * Real.sqrt 3) :=
      abs_of_nonneg (le_of_lt hTpos)
    rw [hRabs, hTabs] at h
    exact h
  have hvol_le : halfBoxVolume6 x y z ≤ 8 * a * b * c / (3 * Real.sqrt 3) := by
    have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc
    have hxyz_le : x * y * z ≤ a * b * c / (3 * Real.sqrt 3) := by
      calc
        x * y * z = (a * b * c) * R := by
          dsimp [R]
          field_simp [habc_pos.ne']
        _ ≤ (a * b * c) * (1 / (3 * Real.sqrt 3)) :=
            mul_le_mul_of_nonneg_left hR_le (le_of_lt habc_pos)
        _ = a * b * c / (3 * Real.sqrt 3) := by ring
    unfold halfBoxVolume6
    calc
      8 * x * y * z = 8 * (x * y * z) := by ring
      _ ≤ 8 * (a * b * c / (3 * Real.sqrt 3)) :=
          mul_le_mul_of_nonneg_left hxyz_le (by norm_num)
      _ = 8 * a * b * c / (3 * Real.sqrt 3) := by ring
  refine ⟨hvol_le, ?_⟩
  constructor
  · intro heq
    have hR_eq : R = 1 / (3 * Real.sqrt 3) := by
      have hvol := heq
      unfold halfBoxVolume6 at hvol
      have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc
      have h8 : (8 : ℝ) ≠ 0 := by norm_num
      have habc : a * b * c ≠ 0 := habc_pos.ne'
      have hs : Real.sqrt 3 ≠ 0 := by positivity
      dsimp [R]
      field_simp [habc, hs] at hvol ⊢
      linarith
    have hRpos' : 0 < R := by
      dsimp [R]
      exact div_pos (mul_pos (mul_pos hx hy) hz) (mul_pos (mul_pos ha hb) hc)
    have hprod_eq : 27 * u * v * w = 1 := by
      have h : u * v * w = 1 / 27 := by
        rw [huvw_eq, hR_eq, hEsq]
      calc
        27 * u * v * w = 27 * (u * v * w) := by ring
        _ = 27 * (1 / 27) := by rw [h]
        _ = 1 := by norm_num
    have hcube_ge : 1 ≤ (u + v + w) ^ 3 := by
      have h1 := amgm3_le_cube u v w hu hv hw
      linarith
    have hsum_nonneg : 0 ≤ u + v + w := by linarith
    have hsum_ge : 1 ≤ u + v + w := by
      by_contra hnot
      have hlt : u + v + w < 1 := lt_of_not_ge hnot
      have hlt3 : (u + v + w) ^ 3 < 1 ^ 3 :=
        pow_lt_pow_left₀ hlt hsum_nonneg (by norm_num : (3 : ℕ) ≠ 0)
      norm_num at hlt3
      linarith
    have hsum_eq : u + v + w = 1 := le_antisymm hsum_le hsum_ge
    have huvw_pos : 0 < u * v * w := by
      linarith
    obtain ⟨hu13, hv13, hw13⟩ :=
      amgm3_eq_of_eq hu hv hw huvw_pos hsum_eq hprod_eq
    refine ⟨?_, ?_, ?_⟩
    · exact eq_div_sqrt_three_of_sq hx ha (by simpa [u] using hu13)
    · exact eq_div_sqrt_three_of_sq hy hb (by simpa [v] using hv13)
    · exact eq_div_sqrt_three_of_sq hz hc (by simpa [w] using hw13)
  · rintro ⟨hx_eq, hy_eq, hz_eq⟩
    rw [hx_eq, hy_eq, hz_eq]
    exact halfBoxVolume6_sqrt3 a b c

theorem p6 : p6_stmt := by
  intro a b c ha hb hc
  refine ⟨optimal_boxInsideEllipsoid6 ha hb hc, ?_⟩
  intro L W H hbox
  have hhalf := p6_half ha hb hc hbox
  have hvol : halfBoxVolume6 (L / 2) (W / 2) (H / 2) = L * W * H := by
    unfold halfBoxVolume6
    ring
  rw [hvol] at hhalf
  refine ⟨hhalf.1, ?_⟩
  rw [hhalf.2]
  constructor
  · rintro ⟨hL, hW, hH⟩
    refine ⟨by rw [mul_div_assoc, ← hL]; ring,
      by rw [mul_div_assoc, ← hW]; ring,
      by rw [mul_div_assoc, ← hH]; ring⟩
  · rintro ⟨hL, hW, hH⟩
    refine ⟨by rw [hL]; ring, by rw [hW]; ring, by rw [hH]; ring⟩

end

end awesome_exams.ma127.final.y2019_spring.p6
