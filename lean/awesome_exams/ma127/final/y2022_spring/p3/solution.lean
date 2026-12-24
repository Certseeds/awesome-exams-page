module

public import awesome_exams.ma127.final.y2022_spring.p3.statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p3

public section

theorem p3 : p3_stmt := by
  intro a b c d
  unfold IsTargetPlane3 Plane3 line1_3 line2_3
  constructor
  · rintro ⟨hne, h0, hl1, hl2⟩
    have hd : d = 0 := by
      have h0' : a * 0 + b * 0 + c * 0 + d = 0 := by simpa using h0
      linarith
    have hbc : b + c = 0 := by
      by_contra hne_bc
      have hmem := hl1 (-(a - b + 2 * c + d) / (b + c))
      apply hmem
      change a * 1 + b * (-1 + -(a - b + 2 * c + d) / (b + c)) +
          c * (2 + -(a - b + 2 * c + d) / (b + c)) + d = 0
      field_simp [hne_bc]
      ring
    have habc : a + 2 * b + c = 0 := by
      by_contra hne_abc
      have hmem := hl2 (-(-a - 2 * b + c + d) / (a + 2 * b + c))
      apply hmem
      change a * (-1 + -(-a - 2 * b + c + d) / (a + 2 * b + c)) +
          b * (-2 + 2 * (-(-a - 2 * b + c + d) / (a + 2 * b + c))) +
          c * (1 + -(-a - 2 * b + c + d) / (a + 2 * b + c)) + d = 0
      field_simp [hne_abc]
      ring
    have hc : c = -b := by linarith
    have ha : a = -b := by linarith
    refine ⟨hd, b, ?_, ha, rfl, hc⟩
    intro hb
    apply hne
    exact ⟨by linarith, hb, by linarith⟩
  · rintro ⟨hd, k, hk, ha, hb, hc⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨_, hb0, _⟩
      exact hk (hb ▸ hb0)
    · change a * 0 + b * 0 + c * 0 + d = 0
      linarith
    · intro t hmem
      have heq : a * 1 + b * (-1 + t) + c * (2 + t) + d = 0 := by simpa using hmem
      have hk0 : -4 * k = 0 := by
        rw [ha, hb, hc, hd] at heq
        linarith
      exact hk (by linarith)
    · intro t hmem
      have heq : a * (-1 + t) + b * (-2 + 2 * t) + c * (1 + t) + d = 0 := by simpa using hmem
      have hk0 : -2 * k = 0 := by
        rw [ha, hb, hc, hd] at heq
        linarith
      exact hk (by linarith)

end

end awesome_exams.ma127.final.y2022_spring.p3
