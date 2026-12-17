module

public import awesome_exams.ma111.final.y2024_spring.p7.statement

import Mathlib.Algebra.Lie.AdjointAction.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.final.y2024_spring.p7

@[expose] public section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- 第 7-1 题：对任意 `x ∈ g = End(M)`，`ad x : y ↦ x * y - y * x` 是线性的，
即存在线性映射 `L : g →ₗ[K] g` 使 `L y = x * y - y * x` 对所有 `y` 成立。 -/
theorem p7_1 : p7_1_stmt := by
  intro K _ M _ _ _ x
  refine ⟨ad (K := K) (M := M) x, ?_⟩
  intro y
  change (LieAlgebra.ad K (Module.End K M) x) y = x * y - y * x
  rw [LieAlgebra.ad_apply, Ring.lie_def]

/-- 第 7-2 题：对任意 `x` 及其 Jordan–Chevalley 分解 `x = s + n`，`ad s` 在
`End(g)` 中 semisimple。 -/
theorem p7_2 : p7_2_stmt := by
  intro K _ M _ _ _ _ x s n h
  rcases h with ⟨hx, hs, hn, hc⟩
  exact (by
    simpa [ad] using
      (LieAlgebra.ad_isSemisimple_of_isSemisimple (K := K) (V := M) (a := s) hs) :
        Module.End.IsSemisimple (ad s))

/-- 第 7-3 题：对任意 `x` 及其 Jordan–Chevalley 分解 `x = s + n`，`ad n` 在
`End(g)` 中 nilpotent。 -/
theorem p7_3 : p7_3_stmt := by
  intro K _ M _ _ _ _ x s n h
  rcases h with ⟨hx, hs, hn, hc⟩
  exact (by
    simpa [ad] using
      (LieAlgebra.ad_nilpotent_of_nilpotent (R := K) (A := Module.End K M) (a := n) hn) :
        IsNilpotent (ad n))

/-- 第 7-4 题：对任意 `x` 及其 Jordan–Chevalley 分解 `x = s + n`，`ad s` 与 `ad n`
交换。 -/
theorem p7_4 : p7_4_stmt := by
  intro K _ M _ _ _ _ x s n h
  rcases h with ⟨hx, hs, hn, hc⟩
  exact (by
    simpa [ad] using
      (LieAlgebra.commute_ad_of_commute (R := K) (A := Module.End K M) (a := s) (b := n) hc) :
        Commute (ad s) (ad n))

/-- 第 7 题整题：`7-1` 至 `7-4` 的合取。 -/
theorem p7 : p7_stmt := ⟨p7_1, p7_2, p7_3, p7_4⟩

end

end awesome_exams.ma111.final.y2024_spring.p7
