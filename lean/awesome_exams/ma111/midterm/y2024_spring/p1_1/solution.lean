module

public import awesome_exams.ma111.midterm.y2024_spring.p1_1.statement

import Mathlib.LinearAlgebra.Dimension.Constructions

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2024_spring.p1_1

universe u

public section

/-- 2024 春 高等代数 II 期中 一 1-1：对任意域 `K`，关系
`rel K`（即 $(V, W) \sim (V', W') \iff V \oplus W' \cong V' \oplus W$）
是 `S K × S K` 上的等价关系。 -/
theorem p1_1 : p1_1_stmt.{u} := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro p
    exact ⟨LinearEquiv.refl K (sum K p.1 p.2).carrier⟩
  · intro p q h
    rcases h with ⟨e⟩
    exact ⟨e.symm⟩
  · intro p q r hpq hqr
    rcases hpq with ⟨e1⟩
    rcases hqr with ⟨e2⟩
    -- 由 `e1`、`e2` 得到两个维数等式。
    have h1 : Module.finrank K (sum K p.1 q.2).carrier =
        Module.finrank K (sum K q.1 p.2).carrier := e1.finrank_eq
    have h2 : Module.finrank K (sum K q.1 r.2).carrier =
        Module.finrank K (sum K r.1 q.2).carrier := e2.finrank_eq
    -- 把 `sum` 的载体化为乘积，再用 `finrank_prod` 展开成有限维数之和。
    change Module.finrank K (p.1.carrier × q.2.carrier) =
      Module.finrank K (q.1.carrier × p.2.carrier) at h1
    change Module.finrank K (q.1.carrier × r.2.carrier) =
      Module.finrank K (r.1.carrier × q.2.carrier) at h2
    simp only [Module.finrank_prod] at h1 h2
    -- 线性消去中间空间的维数，得到 `V ⊕ W'' ≅ V'' ⊕ W` 所需的维数等式。
    have h3 : Module.finrank K (sum K p.1 r.2).carrier =
        Module.finrank K (sum K r.1 p.2).carrier := by
      change Module.finrank K (p.1.carrier × r.2.carrier) =
        Module.finrank K (r.1.carrier × p.2.carrier)
      simp only [Module.finrank_prod]
      omega
    exact ⟨LinearEquiv.ofFinrankEq _ _ h3⟩

end

end awesome_exams.ma111.midterm.y2024_spring.p1_1
