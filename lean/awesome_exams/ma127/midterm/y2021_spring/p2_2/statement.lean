module

public import awesome_exams.ma127.midterm.y2021_spring.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p2_2

@[expose] public section

/-!
# MA127 2021 春 期中 填空题 2-2

原题面：向量 $\vec c$ 垂直于 $\vec a=\langle1,2,1\rangle$ 与
$\vec b=\langle-1,1,1\rangle$，且
$\vec c\cdot\langle\vec i+2\vec j+\vec k\rangle=16$，求 $\vec c$。

答案：$(2,-4,6)$。由 $\vec c\perp\vec a,\vec b$ 得
$\vec c=k(\vec a\times\vec b)=k(1,-2,3)$；再与
$\langle1,-2,1\rangle$ 点积得 $8k=16$，故 $k=2$，
$\vec c=(2,-4,6)$。

形式化约定：
- 见 `defs.lean`：第三个向量按答案修正为 $\langle1,-2,1\rangle$
  （`vecD`）；原题面 $\langle1,2,1\rangle$ 与 $\vec a$ 相同，
  将使条件无解（原题笔误已在 `defs.lean` 注明）；
- 命题断言满足两垂直条件与点积条件的向量 $\vec c$ 只能是 `vecC`。
-/

/-- 第 2-2 题：同时垂直于 $\vec a=(1,2,1)$、$\vec b=(-1,1,1)$
且与 $(1,-2,1)$ 点积为 $16$ 的向量为 $\vec c=(2,-4,6)$。 -/
abbrev p2_2_stmt : Prop :=
  ∀ c : Fin 3 → ℝ,
    dot3 c vecA = 0 →
    dot3 c vecB = 0 →
    dot3 c vecD = 16 →
    c = vecC

end

end awesome_exams.ma127.midterm.y2021_spring.p2_2
