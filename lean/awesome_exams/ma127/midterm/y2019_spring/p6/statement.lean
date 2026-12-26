module

public import awesome_exams.ma127.midterm.y2019_spring.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p6

@[expose] public section

/-!
# MA127 2019 春 期中 第六题（平面方程）

原题面：求过点 $(2,-1,-1)$、$(1,0,-1)$ 且垂直于平面
$2x+3y-5z+6=0$ 的平面方程。

答案：$x+y+z=0$。
$\overrightarrow{PQ}=(-1,1,0)$，已知平面法向量 $n_0=(2,3,-5)$，
所求法向量可取 $\overrightarrow{PQ}\times n_0=(-5,-5,-5)$，
约去 $-5$ 得 $n=(1,1,1)$；平面为
$(x-2)+(y+1)+(z+1)=0$，即 $x+y+z=0$。

形式化约定：
- 点、法向量与平面点集见 `defs.lean`；
- 命题断言：$P,Q$ 落在平面 `plane6` 上，法向量 $n$ 与 $n_0$ 正交，
  $n$ 与 $\overrightarrow{PQ}$ 正交，且过 $P$ 以 $n$ 为法向量的平面
  恰为 `plane6`（即方程 $x+y+z=0$）。
-/

/-- 第 6 题：所求平面为 $x+y+z=0$，它过 $P,Q$ 且垂直于
$2x+3y-5z+6=0$。 -/
abbrev p6_stmt : Prop :=
  pointP6 ∈ plane6 ∧
    pointQ6 ∈ plane6 ∧
    dot3 normal6 (fun i : Fin 3 => pointQ6 i - pointP6 i) = 0 ∧
    dot3 normal6 normalGiven6 = 0 ∧
    (∀ X : Fin 3 → ℝ,
      dot3 (fun i : Fin 3 => X i - pointP6 i) normal6 = 0 ↔ X ∈ plane6)

end

end awesome_exams.ma127.midterm.y2019_spring.p6
