module

public import awesome_exams.ma127.midterm.y2021_spring.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p2_1

@[expose] public section

/-!
# MA127 2021 春 期中 填空题 2-1

原题面：若 $\vec a,\vec b,\vec c$ 为单位向量且
$\vec a+\vec b+\vec c=\vec 0$，则
$\vec a\cdot\vec b+\vec b\cdot\vec c+\vec c\cdot\vec a=\underline{\quad}$。

答案：$-\dfrac32$。由 $\vec a+\vec b+\vec c=\vec 0$ 得
$|\vec a+\vec b+\vec c|^2=0$，展开
$$|\vec a|^2+|\vec b|^2+|\vec c|^2
  +2(\vec a\cdot\vec b+\vec b\cdot\vec c+\vec c\cdot\vec a)=0,$$
代入 $|\vec a|=|\vec b|=|\vec c|=1$ 即得三项点积和为 $-3/2$。

形式化约定：
- `dot3` 与 `IsUnitVec3` 见 `defs.lean`；
- 向量方程 $\vec a+\vec b+\vec c=0$ 逐分量写成
  `∀ i, a i + b i + c i = 0`；
- 命题断言三个点积之和等于 $-3/2$。
-/

/-- 第 2-1 题：三个单位向量之和为零时，两两内积之和为 $-\frac32$。 -/
abbrev p2_1_stmt : Prop :=
  ∀ a b c : Fin 3 → ℝ,
    IsUnitVec3 a →
    IsUnitVec3 b →
    IsUnitVec3 c →
    (∀ i : Fin 3, a i + b i + c i = 0) →
    dot3 a b + dot3 b c + dot3 c a = (-3 : ℝ) / 2

end

end awesome_exams.ma127.midterm.y2021_spring.p2_1
