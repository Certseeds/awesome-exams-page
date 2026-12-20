module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p1_1

@[expose] public section

/-!
# MA117 2018 秋 期末 判断题 1-1

原题面：If $f(2)>0$ and $f(4)<0$, then there exists a number $c$ between 2 and 4
such that $f(c)=0$.

答案：**错**。原陈述缺少连续性假设，介值定理不适用。反例：令 $f(4)=-1$，
而对所有 $x\ne4$ 取 $f(x)=1$。则 $f(2)=1>0$、$f(4)=-1<0$，但在 $(2,4)$
（事实上在 $[2,4]$）内不存在 $c$ 使 $f(c)=0$。

形式化约定：

- “$c$ between 2 and 4”写作 `2 < c ∧ c < 4`。由于题设给出 $f(2)>0$、$f(4)<0$，
  零点不可能落在端点，开区间与闭区间两种理解等价；
- 由于原陈述为假，命题取其否定：不存在“对任意实函数 $f$，$f(2)>0$ 且
  $f(4)<0$ 必有 $(2,4)$ 内零点”这一全称断言。
-/

/-- 第 1-1 题（判断为错）：全称断言“若 $f(2)>0$、$f(4)<0$，则存在
$c\in(2,4)$ 使 $f(c)=0$”的否定。 -/
abbrev p1_1_stmt : Prop :=
  ¬ (∀ f : ℝ → ℝ,
      f 2 > 0 → f 4 < 0 →
      ∃ c : ℝ, 2 < c ∧ c < 4 ∧ f c = 0)

end

end awesome_exams.ma117.final.y2018_fall.p1_1
