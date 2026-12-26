module

public import awesome_exams.ma102a.midterm.y2023_spring.p8.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2023_spring_2.p8

@[expose] public section

/-!
# MA102a 2023 春 期中（2023.04.16 原稿）第 八（8-1、8-2、8-3） 题

本单元对应 `MA102a-数学分析II/midterm/MA102a-2023春-期中-2.md`（标注 2023.04.16 的原稿卷），
与 `y2023_spring`（2023 春回忆版）对应同一套试卷中的同一试题，数学内容完全等价
（仅文字措辞“在/于”、`\mathbf{g}` 加粗等排版差异；3-2 原稿显式写 `∀ x ∈ [a,b]`，
已被 `y2023_spring.p3` 建模的正性前提 `∀ x ∈ Set.Icc a b, 0 < f x` 等价覆盖；
第七题 `-2` 写 `x²+y² ≠ 0, f(0,0)=0` 亦与分段条件 `(x,y) ≠ (0,0)` 等价）。
故命题直接引用 `y2023_spring.p8` 中的对应命题。
-/

abbrev p8_1_stmt : Prop := awesome_exams.ma102a.midterm.y2023_spring.p8.p8_1_stmt

abbrev p8_2_stmt : Prop := awesome_exams.ma102a.midterm.y2023_spring.p8.p8_2_stmt

abbrev p8_3_stmt : Prop := awesome_exams.ma102a.midterm.y2023_spring.p8.p8_3_stmt

abbrev p8_stmt : Prop := awesome_exams.ma102a.midterm.y2023_spring.p8.p8_stmt

end

end awesome_exams.ma102a.midterm.y2023_spring_2.p8
