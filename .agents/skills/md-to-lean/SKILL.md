---
name: md-to-lean
description: 'Formalize and solve exam problems from Markdown into Lean 4 (Mathlib v4.36.0) under lean/awesome_exams/ in awesome-exams-page. Use when converting a single exam problem unit (one sub-problem for choice/fill-in-blank, or one whole problem for proof/calculation) from Markdown to Lean propositions via coordinated subagents (formalizer for defs/statement, isolated back-translator for equivalence check, prover for sorry-free solution, and import minimizer for per-problem lake shake cleanup), locking defs.lean and statement.lean during proving and verifying with lake build.'
argument-hint: '题面 markdown 路径、推进单元题号（选择/填空为单小题如 1-1，证明/计算为整大题如 2）、可选答案 markdown 路径'
user-invocable: true
disable-model-invocation: false
---

# Markdown To Lean 4 Formalization And Solving

将本仓库中的单个试卷题目（Markdown + LaTeX）形式化为 Lean 4 命题，经**隔离线程反向翻译校验一致**后锁定定义与命题，再完成**零 `sorry`** 的正式解答与编译验证。

## When to Use

- 将某份试卷中的**单个推进单元**从 Markdown 转写为 Lean 4 命题并给出形式化证明：
  - 选择题 / 填空题 / 判断题：单道小题（如 `1-1`）；
  - 证明题 / 计算题 / 解答题：整道大题（含其全部小问，如第 `1` 题的 `1-1`、`1-2`）。
- 为当前题目抽象题面对象（矩阵、函数、集合、线性映射等）到该题独立的描述性文件 `defs.lean`。
- 对已锁定命题推进 Lean 4 证明解答，并确保通过 `cd lean && lake build` 校验。

不适用：修改或校对题面/答案 Markdown 正文；生成或编辑 Jupyter Notebook（那是 `math-md-to-sympy-notebook` / `ipynb-mcp-edit`）。

## Expected Inputs

- 题面 Markdown 路径（如 `MA107-高等代数I/MA107-2025秋-期中.md`）。
- **明确的单元范围**：
  - 选择题 / 填空题 / 判断题：具体单道小题号（如 `1-1`）；
  - 证明题 / 计算题 / 解答题：具体大题号（如 `1` 或 `2`，整道大题含其小问一起推进）。
  - 若用户只给了整份试卷未指定题号，先列出题目目录并按上述粒度选定下一个未完成单元，或请用户确认本次推进哪一题；**不要**在一轮里同时推进整份试卷。
- 可选：对应答案 Markdown 路径（如 `MA107-高等代数I/MA107-2025秋-期中-答案.md`），仅用于确认计算题最终结论与证明思路参考，命题本身以题面为准。

## Core Principles

1. **按题型切分粒度（One Problem Unit Per Pass）**：
   - **选择题、填空题、判断题**等彼此独立的小题：按**单道小题**（`p1_1/`、`p1_2/`）一道一道推进；
   - **证明题、计算题、解答题**等小问之间常有依赖的大题：按**整个大题**（`p2/`）作为一个单元推进，让同一大题的多个小问共享定义并可直接引用前一小问已证结论；
   - 每次只对一个推进单元走完「形式化 -> 隔离反向校验 -> 锁命题 -> 证明解答 -> 精简导入 -> 编译验真」闭环，确保上下文完整且不膨胀。
2. **主代理协调 + 四阶段子代理分工（Coordinator + 4 Subagents）**：
   - **主代理（Coordinator）**：只负责拆题定界、核对路径与命名空间、派发并衔接各个子代理、主持反向翻译与原题面的比对门禁、核验锁定边界与最终验收；不直接包办形式化编写、证明推导或导包精简，保持主线程上下文干净。
   - **子代理 1（Formalizer：MD → `defs.lean` + `statement.lean`）**：负责读取单题题面片段（及可选答案），抽象描述性定义与命题陈述并通过 `lake build <base>.statement`。
   - **子代理 2（Isolated Back-Translator：只读隔离反向翻译）**：全新无共享上下文的只读子代理，**仅看** `defs.lean` 与 `statement.lean`（严禁输入原题面与答案），将其反向翻译回自然语言并排查形式化陷阱；由主代理与原题面逐项核对，未确认一致前严禁进入解答阶段。
   - **子代理 3（Prover：证明解答 `solution.lean`）**：在 `defs.lean` 与 `statement.lean` 锁定后启动，只负责推进 `<problem>/solution.lean` 写出零 `sorry` 证明并通过 `lake build <base>.solution`。
   - **子代理 4（Import Minimizer：按题精简导入）**：在单题证明通过后由主代理派发，专职精简本题 `defs.lean`、`statement.lean`、`solution.lean` 的 `import` 并跑通 `lake build` 与 `lake shake`（也可在确认无上下文膨胀时复派子代理 3，但不由主代理直接手工操作）。
3. **每题独立三层文件（描述性定义 / 命题陈述 / 证明解答）**：每个推进单元拥有各自独立的 `defs.lean`、`statement.lean`、`solution.lean`；抽象出的基本概念与题面给定对象（如给定矩阵的值、集合、函数）放入本题的 `defs.lean` 供引用，命题本身声明为 `Prop` 定义，与解答物理分离。
4. **解答期严格锁定**：反向翻译通过后，锁定本题的 `defs.lean` 与 `statement.lean`；解答阶段**只能推进 `solution.lean`**，禁止为了好证而修改定义或命题。
5. **零 `sorry` 底线**：禁止使用 `sorry`、`admit`、`axiom`、自定义公理或 `native_decide` 等跳过证明步骤的手段。
6. **开发完成后按题精简导入（Post-Proof Import Minimization，由子代理执行）**：开发与证明过程中可先用 `public import Mathlib` 快速推进；在单题证明通过后，由主代理派发子代理以当前题目为单元将整包 `Mathlib` 替换为精准的领域子模块（`solution.lean` 证明依赖用私有 `import`），并用 `lake shake` 验收零冗余导入。

## Directory And Module Layout

遵守仓库根目录 `AGENTS.md` 的 Lean 命名与环境红线（路径全小写 `snake_case`、课程目录用英文索引、不含中文或连字符、每个模块段必须以字母开头）：

```text
lean/awesome_exams/
├── awesome_exams.lean                    # 手动维护顶层 import（严禁 lake new / lake init）
└── <course>/                             # 小写英文课程索引，如 ma107、ma102a、cs109
    └── <midterm|final|quiz>/             # 考试类型：midterm / final / quiz
        └── <term>/                       # 字母开头小写 snake_case，如 y2025_fall、y2024_spring（同卷多套加 _2）
            ├── p1_1/                     # 【选择题/填空题/判断题】按单道小题拆目录
            │   ├── defs.lean             #   本题描述性定义（无额外抽象对象时可省略）
            │   ├── statement.lean        #   声明 `abbrev p1_1_stmt : Prop := ...`（零 sorry）
            │   └── solution.lean         #   证明 `theorem p1_1 : p1_1_stmt := by ...`
            └── p2/                       # 【证明题/计算题/解答题】按整个大题放一起（保留小问依赖）
                ├── defs.lean             #   本大题给定矩阵/函数/集合/概念定义（零证明、零 sorry）
                ├── statement.lean        #   声明本大题全部小问 `p2_1_stmt`、`p2_2_stmt`...（或无小问时 `p2_stmt`）
                └── solution.lean         #   依次证明 `p2_1`、`p2_2`...（后问可直接引用前问已证定理）
```

- **为何学期目录加 `y` 前缀（如 `y2025_fall`）**：Lean 4 词法不允许未加引号的模块段以数字开头（`import ...midterm.2025_fall...` 会报 `expected decimal number`），统一用 `y<year>_<spring|fall>` 可在所有 `import` 与 `lake build` 命令中直接书写。
- **每题独立 `defs.lean`**：不再整卷共用单个 `defs.lean`，每个单元自成一目录（`<problem>/`），避免跨题修改已锁定文件，也让单题上下文严格收口。
- **模块命名空间隔离（强制）**：每个推进单元的 `defs.lean`、`statement.lean`、`solution.lean` 必须统一包在与路径一致的命名空间 `namespace awesome_exams.<course>.<midterm|final|quiz>.<term>.<problem> ... end awesome_exams.<course>.<midterm|final|quiz>.<term>.<problem>` 中，避免 `p1_1`、`p1_1_stmt`、`matA`、`IsSubspace` 等名称暴露在根命名空间导致多套试卷汇聚到 `awesome_exams.lean` 时发生 `already been declared` 冲突。
- 新增模块后，在对应的聚合模块（如 `<term>.lean` / `<course>.lean` / `lean/awesome_exams.lean`）手动补齐 `public import`，确保 `lake build` 默认目标覆盖到新文件。

## Repository And Lean 4.36 Constraints

- 遵守根目录 `AGENTS.md` 的全部红线：
  - 所有 Lean/Lake 命令必须在 `lean/` 下执行（`cd lean && lake ...`），不要在仓库根生成 `.lake/`；非登录 shell 若 `lake` 不在 `PATH`，先执行 `export PATH="$HOME/.elan/bin:$PATH"`。
  - 禁止运行 `lake new`、`lake init`、`lake update`；禁止修改 `lean/lean-toolchain`（固定 `v4.36.0`）与 `lean/lakefile.toml`；禁止编辑 `README.md`。
- 对齐 `lean/lakefile.toml` 与 `lean/awesome_exams/basic.lean` 的模块写法：
  - 每个 Lean 文件使用 Lean 4.36 `module` 体系：`module`、`public import ...`，并加 `set_option linter.style.header false`（关闭 Mathlib 版权头 linter）。
  - 描述性文件与命题文件使用 `@[expose] public section`，确保下游 `solutions` 模块可以展开 `def` / `abbrev` 的定义体（否则 `module` 下普通 `public def` 对外部不透明）。
  - `autoImplicit = false` 与 `relaxedAutoImplicit = false` 均已开启，所有自由变量与参数（含单字母）必须显式声明类型；同时遵守 `weak.linter.mathlibStandardSet = true`，尽量保持零 linter 警告。

## Procedure

下文记 `<base>` 为 `awesome_exams.<course>.<midterm|final|quiz>.<term>.<problem>`（例如 `awesome_exams.ma107.midterm.y2025_fall.p1` 或 `awesome_exams.ma212.midterm.y2025_spring.p1_1`）。

> **主代理协调原则**：以下步骤中，第 2 步（提取 `defs.lean` + `statement.lean`）、第 3 步（隔离反向翻译）、第 4 步（编写 `solution.lean` 证明解答）与第 5 步（按题精简导入）**均必须派发独立子代理执行**；主代理只负责定界、传参、比对门禁、锁定核查与最终验收。

### 1. Scope A Single Problem Unit（主代理）

1. 按题型确定本次唯一的推进单元与目标目录 `<problem>/`：
   - 选择题 / 填空题 / 判断题 -> 单道小题（如 `p1_1`）；
   - 证明题 / 计算题 / 解答题 -> 整道大题（如 `p1`，包含其全部小问 `1-1`、`1-2`...）。
2. 提取该推进单元的题面片段（若为客观小题，连同所属大题公共题干一起提取）和可选的本题答案片段；不要把整卷其余题目与解答塞进上下文。

### 2. Formalize `defs.lean` & `statement.lean`（子代理 1：Formalizer）

主代理派发**子代理 1（带写文件与命令执行能力）**，仅传入本题题面片段、可选答案片段、目标目录 `<problem>/` 与命名空间 `<base>`，要求其完成以下工作：

1. **编写 `<problem>/defs.lean`（描述性文件）**：
   - 将本题抽象出的基本概念与题面给定对象（矩阵值、多项式、集合、函数、自定义谓词等）放入 `<problem>/defs.lean`（极简客观小题完全无抽象对象时可省略 `defs.lean`）；
   - 只放定义/记号/结构，不放证明，绝不写 `sorry`；
   - 开发期可先用 `public import Mathlib`（或少量领域模块），待第 5 步单题证完后再统一精简：

   ```lean
   module

   public import Mathlib

   set_option linter.style.header false

   namespace awesome_exams.ma107.midterm.y2025_fall.p1

   @[expose] public section

   /-- 第 1 题给定的系数矩阵 $A(a, b)$。 -/
   def matA (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
     !![1, 0, 1; -1, a, 1; 2, b, 1]

   /-- 第 1 题给定的右端列向量 $B$。 -/
   def vecB : Fin 3 → ℝ := ![1, 1, 0]

   end

   end awesome_exams.ma107.midterm.y2025_fall.p1
   ```

2. **编写 `<problem>/statement.lean`（命题文件）**：
   - 将题目表述写为返回 `Prop` 的 `abbrev`（天然无需 `sorry`）；若是包含多个小问的证明/计算大题，在同一个 `statement.lean` 中按小问顺序依次声明全部命题：

   ```lean
   module

   public import awesome_exams.ma107.midterm.y2025_fall.p1.defs

   set_option linter.style.header false

   namespace awesome_exams.ma107.midterm.y2025_fall.p1

   @[expose] public section

   /-- 第 1(i) 题命题：讨论参数 $a, b$ 取何值时方程组 $AX = B$ 有解。 -/
   abbrev p1_1_stmt : Prop :=
     ∀ a b : ℝ, (∃ x : Fin 3 → ℝ, Matrix.mulVec (matA a b) x = vecB) ↔ a + 2 * b ≠ 0

   /-- 第 1(ii) 题命题：在有解的情况下，给出方程组的唯一解。 -/
   abbrev p1_2_stmt : Prop :=
     ∀ a b : ℝ, a + 2 * b ≠ 0 → ...

   end

   end awesome_exams.ma107.midterm.y2025_fall.p1
   ```

   - 对于**计算题 / 讨论题 / 选择填空题**：把明确结论写进命题（如精确值、充要条件、完整解集、正确选项断言等），避免退化成平凡的 `∃ ans, ...`。
3. **编译类型检查**：运行 `export PATH="$HOME/.elan/bin:$PATH" && cd lean && lake build <base>.statement`，确认零错误、零 `sorry` 后回报主代理。

### 3. Isolated Back-Translation Equivalence Gate（子代理 2：只读隔离 + 主代理比对门禁）

**此步不可跳过，未通过前禁止派发第 4 步证明子代理。**

1. 主代理启动一个**全新、隔离上下文的只读子代理**（如 `invoke_subagent` 的 `research` 角色）。
2. **输入隔离原则**：只把 `<problem>/defs.lean`（若有）与 `<problem>/statement.lean` 的路径交给子代理 2，**严禁把原始 Markdown 题面、答案或任何主观解释传给它**，同时指示它禁止读取任何 Markdown 文件。
3. 要求子代理 2 仅依据 Lean 代码输出：
   - 完整、直白的自然语言数学题面反向翻译（包含全部小问、所有量词、变量数域/类型、前提条件、结论与逻辑方向）；
   - 形式化陷阱排查（如 `ℕ` 截断减法、实数除以 `0` 返回 `0`、无限维 `Module.finrank = 0` 塌缩、空集合/空类型导致前提恒假、边界开闭错误、过度强/弱假设、平凡成立的 `∃` 结论）。
4. **主代理执行门禁比对**：拿到子代理 2 的反向翻译后，由主代理将其与**原始 Markdown 题面**逐项核对（数域、维度、大题公共题干、逻辑方向 `→`/`↔`、量词顺序、边界与退化情形）。
5. **门禁判定**：
   - 若存在任何偏差或歧义：主代理把具体差异反馈给**子代理 1** 修改 `defs.lean` / `statement.lean` 并重新 `lake build <base>.statement`，然后**重新启动一个新的子代理 2** 做隔离反向翻译，直到完全一致；
   - 确认语义完全一致后，主代理显式记录“命题已校验一致并锁定”，进入第 4 步。

### 4. Lock `defs.lean` & `statement.lean`, Then Prove In `solution.lean`（子代理 3：Prover）

1. **锁定边界**：从这一步起，`<problem>/defs.lean` 与 `<problem>/statement.lean` **严格只读锁定**。
2. 主代理派发**子代理 3（带写文件与命令执行能力）**，只授权其创建与修改 `<problem>/solution.lean`，明确告知已锁定文件路径与 `<base>`：

   ```lean
   module

   public import awesome_exams.ma107.midterm.y2025_fall.p1.statement

   set_option linter.style.header false

   namespace awesome_exams.ma107.midterm.y2025_fall.p1

   public section

   theorem p1_1 : p1_1_stmt := by
     ...

   theorem p1_2 : p1_2_stmt := by
     ...

   end

   end awesome_exams.ma107.midterm.y2025_fall.p1
   ```

3. 证明约束（由子代理 3 遵守，主代理复核）：
   - 多小问大题按序证明，后一小问可直接引用前一小问已证定理；复杂证明可拆分为 `private lemma`；
   - **禁止**引入 `sorry`、`admit`、`axiom`、自定义公理或用 `native_decide` 替代数学证明；
   - 子代理 3 完成后需运行 `cd lean && lake build <base>.solution` 确认零错误、零 sorry 警告；
   - 若证明中发现已锁定命题本身有数学错误或不可证的建模缺陷，**严禁子代理 3 悄悄修改 `defs.lean` / `statement.lean`**：必须立即暂停并回报主代理，由主代理向用户说明后退回第 2–3 步（子代理 1 修改 → 新子代理 2 隔离反向翻译校验）重新锁定。

### 5. Minimize Per-Problem Imports After Proof Passes（子代理 4：Import Minimizer）

当 `<problem>/solution.lean` 已经零 `sorry` 通过 `lake build <base>.solution` 后，主代理派发**子代理 4（带写文件与命令执行能力）**以当前题目为单元精简 `defs.lean`、`statement.lean`、`solution.lean` 的导入（**本步仅允许修改 `import` 行及挂载聚合模块，严禁改动任何已锁定的定义体、命题签名与定理证明体**）：

1. **先替换整包 `Mathlib` 为精准领域模块**（不要直接对写着 `import Mathlib` 的文件跑 `lake shake`，否则全库全局 tactic/norm_num 扩展会带出几十条无关噪音导入）：
   - `defs.lean` / `statement.lean`：只对签名与公开定义体出现的模块使用 `public import`（如 `Mathlib.Algebra.Field.Defs`、`Mathlib.LinearAlgebra.FiniteDimensional.Defs`）；仅当前文件解析用的语法糖（如 `Mathlib.Tactic.TypeStar`）用私有 `import`。
   - `solution.lean`：只写 `public import <base>.statement`；证明体用到的引理与 tactic（如 `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas`、`Mathlib.Tactic.Ring` 等）**全部使用私有 `import`**（不加 `public`），避免向聚合模块传递证明依赖。
   - 不确定某条常量所在模块时，可临时 `import Mathlib.Tactic.MinImports` 配合 `#min_imports in` 查询（查完删除）。
2. **注册聚合模块并先编译刷新 `.olean`**：将 `<base>.solution` 挂入对应的聚合模块（`<term>.lean` / `<course>.lean` / `lean/awesome_exams.lean`），运行：

   ```bash
   export PATH="$HOME/.elan/bin:$PATH"
   cd lean && lake build <base>.solution
   cd lean && lake build
   ```

3. **用 `lake shake` 清理冗余传递导入**：

   ```bash
   export PATH="$HOME/.elan/bin:$PATH"
   cd lean && lake shake <base>.solution
   ```

   按 `lake shake` 建议删掉多余导入（或确认干净后用 `--fix`），再重跑 `cd lean && lake build <base>.solution`、`cd lean && lake build` 与 `cd lean && lake shake <base>.solution`，直至零错误、零警告、零多余导入建议。

### 6. Final Verification And Delivery（主代理）

主代理做最终闭环验收，严格核对以下五项：

1. **编译与精简验收**：`cd lean && lake build <base>.solution`、`cd lean && lake build` 与 `cd lean && lake shake <base>.solution` 均退出码 `0`，无报错、无 `declaration uses 'sorry'` 警告；三份文件不含整包 `import Mathlib`。
2. **零作弊检查**：`<problem>/defs.lean`、`statement.lean`、`solution.lean` 均不含 `sorry` / `admit` / `axiom` / `native_decide`。
3. **公理检查**：通过 `lake env lean --stdin` 临时运行 `#print axioms <base>.<theorem>`，确认所有定理仅依赖标准公理（`propext`、`Classical.choice`、`Quot.sound`）。
4. **锁定核对**：确认 `defs.lean` 与 `statement.lean` 除第 5 步纯 `import` 行精简外，定义体与命题签名在反向翻译门禁通过后未被改动。
5. 若当前题目因数学难点暂时无法在零 `sorry` 下证完，主代理如实向用户汇报卡点、已完成引理与尝试路径，**绝不以带 `sorry` 的代码作为完成交付**。

## Completion Checklist

- 本次仅推进单个合规单元（选择/填空/判断为单道小题，证明/计算/解答为整道大题），未混入无关题目。
- 严格采用「主代理协调 + 四阶段子代理分工」：子代理 1 负责 `defs.lean`/`statement.lean` 形式化，子代理 2 负责无原题上下文的隔离反向翻译，子代理 3 负责 `solution.lean` 证明解答，子代理 4 负责按题精简导入；主代理只负责定界、门禁核对与最终验收。
- 路径符合 `awesome_exams/<course>/<midterm|final|quiz>/<term>/<problem>/{defs,statement,solution}.lean`（全小写 `snake_case`，学期带字母前缀如 `y2025_fall`），且三份文件均包在对应的 `namespace awesome_exams.<course>.<midterm|final|quiz>.<term>.<problem>` 内。
- 题面抽象出的基本概念已放入本题独立的 `defs.lean`（描述性文件），`statement.lean` 以 `abbrev ..._stmt : Prop` 声明并通过 `lake build` 类型检查。
- 已在反向翻译比对一致后锁定 `defs.lean` 与 `statement.lean`，解答阶段仅推进了 `solution.lean`。
- 全部文件零 `sorry`、零 `admit`、零自定义 `axiom`、零 `native_decide`，`#print axioms` 仅依赖标准公理。
- 单题证明通过后已完成按题 `import` 精简（无整包 `import Mathlib`，`solution.lean` 证明依赖用私有 `import`，精简仅改 `import` 行），且 `lake build <base>.solution`、`lake build` 与 `lake shake <base>.solution` 全部零错误零建议通过。
- 未修改 `README.md`、`lean-toolchain`、`lakefile.toml` 或在仓库根生成 `.lake/`。

## Example Requests

- 把 `MA212-概率论与数理统计/midterm/MA212-2025春-期中.md` 的选择题 `1-1` 形式化到 Lean 并完成解答（目录 `ma212/midterm/y2025_spring/p1_1/`）。
- 把 `MA107-高等代数I/MA107-2025秋-期中.md` 的第 `1` 大题（含 `(i)`、`(ii)` 两小问）整体放入 `ma107/midterm/y2025_fall/p1/`，走隔离反向翻译确认后锁命题并写出无 `sorry` 解答。
- 把 `MA102a-数学分析II/midterm/MA102a-2025春-期中.md` 的第 `7` 题证明大题建立 `defs.lean`、`statement.lean`，校验一致后完成 `solution.lean`。
