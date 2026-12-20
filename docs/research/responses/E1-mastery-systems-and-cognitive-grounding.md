# E1. Mastery systems and cognitive grounding

**Draft empirical dossier · repository baseline [`37d6f87`][baseline].**
Prepared for M1 revision and M2 design. The evidence covers published curriculum
and platform design, experimental findings, and cognitive models. The final
table draws design implications from those sources and the current [M1][m1].
The [charter](../charter.md) sets the research objective.

## 1. Math Academy

**Prerequisites and encompassing.** A prerequisite represents background needed
to learn a topic. An encompassing records practice of a component skill while
solving a more advanced problem. Skycak describes assigning weights for the
average fraction of the prerequisite topic exercised by the later problems.
Fractional Implicit Repetition uses these weights for review credit, with
discounting for timing and adjustments for performance. Adding two-digit
numbers, for example, also exercises single-digit addition. Background needed
to understand a lesson can receive little or no such practice. Treat readiness
and implicit review as distinct observations. [Platform explanation][ma-ai] ·
[Skycak on graph construction][ma-graph]

**Granularity and scaffolding.** Skycak describes handcrafting topic boundaries
and revising them using teaching experience. A topic typically has three or four
knowledge points. Within a lesson, a basic case leads to harder variants,
each with a worked example and similar practice before advancing. Curriculum
designer Alex Smith describes using student performance and teacher judgment
to diagnose oversized steps. His example separates one iteration of Euler's
method from repeated iterations so the first can be mastered before the second.
This supplies an observed reason to split a topic, while progressively harder
variants can also be taught inside one topic. The sources give design examples
and judgment calls. [Graph construction][ma-graph] · [Worked examples and practice][ma-lesson] ·
[Smith, 07:26–08:52][ma-split]

**Automaticity.** In *The Math Academy Way*, Skycak motivates fine scaffolding
by the risk of exceeding limited working-memory capacity. Familiar material
can be treated as larger chunks, and automatic constituent skills leave more
capacity for coordination and higher-level reasoning. This is the platform's
instructional rationale for prerequisite mastery and gradually withdrawing
supports. [Minimizing Cognitive Load][ma-load] · [Developing Automaticity][ma-auto]

### Published topics

Quoted labels are exact syllabus titles. Topic numbers locate the examples and
additional entries described in each row.

| Course and area | What the syllabus separates |
| --- | --- |
| Grade 4, addition and subtraction | “Adding Two-Digit Whole Numbers” (3.5.1) is followed by tasks with wider operands or more addends. Subtraction is also split by operand widths (3.6), with “Equivalent Place Value Representations and Borrowing” (2.3.9) listed under place value. [4th Grade Math][ma4] |
| Grades 4–5, multiplication and estimation | Grade 4 separates the power-of-ten pattern, products with trailing zeros, and estimation (4.8), and lists two-digit by two-digit products with area models and place-value strategies separately (4.9.5–6). Grade 5 lists “Two-Digit by Two-Digit Multiplication” (2.3.5) and larger operand sizes. [4th Grade Math][ma4] · [5th Grade Math][ma5] |
| Grades 4–5, division | Grade 4 separates area-model division, partial quotients, and cases with remainders (5.10–11). Grade 5 lists “Dividing by Two-Digit Numbers by Connecting Multiplication and Division” (2.4.7) and a separate remainder case (2.4.8). [4th Grade Math][ma4] · [5th Grade Math][ma5] |
| Grade 4, fractions and decimals | The two conversion directions between improper fractions and mixed numbers have different entries (6.13.5–6). “Converting Fractions to Decimals” (6.19.4) has a separately listed inverse (6.19.6). “Comparing Fractions Using One-Half Benchmarks” (6.15.3) and “Comparing Fractions Using Common Denominators” (6.15.5) teach different methods for comparison. [4th Grade Math][ma4] |
| Grades 4–5, fraction addition | Grade 4 lists like-denominator addition with models and then symbolic addition (6.16.1–2). Grade 5 lists “Adding Fractions With Unlike Denominators” (3.6.4), with distinct entries for model-based practice, estimation, and word problems (3.6). [4th Grade Math][ma4] · [5th Grade Math][ma5] |
| Prealgebra, equations | “Solving Linear Equations by Trial and Error” (5.17.1), “Solving One-Step Addition and Subtraction Equations” (5.17.2), and “Solving Linear Equations Using Cross-Multiplication” (5.18.6) are separate. The course also separates collecting like terms, distributing, and factoring linear expressions (4.16). These are candidate moves for an equation-solving repertoire. [Prealgebra][mapre] |
| Mathematical Foundations I, factoring | “Factoring Perfect Square Trinomials” (11.38.3), “Factoring Differences of Squares” (11.38.5), “Factoring Trinomials” (11.38.6), and “Factoring Trinomials Using Common Factors” (11.38.7) give examples of shape-specific, broader, and combined techniques. [Mathematical Foundations I][mamfi] |

**What the public material establishes.** The course pages give topic titles,
groupings and outcomes. The platform explanation also publishes a small
explicit prerequisite diagram. Symbolic unlike-denominator addition has
two predecessors in that diagram, its model-based version and symbolic
addition of a fraction and a whole number. Both depend on the model-based
version of adding a fraction and a whole number. I found this example and
graph visualizations, with no complete list of internal edges, weights,
or item-level selection rules in the cited public material. The syllabus
establishes that benchmarks and common denominators are both taught. It
leaves open whether benchmark mastery gates any later topic and which
method learners choose on unprompted tasks. [Platform explanation][ma-ai] ·
[4th Grade Math][ma4] · [5th Grade Math][ma5]

## 2. Peer mastery systems and numeracy curricula

**Knowledge Space Theory (KST).** Doignon and Falmagne model a state as
a feasible set of mastered problem types. In a surmise system each item
has a family of clauses, each including the item itself. A state containing
that item contains every member of at least one clause. The authors' example
uses clauses `{a, d}` and `{b, c, d}` for `d`. The background can be
`a` **or** both `b` **and** `c`. A skill DAG with one conjunction of
compulsory predecessors per node can already allow many learning orders.
The extra distinction is alternative sufficient backgrounds for the same
item. Clauses represent feasible mastery combinations, so identifying a
clause with a specific solution strategy requires evidence about the items
and how the learner solves them. [Doignon and Falmagne, §5][kst] ·
[Falmagne and Doignon, §1.1.8][kst-book] ·
[Repository modeling boundary](../results/modeling-boundaries.md#3-compulsory-prerequisite-dags-cannot-represent-disjunctive-preparations-directly)

**ALEKS.** The theoretical item is a problem type with multiple possible
question instances. ALEKS presents course topics within pie slices such as
decimals, with the mastered portion marked and topics available to work
on listed by slice. For current state $K$, the *outer fringe* is the set
of unmastered items $q$ for which $K \cup \{q\}$ is a feasible state.
These items supply the ready-to-learn choices. This is a frontier of the
whole state. The published account describes a model of what a learner can
solve and learn next. It leaves the learner's execution route open.
[Mathematical compendium, §§8.1 and 8.3][aleks-comp] · [ALEKS Pie][aleks-pie] ·
[Cosyn et al., Appendix A][aleks-data]

**Singapore primary mathematics.** The Ministry of Education's Primary One
syllabus includes addition and subtraction algorithms and separately specifies
mental calculation within 20, combining a two-digit number with ones without
regrouping, and combining it with tens. The Primary Five Foundation syllabus
lists algorithms for the four operations without a calculator, alongside bounded
mental calculation, including multiplication and division within the tables.
These are explicit curriculum objectives, with different coverage and
performance expectations for general and mental methods.
[Primary One, p. 31][sg1] · [Primary Five Foundation, p. 45][sg5]

## 3. Cognitive science evidence

### A. Heuristics and strategy repertoires

- **Overlapping waves.** Siegler's account allows several strategies to
  coexist, with their frequency and quality of use changing over time.
  In a longitudinal study of children's multiplication, Lemaire and Siegler
  distinguished repertoire, frequency, execution speed and accuracy, and
  choice among strategies. A learner who can execute a method may still
  choose another on a given problem. [Siegler (2000)][waves] ·
  [Lemaire and Siegler (1995)][four]
- **ACT-R mechanisms.** Declarative chunks encode facts and instructions.
  Procedural productions match conditions in module buffers and request
  actions or change state. When several productions match, utility and
  noise influence which one fires. In the 2004 account, utility weighs
  estimated success against expected cost and changes with experience.
  Production compilation can combine
  suitable successive productions and incorporate a formerly retrieved
  fact in a rule. Some perceptual or motor dependencies prevent such
  fusion. This is a cognitive model of context-sensitive selection and
  practice effects. Individual mathematical moves can have deterministic
  effects within such a model. [Anderson et al. (2004), pp. 1037–47][actr]
- **Impasse and algebra evidence.** VanLehn's protocol analysis across two
  puzzles and a college physics task found many rule acquisitions at
  impasses and clear cases without an observable impasse. In a randomized
  study of 70 seventh graders, comparing alternative equation solutions
  yielded greater gains in procedural knowledge and flexibility than
  studying the same solutions separately, with comparable conceptual gains.
  [VanLehn][vanlehn] · [Rittle-Johnson and Star (2007)][algebra]

### B. Coverage, shortcuts, and choice cost

- **A shortcut can be available yet seldom selected.** In a study of 195
  second- through fourth-grade pupils, spontaneous use of compensation for
  near-round numbers and indirect addition for small differences was rare.
  In a task asking for multiple methods, older and higher-achieving pupils
  showed evidence of having acquired the shortcuts. The task cue changed
  what the investigators could observe about the repertoire.
  [Torbeyns et al. (2009)][shortcuts]
- **Choice has both benefits and costs.** In multidigit multiplication,
  adults chose among mental calculation, pencil and paper, and calculator.
  Speed and accuracy of a method on a problem were the strongest predictors
  of choice, with an additional contribution from problem features.
  Performance benefited from having a choice. In separate experiments on
  estimating two-digit products, switching rounding strategies between
  consecutive problems incurred a performance cost. These studies measure
  task-specific outcomes and switching. They supply no fixed charge per
  strategy or cue check. [Siegler and Lemaire (1997)][choice] ·
  [Lemaire and Lecacheur (2010)][switch]
- **Interference depends on cues.** ACT-R distinguishes competition among
  applicable productions from declarative retrieval. Anderson and Reder
  measured a fan effect in associative recognition. More facts sharing a
  cue can slow retrieval, and the pattern depends on which cues are used.
  This motivates tracking confusable cues when comparing a small repertoire
  with a large lookup table. A Pareto comparison over coverage, accuracy,
  time, selection and retention costs is a design input. These studies
  leave repertoire size and the shape of any repertoire cost open.
  [Anderson et al. (2004)][actr] ·
  [Anderson and Reder (1999)][fan]
- **Readiness depends on the task.** A half-benchmark shortcut can settle
  comparisons when the fractions fall on opposite sides of one-half. A
  common-denominator route also covers pairs on the same side. A task
  requiring benchmark reasoning has a different success criterion.
  Treat coverage, cue recognition, speed
  improvements and any proposed readiness threshold as distinct. The
  published curriculum and experiments support making these distinctions.
  They leave compulsory downstream use of a particular shortcut to be
  established for the particular task. [4th Grade Math][ma4] ·
  [Torbeyns et al. (2009)][shortcuts] · [Siegler and Lemaire (1997)][choice]

### C. Working memory, paper, and automaticity

- **Element interactivity depends on the learner and the task.** In Cognitive
  Load Theory (CLT), elements that need to be processed together contribute
  to working-memory demand. A schema can group interacting elements into
  one functional unit. With practice an automated schema can be triggered
  with very little or, in the theory's account, no draw on working-memory
  resources for that component. This addresses resource demand at a
  particular level. An enclosing task can still require cue integration,
  selection, coordination and checking. [Sweller et al. (2019)][clt] ·
  [Paas and van Merriënboer (2020)][clt-methods] · [Anderson et al. (2004)][actr]
- **Paper changes both storage and the routine.** In two arithmetic
  experiments, Cary and Carlson found that paper and pencil led more
  participants to develop routines aligned with the task's conceptual
  structure and delayed settling on a stable routine. A follow-up study
  found that participants recorded most intermediate results and recorded
  fewer when note-taking took more effort. Consistent positions and goal
  structure reduced the need for explicit labels. Written values reduce
  the need for continuous rehearsal and provide a record to consult.
  Writing, locating, reading and aligning the record with the current
  goal can still take effort. The arithmetic studies directly manipulated
  note-taking effort and arrangement. [Cary and Carlson (1999)][paper1] ·
  [Cary and Carlson (2001)][paper2] · [Risko and Gilbert (2016)][offload]
- **Residual work needs its own accounting.** An automatic routine may
  remove an explicit retrieval or combine steps. Cue matching, any
  remaining retrieval, perceptual encoding, motor output, or a separate
  monitoring step can still contribute to elapsed time or task demand
  when required. These sources support distinguishing the routine's
  internal demand from the caller's coordination and from external access.
  They give no general estimate of residual load per mastered task.
  [Anderson et al. (2004), pp. 1045–47 and 1051–52][actr] ·
  [Sweller et al. (2019)][clt] · [Cary and Carlson (2001)][paper2]

## 4. Empirical diagnosis of M1 and open inputs for Astra 6.3

| Current M1 at `37d6f87` | Evidence to account for | Open input for M1/M2 |
| --- | --- | --- |
| **§2.** Enumerates alternative deterministic programs, including guarded methods. Each expansion fixes one production per operation across its occurrences. The trace is independent of mastery. | Several strategies can coexist. Problem features, competence, and previous choices can affect which is used. [Lemaire and Siegler (1995)][four] · [Lemaire and Lecacheur (2010)][switch] | State which cues, intermediate states, and mastered methods can affect selection at an invocation. Keep a move's applicability and mathematical effect distinct from the process that chooses it. |
| **§§2–3, 8.** Recognition is executable work. Full target coverage is credited to a fixed method that succeeds on the whole profile. A dispatcher would have to be specified and paid for. | Benchmarks and common-denominator comparison coexist in the curriculum. Free choice can improve performance even where switching has a cost. [4th Grade Math][ma4] · [Siegler and Lemaire (1997)][choice] · [Lemaire and Lecacheur (2010)][switch] | Specify target cases, successful coverage, recognition and failed attempts, switching, and any execution differences by method or tool. Treat frequency, interference and learning or retention costs as inputs if used. |
| **§8.** Leaves readiness and coverage across complementary methods for review. | KST represents multiple sufficient backgrounds. Math Academy distinguishes prerequisite readiness and implicit review. [Doignon and Falmagne, §5][kst] · [Platform explanation][ma-ai] | State the preparation alternatives a frontier must preserve. Distinguish compulsory mastery, help available via one route, and credit from practicing a component. |
| **§2.** Peak load sums declared live holdings across invocation frames, including suspended callers. Input and written output are externally accessible and certain access operations are free wiring. | Paper reduces internal retention demands and introduces external actions and indexing. The same problem can invite a different routine with paper. [Cary and Carlson (1999)][paper1] · [Cary and Carlson (2001)][paper2] · [Risko and Gilbert (2016)][offload] | Specify which values must be held simultaneously, which can be written, and the cost of writing, locating and reading them. Assess mental and written performance under explicit tool conditions. |
| **§§3, 8.** Mastery masks the rooted subtree's internal effort, guard and holdings. Caller events and caller holdings remain charged. | Chunking and compilation can reduce internal demand. Selection and execution can retain costs even after some components become routine. [Sweller et al. (2019)][clt] · [Anderson et al. (2004)][actr] | Define the effort quantity in which an automatic component can count as zero. Account separately for any remaining recognition, execution, monitoring, and coordination required by each task. |

## 5. Sources

### Curricula and mastery systems

- Math Academy. [How Our AI Works][ma-ai] and [How It Works][ma-lesson].
- Skycak, J. [How Math Academy Creates its Knowledge Graph][ma-graph].
  Math Academy podcast, [Knowledge Graph Engineering][ma-split].
- Skycak, J., advised by J. Roberts. *The Math Academy Way*, working draft.
  [Minimizing Cognitive Load][ma-load] and [Developing Automaticity][ma-auto].
- Math Academy course syllabi. [4th Grade Math][ma4], [5th Grade Math][ma5],
  [Prealgebra][mapre], and [Mathematical Foundations I][mamfi].
- Doignon, J.-P., and J.-C. Falmagne. [Knowledge Spaces and Learning Spaces][kst].
  Falmagne, J.-C., and J.-P. Doignon (2011). [Learning Spaces, §1.1.8][kst-book].
- Doignon, J.-P., J.-C. Falmagne, and E. Cosyn (2013).
  [Learning Spaces: A Mathematical Compendium][aleks-comp].
  Cosyn, E., H. Uzun, C. Doble, and J. Matayoshi (2021).
  [A Practical Perspective on Knowledge Space Theory: ALEKS and Its Data][aleks-data].
  ALEKS. [Take a Tour — Pie Chart][aleks-pie].
- Singapore Ministry of Education. *2021 Primary Mathematics Syllabus*, October 2025 update.
  [Primary One][sg1] and [Primary Five Foundation][sg5].

### Cognitive science

- Siegler, R. S. (2000). [The Rebirth of Children's Learning][waves].
  Lemaire, P., and R. S. Siegler (1995). [Four Aspects of Strategic Change][four].
- Anderson, J. R., et al. (2004). [An Integrated Theory of the Mind][actr].
  Anderson, J. R., and L. M. Reder (1999). [The Fan Effect: New Results and New Theories][fan].
- VanLehn, K. [Learning Events in the Acquisition of Three Skills][vanlehn].
  Rittle-Johnson, B., and J. R. Star (2007). [Does Comparing Solution Methods Facilitate Conceptual and Procedural Knowledge?][algebra]
- Torbeyns, J., B. De Smedt, P. Ghesquière, and L. Verschaffel (2009).
  [Acquisition and Use of Shortcut Strategies by Traditionally Schooled Children][shortcuts].
- Siegler, R. S., and P. Lemaire (1997). [Older and Younger Adults' Strategy Choices in Multiplication][choice].
  Lemaire, P., and M. Lecacheur (2010). [Strategy Switch Costs in Arithmetic Problem Solving][switch].
- Sweller, J., J. J. G. van Merriënboer, and F. Paas (2019).
  [Cognitive Architecture and Instructional Design: 20 Years Later][clt].
  Paas, F., and J. J. G. van Merriënboer (2020). [Cognitive-Load Theory][clt-methods].
- Cary, M., and R. A. Carlson (1999, 2001).
  [External Support and the Development of Problem-Solving Routines][paper1] and
  [Distributing Working Memory Resources During Problem Solving][paper2].
  Risko, E. F., and S. J. Gilbert (2016). [Cognitive Offloading][offload].

[baseline]: https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/37d6f87
[m1]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/37d6f87/docs/research/responses/M1-specification-and-effort-model.md
[ma-ai]: https://www.mathacademy.com/how-our-ai-works
[ma-lesson]: https://www.mathacademy.com/how-it-works
[ma-graph]: https://www.justinmath.com/how-math-academy-creates-its-knowledge-graph/
[ma-split]: https://www.justinmath.com/math-academy-podcast-4-part-2/
[ma-load]: https://www.justinmath.com/cognitive-science-of-learning-minimizing-cognitive-load/
[ma-auto]: https://www.justinmath.com/cognitive-science-of-learning-developing-automaticity/
[ma4]: https://mathacademy.com/courses/4th-grade-math
[ma5]: https://mathacademy.com/courses/5th-grade-math
[mapre]: https://www.mathacademy.com/courses/prealgebra
[mamfi]: https://mathacademy.com/courses/mathematical-foundations-i
[kst]: https://arxiv.org/pdf/1511.06757#page=13
[kst-book]: https://link.springer.com/book/10.1007/978-3-642-01039-2
[aleks-comp]: https://dipot.ulb.ac.be/dspace/bitstream/2013/226895/3/2013_Doignon_Falmagne_Cosyn.pdf#page=6
[aleks-data]: https://www.mheducation.com/content/dam/mhe/research/prek-12/essa-tier-4/aleks-practical-perspective-knowledge-space-theory.pdf
[aleks-pie]: https://www.aleks.com/independent/students/tour_stu_pie
[sg1]: https://www.moe.gov.sg/-/media/files/primary/2021-primary-mathematics-syllabus-p1-to-p6-updated-october-2025.pdf#page=31
[sg5]: https://www.moe.gov.sg/-/media/files/primary/2021-primary-mathematics-syllabus-p1-to-p6-updated-october-2025.pdf#page=45
[waves]: https://siegler.tc.columbia.edu/wp-content/uploads/2019/02/siegler2000-rebirth.pdf#page=1
[four]: https://siegler.tc.columbia.edu/wp-content/uploads/2019/06/lemairesiegler95.pdf#page=1
[actr]: https://www.cs.utexas.edu/~dana/ACT-R.pdf
[fan]: https://www.cmu.edu/dietrich/psychology/memorylab/publications/99_jra_lmr_2.pdf
[vanlehn]: https://repositories.cdlib.org/uc/item/5dx0p2ws
[algebra]: https://www.academia.edu/14471497/Does_comparing_solution_methods_facilitate_conceptual_and_procedural_knowledge_An_experimental_study_on_learning_to_solve_equations
[shortcuts]: https://lirias.kuleuven.be/147320
[choice]: https://pubmed.ncbi.nlm.nih.gov/9090145/
[switch]: https://link.springer.com/content/pdf/10.3758/MC.38.3.322.pdf
[clt]: https://link.springer.com/article/10.1007/s10648-019-09465-5
[clt-methods]: https://journals.sagepub.com/doi/10.1177/0963721420922183
[paper1]: https://pure.psu.edu/en/publications/external-support-and-the-development-of-problem-solving-routines/
[paper2]: https://pubmed.ncbi.nlm.nih.gov/11394683/
[offload]: https://samgilbert.net/pubs/Risko2016TiCS.pdf
