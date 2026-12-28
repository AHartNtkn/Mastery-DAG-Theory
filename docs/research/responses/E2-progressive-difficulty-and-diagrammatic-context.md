# E2. Progressive difficulty and diagrammatic context

**Draft empirical dossier for Astra 6.3 · Mastery-DAG-Theory baseline [`c1b8e37`][baseline].**

## 1. Scope

[M3 §5][m3] identifies two gaps for [M4][m4]. One schema can have instances with different
traces and peaks, while its mastery is binary. A modeled method can prepare a symbolic
method even when the symbolic solution has no modeled call. This dossier extends
[E1 §1][e1] for a finite M4 probe. Study results inform the distinctions. Prices and
thresholds are modeling inputs, and the [charter][charter] leaves acquisition outside scope.

## 2. DiagramaticMaximaliism repository findings

**Access.** The shallow clone at `/tmp/DiagramaticMaximaliism` has the stated [GitHub origin][dm]
and HEAD `805410230b8ec1d4f5420fdcf9b324fa290f5f8f`. Exact-name and site-restricted searches
surfaced no repository files. Direct requests for GitHub, sample files, the API entry and the
raw README failed in the web tool. Findings use the clone. The `main` links identify file paths.

**Subject, view and task.** The guide distinguishes a history, its induced effect, and
the resulting state. AB and BA have the same count pair but different predecessors under undo.
A two-line table, permutation matrix and cycle diagram show the endpoint permutation.
Braided wiring and a marked walk on the permutohedron can retain the actual swap sequence.
A crossing can record a swap in one view and be incidental in endpoint wiring. [`README.md`][dm-readme] ·
[`AGENTS.md`, Aim and judgment][dm-agents] · [`guide/README.md`][dm-guide] ·
[`guide/src/ch01_foundations.typ`][dm-ch1]

**Structural preservation and translation.** Chapter 1's fibre test asks whether
sources with the same visible data always give the same required answer or target
view. A conflicting pair identifies exactly what the prompt omitted. Chapter 6
distinguishes recoverability in principle from recoverability under a declared reader.
Order plus wiring exposes inversions, while a cycle view exposes common orbit
membership, even though each faithfully encodes the permutation. The translation
exercise contrasts tracing a token forward with finding which token arrived at the
same numbered position. All histories of length at most one agree on the answers
for its involutive swaps. The two-step history `st` separates the strategies.
[`guide/src/ch01_foundations.typ`][dm-ch1] ·
[`guide/src/ch06_views_bridges.typ`][dm-ch6] ·
[`docs/domain-problems/translation-exercises.md`][dm-exercises]

**Quality and perceptual readability.** The quality rubric asks which visible
relations are warranted by the subject, which serve the task, which are incidental
or misleading, what an admissible redraw can remove, and what it costs a specified
reader to find evidence. A wire crossing can have no relational meaning even when
both wires are essential. Matrix cells trade space for direct adjacency lookup.
The raster examples distinguish a resolution collision that erases a real gap
from an answer that remains recoverable but takes more inspections. In the
square dissection for $(a+b)^2$, equal-looking pieces at $a=b$ can suggest a
spurious proof. Drawing $a\ne b$ removes that cue. A common fill can help locate
the two $ab$ pieces while their side lengths warrant equal areas. Probe counts
and geometry are checkable under the stated model. Human salience is empirical.
[`AGENTS.md`][dm-agents] · [`guide/src/ch02_proofs_quality.typ`][dm-ch2] ·
[`docs/domain-problems/diagram-quality.md`][dm-quality]

**Reasoning moves and tools.** Reading marks, manipulating constructions and inferring
conclusions have different contracts. The proof audit checks premise-driven constructors,
authorized geometric readings and warrant over the legal domain. A worksheet implements
a supplied proof procedure while retaining information needed for later questions.
The catalog includes finite action views, raster inspections, proof checking and comparison
of finite alternatives under compatibility constraints. Inspection counts are costs for the
declared reader model. Human cost calibration would require learner data.
[`docs/domain-problems/visual-proofs.md`][dm-proofs] ·
[`docs/toolkit/from-a-native-brief.md`][dm-native] ·
[`tools/README.md`][dm-tools] · [`tools/library.md`][dm-library]

**Interface to Mastery-DAG-Theory.** The subject supplies semantics, the views supply
M1 formats, and inspections, edits and conversions can be typed moves. For a fraction
probe, preserve the common unit and equal partition through re-partitioning and symbolic
renaming. Price locating corresponding parts separately from justifying the renaming.
Use a counterexample pair to test a reading and an unfamiliar no-diagram prompt to test transfer.
[`guide/src/ch01_foundations.typ`][dm-ch1] · [`docs/domain-problems/translation-exercises.md`][dm-exercises]

## 3. Diagrammatic reasoning and cross-representation preparation

**Representational costs.** Larkin and Simon (1987) call two representations
informationally equivalent when each's information is inferable from the other.
Computational equivalence additionally depends on the operators and the ease of
drawing inferences. Spatial grouping can reduce *search* for related items, familiar
configurations can speed *recognition* of a rule's conditions, and explicitly depicted
relations can bypass intermediate *inferences*. Their comparisons use process models
and worked problems. A stable display can also hold information that would otherwise
need to be retained internally. Access and alignment still take work. Chandler and
Sweller found advantages for integrating complementary text and diagrams in a training
experiment. A separate result reviewed by Sweller et al. found that adding redundant
text impaired learning in a particular task. Layout and reader access belong in the
cost specification. [Larkin and Simon][larkin] · [Chandler and Sweller][split] ·
[Sweller et al.][sweller] · [E1 §3C][e1-memory]

**Register coordination.** Duval (2006) distinguishes *treatment* within a register
from *conversion* between registers. Plotting points from an equation can succeed
even when reading the equation from graphical features fails. Specify tasks and costs
by direction and include cases that separate the intended conversion from a shortcut.
[Duval][duval] ·
[`docs/domain-problems/translation-exercises.md`][dm-exercises]

**CRA and fading.** Concrete–representational–abstract instruction moves from
manipulable objects through depictions to conventional symbols. Fyfe, McNeil, Son and
Goldstone's 2014 review proposes that progressive fading can ground symbols and help
learners isolate invariant relations as incidental features disappear. Fyfe, McNeil
and Borjas (2015) found better transfer to novel written equivalence problems with
fading in Experiments 1–2, including against a warm-up control. In Experiment 3,
children with higher prior knowledge improved on the challenge item. Overall scores
were statistically similar across conditions.
Butler et al. reported higher mean fraction-equivalence achievement after CRA than
after representational–abstract instruction in a middle-school disability sample.
The benefit to unlike-fraction addition and the necessity of any given modeled
predecessor remain open. [Fyfe et al. (2014)][fyfe-review] ·
[Fyfe et al. (2015)][fyfe-study] · [Butler et al.][butler-full]

**Curriculum and a discriminator.** Math Academy's Grade 4 syllabus pairs modeled
and symbolic like-denominator addition and lists area-model products alongside
place-value strategies. Grade 5 lists standard multiplication. Its published
prerequisite diagram, documented in E1, explicitly links modeled unlike-denominator
addition to its symbolic counterpart. For an M4 probe, use the same whole and align
re-partitioned pieces with the symbolic common unit, or align rectangles with
partial products. Compare diagram-present performance with later symbolic-only
problems on unfamiliar cases, holding symbolic practice comparable. The symbolic
route can execute unchanged in a learner who benefited from preparation. Sidney,
Thompson and Rivera's fraction-division experiment measured performance
*with* the visuals present. Number lines supported accuracy better than the tested
area models or no model. This illustrates task-specific support and leaves the
instructional sequence open. [Math Academy syllabi][ma4] · [Grade 5][ma5] ·
[Platform graph][ma-ai] · [E1 §1][e1] · [Sidney et al.][sidney]

**First-class inference.** Barwise and Etchemendy's Hyperproof uses `Observe` to
extract a sentence definitely true in a partial blocks-world diagram. Its
`Apply` rule can add diagrammatic information warranted by a sentence and the
current diagram. Case refinements must cover the possibilities. Shin's Venn systems
give well-formed diagrams and permitted manipulations their own semantics, including
shading for emptiness and marks for existence, with soundness and completeness for
the stated systems. Jamnik's Diamond constructs particular arithmetic proof
instances by geometric operations and abstracts a schematic proof whose correctness
requires a separate justification. In M4, a diagram read, edit or conversion
can be an actual trace event when executed. Preparation that changes later symbolic
readiness is a separate relation. [Barwise and Etchemendy][hyper] · [Shin][shin] ·
[Shin overview][shin-sep] · [Jamnik][jamnik]

## 4. Progressive difficulty and graded context classes

**Isolated elements and whole-task progression.** Pollock, Chandler and Sweller
(2002) compared isolated elements followed by the integrated material with integrated
material in both phases, across four experiments on electrical material. The
sequence helped less experienced groups under the tested conditions. The comparisons
with more experienced learners found no significant advantage. In the cognitive-load
account, coordinated novel elements can exceed capacity, while familiar chunks make
coordination feasible. Isolating an element changes what is presented. Completing a
simpler instance of the whole task changes the input. Both offer preparation and
can leave different work for later. [Pollock et al.][pollock] · [Sweller et al.][sweller]

**4C/ID, variability and fading.** The 4C/ID model groups whole tasks into
simple-to-complex classes, varies examples within a class and fades support there.
Its other components are supportive information, procedural information and selective
part-task practice for recurrent components that need automaticity. Renkl et al.
found benefits for near transfer when gradually removing worked solution steps.
Paas and van Merriënboer found that high variability especially helped with worked
examples in a geometrical problem-solving study in numerical-control programming.
Thus a smaller class can still need varied practice. A worked completion problem
and a harder input can separately change independent work and coordination demand.
[Van Merriënboer et al.][fourcid] · [Paas and van Merriënboer][paas] ·
[Renkl et al.][renkl]

**Same schema, different preparation.** Math Academy describes three or four
knowledge points per topic. Alex Smith describes teaching one Euler iteration before
multiple iterations, with mastery of the first before moving on. This illustrates a
design choice between within-lesson staging and separately assessed readiness.
For an M4 probe, use $X_1$ for one iteration and $X_2$ for one through $k$ iterations
of the same bounded schema $h$. Verify that update states reached later match the
practiced cues before crediting reuse. Carrying the evolving state, choosing the
next inputs and stopping remain work. For addition, use widths *at most* two
and *at most* three under a fixed representation and procedure. A separate axis
counts regroupings. Reserve across-zero borrowing for subtraction. Include a wider
case with no regrouping and a shorter case with regrouping to test whether width
alone tracks the costly interactions. [Math Academy graph design][ma-graph] ·
[Smith, 07:26–08:52][ma-smith] · [Grade 4 syllabus][ma4] · [M3 §5][m3]

**Transfer and the split decision.** $X_1\subset X_2$ gives downward coverage.
Forward benefit is a hypothesis about reuse on $X_2\setminus X_1$.
Singley and Anderson found positive transfer across text editors in time, keystrokes
and errors and proposed shared and editor-specific components. Test arithmetic or Euler
with matched practice or guidance and unfamiliar harder inputs. Separate the practiced
update from coordination errors. At a given background, a readiness change requires
the broader step to exceed budget before preparation and meet it afterward. A compulsory
edge depends on the other attainable preparations. Charge the extra vertex and any
net covers against the gain under the selected objective. [Singley and Anderson][singley] ·
[M2 §§2–4][m2] · [M3 §§1, 5][m3-full]

## 5. Empirical constraints and open questions for Astra 6.3

| Phenomenon | Current M1–M3 limit | Candidate primitive and decision for M4 |
| --- | --- | --- |
| One routine with progressive contexts | M1 prices individual replays. M2 assigns mastery to the whole typed tree, across widths and trip counts. | Retain one schema identity and supply a finite family of context classes with independently observable mastery levels. Compare future readiness and target costs under the same profiles before merging levels. [M1][m1] · [M2][m2] |
| Reuse plus new coordination | M1 prompted savings at an unmastered root come through mastered lower-rank nested calls. A learner can now only master the whole schema or work it deliberately. | Specify which parts and contexts gain a saving from restricted competence, and price residual coordination, cue mismatch and storage. Decide when reuse is already an ordinary helper call and when scoped mastery changes the observable frontier. [M1][m1] · [M3 §5][m3] |
| Visual access and directional conversion | M1 can encode distinct formats and executable bridges. Its supplied primitives and wiring determine what looking up or matching a mark costs. | Supply task-specific decoded invariants, directional bridge contracts and bounded reader operations. Charge locating, matching and updating where applicable. A conflicting pair tests whether omitted information defeats the task. [Larkin and Simon][larkin] · [Duval][duval] · [Guide ch. 1][dm-ch1] |
| A diagram prepares an unchanged symbolic method | M2's strict learning help requires an invocation. No modeled call means no such saving on the symbolic replay. | Introduce a context-scoped preparation effect on prompted symbolic readiness, with magnitude supplied as input and a no-diagram validation target. Decide how it combines with symbolic helpers and whether alternative preparations must be preserved. [Fyfe et al.][fyfe-study] · [M2][m2] |
| Diagrammatic proof or execution | M1 already checks typed moves against supplied effects. Bare output equivalence leaves proof and perceptual access unspecified. | Supply legal construction, reading and inference steps with domain guards. Check warranted conclusions over compatible cases. Price executed actions separately from preparation. [Hyperproof][hyper] · [Visual proof audit][dm-proofs] |

**First scope to test.** Use a short chain of supplied arithmetic context classes and
a finite pair of diagrammatic and symbolic formats, with fixed profiles, legal replays,
and explicitly priced bounded actions. Compare a shared schema, scoped mastery of that
schema and an explicit lower-rank helper. Compare symbolic-only preparation with a
modeled route and with a preparation effect on the unchanged symbolic replay. Include
a case where a distinction changes readiness or the selected optimum and a control
where merging remains faithful. Hold target contracts and prices fixed across rivals.

**Construction questions.** M2's frontier reduction uses antitone prompted costs,
and M3's component bound uses simultaneous attainment of learning minima in a
rank-sorted chain. Test these separately under the proposed effects, especially
same-schema or reciprocal cross-format help. Can a well-founded order on preparation
effects retain the chain reduction? If alternative sufficient backgrounds matter,
which observation must the DAG preserve? Keep the first comparison finite and
separate exact search from scalability. M3 already establishes NP-hardness for its
own class, and the cross-repository reader tools work with declared observations and
candidate spaces. [M2 §§2, 4][m2] · [M3 §§1–3][m3-full] · [Toolkit catalog][dm-library]

## 6. Sources

- Larkin, J. H., and H. A. Simon (1987). [Why a Diagram is (Sometimes) Worth Ten Thousand Words][larkin].
- Duval, R. (2006). [A Cognitive Analysis of Problems of Comprehension in a Learning of Mathematics][duval].
- Chandler, P., and J. Sweller (1992). [The Split-Attention Effect as a Factor in the Design of Instruction][split].
- Fyfe, E. R., N. M. McNeil, J. Y. Son, and R. L. Goldstone (2014). [Concreteness Fading in Mathematics and Science Instruction][fyfe-review].
- Fyfe, E. R., N. M. McNeil, and S. Borjas (2015). [Benefits of Concreteness Fading for Children's Mathematics Understanding][fyfe-study].
- Butler, F. M., S. P. Miller, K. Crehan, B. Babbitt, and T. Pierce (2003). [Fraction Instruction for Students with Mathematics Disabilities][butler-full] · [WWC review][butler].
- Sidney, P. G., C. A. Thompson, and F. D. Rivera (2019). [Number Lines, but Not Area Models, Support Children's Accuracy and Conceptual Models of Fraction Division][sidney].
- Barwise, J., and J. Etchemendy (1992). [Hyperproof: Logical Reasoning with Diagrams][hyper].
- Shin, S.-J. [The Logical Status of Diagrams][shin]. [Stanford Encyclopedia of Philosophy, formalization overview][shin-sep].
- Jamnik, M. (2001). [Mathematical Reasoning with Diagrams: From Intuition to Automation][jamnik].
- Pollock, E., P. Chandler, and J. Sweller (2002). [Assimilating Complex Information][pollock].
- Sweller, J., J. J. G. van Merriënboer, and F. Paas (2019). [Cognitive Architecture and Instructional Design: 20 Years Later][sweller].
- Van Merriënboer, J. J. G., R. E. Clark, and M. B. M. de Croock (2002). [Blueprints for Complex Learning: The 4C/ID-Model][fourcid].
- Paas, F. G. W. C., and J. J. G. van Merriënboer (1994). [Variability of Worked Examples and Transfer of Geometrical Problem-Solving Skills][paas].
- Renkl, A., R. K. Atkinson, U. H. Maier, and R. Staley (2002). [From Example Study to Problem Solving: Smooth Transitions Help Learning][renkl].
- Singley, M. K., and J. R. Anderson (1985). [The Transfer of Text-Editing Skill][singley].
- Math Academy. [Grade 4][ma4] · [Grade 5][ma5] · [How Our AI Works][ma-ai]. Justin Skycak. [Knowledge graph construction][ma-graph] · [Knowledge Graph Engineering, with Alex Smith][ma-smith].
- DiagramaticMaximaliism. [Repository][dm]. Clone revision `805410230b8ec1d4f5420fdcf9b324fa290f5f8f`. Exact source paths in §2.

[baseline]: https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/c1b8e37
[charter]: ../charter.md
[e1]: E1-mastery-systems-and-cognitive-grounding.md#1-math-academy
[e1-memory]: E1-mastery-systems-and-cognitive-grounding.md#c-working-memory-paper-and-automaticity
[m1]: archive/construction/M1-specification-and-effort-model.md
[m2]: archive/construction/M2-skills-prerequisites-and-dag.md
[m3]: archive/construction/M3-optimality-and-construction.md#5-diagnostic-audit-and-m4
[m3-full]: archive/construction/M3-optimality-and-construction.md
[m4]: archive/briefs/M4-extensions-and-generalization.md
[dm]: https://github.com/AHartNtkn/DiagramaticMaximaliism/
[dm-readme]: https://github.com/AHartNtkn/DiagramaticMaximaliism/blob/main/README.md
[dm-agents]: https://github.com/AHartNtkn/DiagramaticMaximaliism/blob/main/AGENTS.md
[dm-guide]: https://github.com/AHartNtkn/DiagramaticMaximaliism/blob/main/guide/README.md
[dm-ch1]: https://github.com/AHartNtkn/DiagramaticMaximaliism/blob/main/guide/src/ch01_foundations.typ
[dm-ch2]: https://github.com/AHartNtkn/DiagramaticMaximaliism/blob/main/guide/src/ch02_proofs_quality.typ
[dm-ch6]: https://github.com/AHartNtkn/DiagramaticMaximaliism/blob/main/guide/src/ch06_views_bridges.typ
[dm-exercises]: https://github.com/AHartNtkn/DiagramaticMaximaliism/blob/main/docs/domain-problems/translation-exercises.md
[dm-quality]: https://github.com/AHartNtkn/DiagramaticMaximaliism/blob/main/docs/domain-problems/diagram-quality.md
[dm-proofs]: https://github.com/AHartNtkn/DiagramaticMaximaliism/blob/main/docs/domain-problems/visual-proofs.md
[dm-native]: https://github.com/AHartNtkn/DiagramaticMaximaliism/blob/main/docs/toolkit/from-a-native-brief.md
[dm-tools]: https://github.com/AHartNtkn/DiagramaticMaximaliism/blob/main/tools/README.md
[dm-library]: https://github.com/AHartNtkn/DiagramaticMaximaliism/blob/main/tools/library.md
[larkin]: https://www.sciencedirect.com/science/article/pii/S0364021387800265
[duval]: https://link.springer.com/article/10.1007/s10649-006-0400-z
[split]: https://bpspsychub.onlinelibrary.wiley.com/doi/10.1111/j.2044-8279.1992.tb01017.x
[fyfe-review]: https://link.springer.com/article/10.1007/s10648-014-9249-3
[fyfe-study]: https://jumpmath.org/ca/wp-content/uploads/sites/1/2023/09/Week-6-Fyfe-McNeil-Borjas-2015.pdf
[butler]: https://ies.ed.gov/ncee/wwc/study/74199
[butler-full]: https://studylib.net/doc/7955483/fraction-instruction-for-students-with-mathematics-disabi...
[sidney]: https://www.sciencedirect.com/science/article/abs/pii/S0361476X18305290
[hyper]: https://cdn.aaai.org/Symposia/Spring/1992/SS-92-02/SS92-02-016.pdf
[shin]: https://www.cambridge.org/core/books/logical-status-of-diagrams/27130C396E0899C90BC632B4C7617E2B
[shin-sep]: https://plato.stanford.edu/entries/diagrams/
[jamnik]: https://www.cl.cam.ac.uk/~mj201/book.html
[pollock]: https://www.sciencedirect.com/science/article/abs/pii/S0959475201000160
[sweller]: https://link.springer.com/article/10.1007/s10648-019-09465-5
[fourcid]: https://link.springer.com/article/10.1007/BF02504993
[paas]: https://ris.utwente.nl/ws/files/288323661/Paas1994variability.pdf
[renkl]: https://www.davidlewisphd.com/courses/EDD8121/readings/2002-Renkl_et_al.pdf
[singley]: https://www.sciencedirect.com/science/article/abs/pii/S002073738580047X
[ma4]: https://mathacademy.com/courses/4th-grade-math
[ma5]: https://mathacademy.com/courses/5th-grade-math
[ma-ai]: https://mathacademy.com/how-our-ai-works
[ma-graph]: https://www.justinmath.com/how-math-academy-creates-its-knowledge-graph/
[ma-smith]: https://www.justinmath.com/math-academy-podcast-4-part-2/
