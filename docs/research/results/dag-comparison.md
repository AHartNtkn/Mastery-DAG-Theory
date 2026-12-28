# Comparing supplied mastery DAGs

A supplied organization is a finite strict prerequisite order on distinct skills. The comparison assumes little about what a skill is. How hard a skill is to learn depends on which other skills are mastered, and mastering more never makes it harder. Working with a skill on a sheet may come to an end in several ways, or may not be sure to end. The number of steps to learn a skill and to work with it on a sheet come from the model of skills. [Skills and DAG comparison](../../../src/lean/InkDAG.lean)

A model of skills should count these steps by one rule. Everything a learner does is a step of the form "in this situation, do this", and the effort of a skill has two parts.

- **Steps to learn.** Each skill is learned with exactly its declared strict ancestors mastered. Each new step counts once, and using a mastered skill counts as one new step. The total over the skills and the most demanding single skill are the two learning axes. A skill is charged only for what the order promises, so two unordered skills that need the same thing each pay for it. If one would help with the other, an edge says so and earns the saving.
- **Steps to carry out.** Every raw step of the work on a problem counts, mastered or not. A long calculation in a mastered method is still long. If a DAG uses several notations for the same kind of value, the steps of rewriting between them count on each problem that needs it.

Under this rule, steps that a new skill happens to share with a mastered one are new again, unless the shared part is a mastered skill of its own. This is intended. It rewards a DAG for factoring out the subskills that its skills share, which is what a good DAG should do.

An edge from A to B is beneficial when some learner who has also mastered A can learn B with less effort than by any way without A. This relates the two skills alone and mentions no organization. The author of a DAG proves it, and a learner may still ignore A, so the definition asks only that A can help. Two prerequisites that teach the same thing are both beneficial. Whether an organization needs both is a separate question. An edge can be dropped without cost when it adds nothing to the other ancestors of its target, and dropping it raises the total effort when it adds something. An edge that is not beneficial can always be dropped. [Benefit](../../../src/lean/InkDAG.lean) · [Dropping an edge](../../../src/lean/InkDAGPercolation.lean)

Mastering more never forces more effort, so adding prerequisites over the same skills preserves every way of learning them. The comparison therefore never penalizes a pointless edge. Requiring each edge to be justified is what exposes it. [Stronger prerequisites](../../../src/lean/InkDAGOrder.lean)

An organization teaches a task family when each task is performed by one of its skills, with the whole repertoire mastered. On every valid display the work must come to an end, and only correct answers may be left on the sheet. A task says only what counts as a correct answer and cannot demand a speed.

One organization dominates another when it is no worse at learning, in total and at its hardest skill, and can carry out every problem in no more steps. If each is better at something, the result is reported as a tradeoff and nothing weighs the two against each other. The two sides may use different notations for the same tasks. A baseline that cannot teach or be learned makes dominance vacuous. The number of skills and the longest chain of prerequisites are shown beside the verdict and decide nothing. Cutting a DAG into tiny skills shows up there. Under the rule above it also eases the hardest skill and raises the total unless pieces repeat. Against a plan with a lower total, the most it can earn is a tradeoff. [DAG comparison](../../../src/lean/InkDAG.lean)

A method that is harder to learn can be better on all large enough problems. `Outpaces` says that both organizations teach the tasks, that there are infinitely many problems, and that for any lead the candidate saves at least that many steps on all but finitely many of them. However much a step of learning is worth beside a step of carrying out, the saving on any one of those problems then repays the extra learning. Winning by a constant margin does not qualify, because it need never repay. [Verdict](../../../src/lean/InkDAG.lean)

## Modeling choices

These are decisions about how to model mastery DAGs. The project's goal does not require them. The tentative ones may turn out to be wrong, and nothing should be rejected only for departing from them.

- **What each skill's program is.** Each skill has its own program, made of what it and everything before it in the DAG contribute, and nothing else. Skills never refer to, call or contain each other.
- **When a DAG solves a task (tentative).** A DAG solves a task when the program of one of its skills solves it. Skills that would solve the task only together do not count unless some skill comes after all of them. `Teaches` in Lean asks for less, because it lets the chosen skill draw on every skill in the DAG.
- **What is mastered when a task is done.** The effort of doing a task is measured with every skill in the DAG mastered. Teaching several ways to do the same task can help, but many of them may interfere with each other.
- **What a DAG must solve.** A valid DAG solves all of its tasks. A single skill may fail to produce an answer, or make only partial progress, and still be a valid skill and a valid prerequisite.
- **How an edge's benefit is proved (tentative).** The author proves a dominance between learning the later skill with the edge and learning it without the edge. `Beneficial` in Lean instead asks whether the earlier skill can help some learner, whatever else that learner has mastered.
- **The model of computation (tentative).** It works like a constraint solver or propagator system, with a state that mimics pen and paper together with a mental workspace. A skill is not, in general, a deterministic algorithm or a list of instructions carried out in a fixed order.
- **Independence from that model.** What a DAG, a prerequisite and a better DAG are should mean the same for a model of computation that has no notion of steps. Effort is supplied by the model.
- **Cues.** Many alternatives at the same point cost effort. More specific cues leave fewer alternatives, but may need more skills. This is a tradeoff with a Pareto frontier, not a question with one best answer.
- **Tiny skills.** Cutting a DAG into tiny skills is a deliberate tradeoff, and it is fine if tiny skills win on the main axes. The preference against them can be purely aesthetic. It is enough that the number of skills and the depth measure the tradeoff formally.
- **Recall.** There is no separate kind of thing called a fact. Lookup tables, and how a set of recalled things is organized, stay out of the core.

## Who chooses and stops?

Give a learner one mastered step east. An author who specifies how often to repeat it can supply the answer to every displacement problem, even if every step is charged. So choosing, continuing and stopping belong to the skill, and any choice left open must be safe under every permitted resolution for a guarantee to hold. [Choice and composition](../responses/ink-choice-and-composition.md)

In a paper example, a routine takes $n ≥ 1$ steps in a fixed order. Even the ability to run the whole routine automatically leaves all $2^{n-1}$ patterns of restarting it from the middle possible. Two transfer laws can agree on the work of an unlearned routine and on the automatic execution of a mastered one, yet predict opposite savings from sharing its beginning or its end. [Decomposition and transfer](../responses/ink-compound-mastery.md)

## Stronger prerequisite orders

[Strengthening the order](../../../src/lean/InkDAGOrder.lean) over the same skills never makes a DAG worse, because every previously available ancestor remains available. This measures what earlier mastery does for later learning. It gives no reason to add an edge, since an edge needs its own benefit.

The [comparison](../../../src/lean/InkDAG.lean) asks whether the tasks can be performed once all the skills are mastered. What a learner can do partway through is outside its scope.

## Normalizing prerequisite orders

Two organizations are preparation-equivalent when they have the same skills and match each other's ways of learning. A match takes no more total effort and no more effort at the most demanding skill. If the original organization cannot be learned, the guarantee is vacuous. Equivalent organizations teach the same tasks, and each dominates the other. [Preparation equivalence](../../../src/lean/InkDAGNormalization.lean)

A removal keeps a strict suborder of the original ancestry relation. Since the original order can already match every preparation of the weaker order, the proof obligation is to match all original preparations in the weaker one. For example, if a chain requires A before B before C, a justified removal can let A and B be studied independently while keeping both as prerequisites for C. Here A becomes a direct prerequisite of C because A is no longer an ancestor of B. The same equivalence criterion applies to reordering that adds or redirects prerequisites. [Order weakening](../../../src/lean/InkDAGNormalization.lean)

Every sequence of strict justified removals reduces a finite set of ancestry pairs. Lean proves that such removals can reach an inclusion-minimal equivalent weakening. Whenever a strict equivalent weakening exists, one of the cover pairs it omits can be removed on its own while preserving preparation equivalence and keeping every prerequisite in the target weakening. A cover pair has no intervening skill, so deleting it leaves every other strict prerequisite intact. An order is inclusion-minimal exactly when no cover pair can be safely removed. The result gives neither uniqueness nor a decision procedure for justifying each removal. The certificate compares all ways of learning. [Termination of removal](../../../src/lean/InkDAGNormalization.lean) · [Single cover removal](../../../src/lean/InkDAGPercolation.lean)
