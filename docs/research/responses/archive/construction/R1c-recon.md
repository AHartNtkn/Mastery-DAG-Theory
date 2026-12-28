> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft reconnaissance for R1c · Baseline 9b8f087**

For Astra 6.3. [R1c](../briefs/R1c-identifiable-complete-subdomains.md) needs a verifiable fragment, a finite skill library and a terminating policy covering every admitted instance. The results below give conditions for termination and proof replay. Public output coverage and R1a optimality have separate proof obligations. [R0 §2](R0-non-cheating-theory-input.md#2-the-generated-one-step-interface) · [R1a](../briefs/R1a-derived-skills-and-coupled-library-learning.md)

## 1. Proof-producing completion and convergent rewriting

**Certificates.** Leo Bachmair, Nachum Dershowitz and Jieh Hsiang (1986) use proof orderings to justify replacing equational peaks by simpler proofs.
Thomas Sternagel, Sarah Winkler and Harald Zankl (2015, §§3–5) record each derived equation or rule as a conversion over earlier entries. A critical pair records the two instantiated legs of its overlap peak.
To prove equality, reduce both endpoints to a common term, reverse the second leg, and expand each rule use recursively into input-axiom instances with explicit substitutions, directions and positions.
KBCV and mkbTT emit certificates for CeTA, extracted from the Isabelle Formalization of Rewriting (IsaFoR).
R0 §2 replay instantiates laws, lifts them at the indicated occurrence by congruence or substitution, and uses symmetry and transitivity. Public constructor expansions require explicit reads and defining equalities.
[Orderings for Equational Proofs](https://lics.siglog.org/archive/1986/BachmairDershowitzH-OrderingsforEquatio.html) · [Recording Completion](https://profs.scienze.univr.it/winkler/papers/SWZ15.pdf)

**Checkable success.** Nao Hirokawa, Aart Middeldorp, Christian Sternagel and Sarah Winkler (2019, Def. 3.5 and Thm. 3.8) verify finite completion under a reduction order.
The final equation set must be empty. Each prime critical pair of the final rules must join there or have appeared as an equation during the run, up to reversal.
For an ordinary finite TRS, a termination certificate and joins of all critical pairs certify convergence. Rule histories give soundness, and joins for the original equations give theory equivalence on the same signature.
Finite **ground equations** are a guaranteed case. Wayne Snyder (1993) constructs a finite equivalent reduced ground TRS. Hirokawa et al. (Thm. 5.5) verify maximal ground-completion runs under a reduction order total on equivalent ground terms. Ground confluence for variable rules is a different hypothesis.
[Abstract Completion, Formalized](https://arxiv.org/abs/1802.08437) · [Snyder’s ground completion algorithm](https://www.sciencedirect.com/science/article/pii/S0747717183710291)

**Word presentations.** For free groups on a finite basis, delete adjacent inverse pairs. Length decreases, and overlapping deletions leave the same letter. The normal forms are already R0 public spellings.
Susan Hermiller (1994, surface-group proposition) gives a finite complete system for closed orientable surfaces on the usual generators and inverses.
Susan Hermiller and John Meier (1999, Thms. 1–2) give finite complete systems for Artin groups of finite Coxeter type, geodesic in the chosen alphabet, and for Artin groups whose defining graph is a tree.
Transfer requires checking the presentation, alphabet and translation back to the requested spelling.
[R0 free groups](R0-non-cheating-theory-input.md#reduced-free-group-words) · [Surface groups](https://shermiller.github.io/Susan_Hermiller/webppr/coxeter.pdf) · [Artin groups](https://www.math.unl.edu/~smh/webppr/artin.pdf)

**Limits.** Termination and confluence are undecidable for arbitrary finite TRSs. William W. Boone (1959, Result a) exhibits a finite group presentation with undecidable word problem, precluding a finite convergent string presentation for that group.
Orienting commutativity gives a two-step cycle by swapping the substitution. Gerald E. Peterson and Mark E. Stickel (1981) handle finitely many designated AC symbols by rewriting modulo their equations, using AC unification and extended reductions in the critical-pair test.
A finite successful AC run needs termination modulo AC and the corresponding confluence checks. Paliath Narendran and Michaël Rusinowitch (1991, Thm. 1) guarantee finite canonical completion modulo AC for finite **ground** equations with designated AC symbols, using an AC-compatible reduction order total modulo AC on ground terms. R0 replay must expose the AC instances used in matches.
[Nachum Dershowitz, 1987, termination](https://www.sciencedirect.com/science/article/pii/S0747717187800226) · [Franz Baader and Tobias Nipkow, 1998, confluence](https://www.cambridge.org/core/books/abs/term-rewriting-and-all-that/confluence/A5F0748FCC48CBDCF3BC58ED96AC480E) · [Boone](https://www.jstor.org/stable/1970200) · [Peterson and Stickel](https://paperity.org/p/376922078/complete-sets-of-reductions-for-some-equational-theories) · [Narendran and Rusinowitch](https://courses.grainger.illinois.edu/cs576/sp2017/readings/18-mar-9/narendran-rusinowitz-ground-AC-compl.pdf)

## 2. Public spelling, place value and carry

**Lift through the meanings.** In R0 an MSD-first tail is an affine context, with $[\epsilon](x)=x$, $[\mathrm{digit}_j(t)](x)=[t](10x+j)$ and $[\mathrm{first}_j(t)]=[t](j)$.
For each public rule, prove equality of its expansions under all well-typed substitutions satisfying its observable guard, with an arbitrary hole argument for a context rule.
For example, $\mathrm{first}_0(\mathrm{digit}_j(t))\to\mathrm{first}_j(t)$ follows from $10\cdot0+j=j$ uniformly in the opaque tail. Repeated application removes leading zeros and preserves the single spelling for zero.
A semantic TRS supplies equational steps. A lift also needs a public pattern, explicit access to its occurrences and a proof that the policy reaches the requested format. [R0 representation](R0-non-cheating-theory-input.md#representation-r--open-terms-with-spelling-constraints)

**Streaming direction.** With aligned ordinary radix-$b$ digits, reading LSD first needs only a carry bit and a final carry output. The corresponding unary digit constructor denotes $b[t]+j$, exposing the LSD at the root.
For MSD-first decimal, pair $19^k8$ with a zero-padded $0$ or $2$. Only the last input column differs, while the sums begin with $1$ and $2$ respectively.
This excludes fixed lookahead for irrevocable MSD output and a deterministic one-way subsequential transducer on these aligned columns. It must withhold all output until the last column, where its transition and final emissions have bounded length.
The obstruction also applies to bounded-lookahead top-down traversal of the unary column tree that emits digits in order. The padded input/output relation is regular, since a finite automaton can check all columns with a carry bit from the LSD end. A suffix pass or repeated local rewrites can propagate information over unbounded distance.
Christiane Frougny and Jacques Sakarovitch (2010, Thm. 2.2.9) obtain local addition using redundant signed digits $[-h,h]$, with $h=\lceil b/2\rceil+1$ for integer $b\ge3$.
[Number Representation and Finite Automata](https://www.cambridge.org/core/books/abs/combinatorics-automata-and-number-theory/number-representation-and-finite-automata/D95DE6B44779CB1EFE7571F92809325A) · [Theorem text](https://perso.telecom-paristech.fr/jsaka/PUB/Files/CANT-NRFA.pdf#page=15)

**TRS existence case.** Jan A. Bergstra and Alban Ponse (2021, Table 11 and Thm. 4.4) give a finite ground-complete natural-number TRS with decimal append $x{:}d_i=10x+i$, successor, addition and multiplication.
Its append tree exposes the LSD at the root, and closed normal forms are canonical numerals in that signature.
The R0 transfer requires a checked spelling conversion or a direct construction from the semiring laws, including replay of traversal and carry.
[Datatype Defining Rewrite Systems for Naturals and Integers](https://lmcs.episciences.org/7192)

## 3. Finite chase for contextual prompts

**Weak acyclicity.** Ronald Fagin, Phokion G. Kolaitis, Renée J. Miller and Lucian Popa (2005, Def. 3.7 and Thm. 3.9) use relational predicate positions.
Copy edges track shared body/head variables. Special edges go from body positions of shared variables to existential head positions.
With no cycle through a special edge, a fixed finite set of such TGDs plus EGDs bounds every standard chase run polynomially in finite input size. EGDs may merge values or cause failure under the paper’s constant convention. [Data Exchange](https://doi.org/10.1016/j.tcs.2004.10.033)

**Stratification.** Alin Deutsch, Alan Nash and Jeff Remmel (2008, §4) require weak acyclicity for each cycle of the rule precedence graph.
Michael Meier, Michael Schmidt and Georg Lausen (2009, Ex. 4 and Thms. 1–3) give a stratified four-TGD set with an infinite standard chase run. Topological scheduling of rule components gives a polynomial-length terminating run on every finite instance.
Their c-stratification uses oblivious steps to define precedence edges and recovers a polynomial bound for every standard chase sequence.
[The Chase Revisited](https://dbucsd.github.io/paperpdfs/2008_8.pdf) · [On Chase Termination Beyond Stratification](https://arxiv.org/abs/0906.4228)

**Skolem chase.** Bruno Marnette (2009) gives polynomially recognizable super-weak acyclicity for equality-free relational TGDs.
For each existential, propagate its possible head places by unification and coverage of all body places of a variable. Require acyclicity of the rule graph whose edges record when those places can supply a frontier variable. This bounds the frontier-Skolem chase, called oblivious in that paper.
Bernardo Cuenca Grau, Ian Horrocks, Markus Krötzsch, Clemens Kupke, Despoina Magka, Boris Motik and Zhe Wang (2013, Props. 5–6 and Thm. 8) instrument the rules to detect terms with a repeated Skolem symbol along a nesting branch.
Instance-specific model-faithful acyclicity (MFA) gives finite Skolem saturation. For equality-free existential rules, MFA on the critical instance, which includes every fact using rule predicates, body constants and one fresh constant, suffices for termination on all finite seeds.
[Generalized Schema-Mappings](https://doi.org/10.1145/1559795.1559799) · [Acyclicity Notions for Existential Rules](https://arxiv.org/abs/1406.4110)

**Replay.** A successfully saturated standard relational chase gives a universal model of the seed facts and rules. Conjunctive tests hold there exactly when entailed.
Log each firing with its instantiated premises, fresh names and simultaneous head atoms. Replay the query’s dependency subgraph, preserving shared witnesses and justifying equality merges. [The Chase Revisited, Thm. 5](https://dbucsd.github.io/paperpdfs/2008_8.pdf)
For zero spelling inputs, seed symbolic names and givens once per prompt. For an effectively enumerable finite input family, do so per instance. Completeness for public answers also needs a finite search of legal spellings or a constructive map from query witnesses to legal outputs. R0 names can coincide. Finiteness of an intended domain alone supplies no domain-closure law.

**Geometry transfer.** I.1 takes one crossing trigger and one fresh point for both incidences. Dependent transfer uses that same point in the ray trigger, with radius equalities derived from incidence.
Applying the relational criteria to R0 requires a justified reduction for total functions and equality. An unrestricted term chase from $D(A,B)$ already derives $r_n<r_{n+1}$ for $a=d(A,B)$, $r_0=0$ and $r_{n+1}=r_n+a$, by repeating the increment law with $0<a$.
The transfer target is a verifiable finite fragment or goal-directed restriction with a completeness proof and replayable skill schemata. These two derivations test the proposed restriction. [R0 contextual geometry](R0-non-cheating-theory-input.md#contextual-geometry)
