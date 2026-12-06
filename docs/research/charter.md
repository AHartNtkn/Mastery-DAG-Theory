# Research charter

A mastery DAG is a compressed representation of one or more mathematically specified theories. The project is to define this representation precisely: what structure from the theories it preserves, how it compresses that structure into skills and prerequisites, and what makes one such representation optimal.

The theory itself must supply the grounds for deriving skills and prerequisites. A theory may single out a natural unit, and a method may require an arbitrary choice. In the latter case, derive from the theory what must be chosen and how the method depends on that choice. A skill is a heuristic whose application can become automatic. Complex tasks may be carried out by composing several such heuristics. The purpose of identifying prerequisites is to make as much of a new skill as possible consist of work that mastery of earlier skills has already made easy. The research must formulate these ideas mathematically while leaving the process by which a learner acquires automaticity outside its scope.

A heuristic can be easy to apply and still be optional whenever its conditions hold. Several moves may be available at the same point in an argument. Heuristics can serve analysis directly, and some can be composed into a method for computing an operation throughout its domain. A complete method can itself qualify as a skill when its application can become automatic. The existence of an algorithm alone gives no grounds for that conclusion.

A mastery DAG has exactly one node for each skill. The formal definition of skill determines the node set. The formal definition of prerequisite determines the edge set. Together these definitions specify which graph is correct for the given input. The project must also show how to construct that graph from the input. To compare rival definitions, derive the graphs they prescribe and justify which construction is optimal.

The project must justify its definition of optimality. To do that, we first need to identify which mathematical distinctions the DAG must preserve, which it can collapse, and what makes one compression preferable when both preserve the required structure. Those are research questions in their own right. We will use their answers to judge the proposed definitions of optimality.

We are looking for a general way to construct a mastery DAG. Each result must state, in mathematical terms, which inputs it applies to and why those conditions matter. A construction tailored to a particular theory does not answer the general question. We will choose research questions by what their answers would establish about the general construction.

Examples illustrate general claims and distinctions. State the claim or distinction before choosing the example, then retire the example permanently after that use. Renaming it or making a minor variation counts as reusing it. The project has no running example or benchmark theory.

The project is complete when it defines the representation, justifies a formal criterion of optimality, and gives a method that provably constructs an optimal DAG from the specified inputs. The guarantee must state which inputs it covers and establish any limits on that scope. Results about skills, prerequisites, or optimality settle parts of the problem. Completion requires showing that those parts work together to produce the graph.
