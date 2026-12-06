# Working on Mastery DAG Theory

Start with the [research charter](docs/research/charter.md), [completion standard](docs/research/completion.md), and [open questions](docs/research/questions.md).

1. **State the general question first.** Specify what decision the result would settle and why it matters to the general construction. Define the scope in mathematical terms.

   Before adding or revising a research question in `docs/research/open/`, identify the next decision that depends on its answer. Take the weakest answer the wording permits and work through what it would let the project decide. Compare what that answer establishes with what the next decision requires. If the answer concerns one kind of mathematical object and the decision concerns another, require the research to show how the conclusion applies to the objects the decision concerns. If the conclusion depends on preserving a particular fact or distinction in the mastery DAG, require the research to explain why losing it would defeat the project’s goal. If the answer proves that the project’s assumptions leave the decision open, record what it establishes and what remains undecided. Make a missing premise a research question when its truth or relevance still needs to be established. Ask the project lead when the remaining choice is what the project should require. State the alternatives, show how the choice affects the pending decision, and identify what the charter leaves unspecified. When revising a question, compare the old and new wording and retain every requirement the next decision still depends on.

   When reviewing an open question, ask whether a researcher could satisfy its wording by describing what follows from each alternative while leaving the project’s decision to the reader. If so, revise the question to ask what in the theory determines the decision, or how to prove that the theory leaves it open.

   When revising a research question after an inadequate response, identify which assumption or conclusion the response showed to be faulty. Consider whether a different mathematical approach could settle the question without using the same objects or addressing the same example. If it could, limit the requirement to approaches that rely on the disputed assumption or conclusion.

2. **Compare formal definitions through their consequences.** State which graphs each candidate prescribes and what those graphs preserve or collapse. Explain the mathematical grounds for any preference.
3. **Use each example once.** State the claim or distinction before choosing an illustration. Retire the example after use. End a line of work when the remaining gain belongs to a particular case.
4. **Judge each result against its brief and the standing objective.** Record what it establishes, the inputs it covers, and what remains open. Credit a result at the scope its argument supports. Preserve the terms of an issued brief while someone is answering it.

   Before issuing a research question, point to the part of the construction or proof that needs its answer. Show how an answer meeting the stated requirements would let that work advance. When reviewing the response, carry out that same step using what the response actually proves. If the step requires a further assumption, identify it and state what remains open.

5. **Keep one current account of each result.** Organize settled results by mathematical topic. Keep each definition, construction, and theorem in one place, and link to it from the questions it answers. When a result is corrected, update that account and the documents that rely on it.
6. **Make recurring procedures earn their place.** Add a recurring check or required record only when it addresses a problem that has occurred and a direct fix would be inadequate. State what would justify keeping the procedure and when to remove it.
7. **Check the research agenda for gaps.** If every open question were answered, would those answers together give us what we need to construct the DAG and prove it optimal? If something would still be missing, state the missing result and formulate the question that would establish it.
8. **Work out what is already known before commissioning a question.** Before commissioning research, read the relevant results and work out what they already settle. Ask for the missing mathematical result and state what it would decide. A research brief must include the definitions, assumptions, and prior results needed to understand the question.
9. **State and prove limits.** State which inputs the proof covers. If you claim that no method can construct an optimal DAG for some inputs, prove that separately.

Keep one self-contained Markdown brief per open question in `docs/research/open/`. Index the briefs in `docs/research/questions.md` and collect responses in `docs/research/responses/`. Add substantial arguments under `docs/research/results/` when there is a result to record. Use Git for superseded versions.

Keep GitHub's `main` branch current. Verify, commit, and push repository updates to `main` as work is completed. Mark draft material as such. Throughout this repository, make and verify needed changes within the work you own without asking the project lead for approval.

The project lead owns `AGENTS.md` and `docs/research/charter.md`. Get the lead’s approval for the exact wording of any edit to either file. Before adding a paragraph to `README.md`, `docs/research/completion.md`, `docs/research/questions.md`, or `docs/research/responses/README.md`, show the lead the proposed paragraph and get approval. Submit one paragraph at a time. The same approval requirement applies to new paragraphs in any future file that sets project rules or organizes the research.
