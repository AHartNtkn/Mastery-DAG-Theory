# Working on Mastery DAG Theory

Start with the [research charter](docs/research/charter.md), [completion standard](docs/research/completion.md), and [open questions](docs/research/questions.md).

1. **State the general question first.** Specify what decision the result would settle and why it matters to the general construction. Define the scope in mathematical terms.

   Name the next research decision that depends on the answer. Take the weakest answer the brief would accept and try to make that decision from it. Identify every premise you had to supply yourself. If one of those premises is what the question was meant to discover, revise the brief. If the answer proves that the available premises leave the decision open, record exactly what remains undecided and make that the next question.

2. **Compare formal definitions through their consequences.** State which graphs each candidate prescribes and what those graphs preserve or collapse. Explain the mathematical grounds for any preference.
3. **Use each example once.** State the claim or distinction before choosing an illustration. Retire the example after use. End a line of work when the remaining gain belongs to a particular case.
4. **Judge each result against its brief and the standing objective.** Record what it establishes, the inputs it covers, and what remains open. Credit a result at the scope its argument supports. Preserve the terms of an issued brief while someone is answering it.
5. **Keep one current account of each result.** Organize settled results by mathematical topic. Keep each definition, construction, and theorem in one place, and link to it from the questions it answers. When a result is corrected, update that account and the documents that rely on it.
6. **Make recurring procedures earn their place.** Add a recurring check or required record only when it addresses a problem that has occurred and a direct fix would be inadequate. State what would justify keeping the procedure and when to remove it.
7. **Check the research agenda for gaps.** If every open question were answered, would those answers together give us what we need to construct the DAG and prove it optimal? If something would still be missing, state the missing result and formulate the question that would establish it.
8. **Work out what is already known before commissioning a question.** Before commissioning research, read the relevant results and work out what they already settle. Ask for the missing mathematical result and state what it would decide. A research brief must include the definitions, assumptions, and prior results needed to understand the question.
9. **State and prove limits.** State which inputs the proof covers. If you claim that no method can construct an optimal DAG for some inputs, prove that separately.

Keep one self-contained Markdown brief per open question in `docs/research/open/`. Index the briefs in `docs/research/questions.md` and collect responses in `docs/research/responses/`. Add substantial arguments under `docs/research/results/` when there is a result to record. Use Git for superseded versions.

Keep GitHub's `main` branch current. Verify, commit, and push repository updates to `main` as work is completed. Mark draft material as such and honor approvals the project lead explicitly reserves.
