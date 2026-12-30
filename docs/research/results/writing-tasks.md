# Writing tasks on paper

Tasks say what a DAG has to cover. This page is about how a DAG may write their questions and answers. A task says which values a question gives, which values an answer gives, and which answers are accepted. It says nothing about how they are written. Each DAG chooses its own notations and its own question sheets. Every way that the work on a question sheet can end must show a written answer that is accepted. [Tasks](../../../src/lean/TaskContract.lean) · [Sheets](../../../src/lean/Sheets.lean)

DAGs that write in different ways can be compared, because the tasks are the same for both. [Comparing DAGs](dag-comparison.md)

## Who performs the computation?

The grader can use the original request privately to check an answer. Giving the learner or a later user something that was worked out from the question or the answer is a separate service. For example, an expression can be a satisfactory submission if the recipient wants the expression. If the learner must decide whether its value fits a budget, the decision must appear in the required response. Any conversion that the learner performs has to be learned. [Earlier reasoning on external access](../responses/T1-T3-task-contracts-and-interfaces.md#meaning-observations-and-access) · [Distinctions required by use](../responses/ink-observable-distinction.md)

How hard it is to work out what a page says doesn't decide whether the way of writing is legitimate. What matters is the capability being claimed and what the recipient must actually be able to do with the result. Deferred computation can be entirely legitimate.

**A sheet works nothing out for the learner (tentative).** Whoever fills in a question sheet only copies the given values to their places. Otherwise the sheet could contain the answer, and a DAG that teaches nothing would cover the tasks. So a DAG supplies only this:

- **Notations.** A notation says how the values of one kind are written. Each value has one word, and no word stands for two values. The values of a kind are written in the same way on all of the DAG's sheets. Zero can be written as nothing, for example with strokes, but then it can't be an answer, because nobody could tell it from no answer.
- **Sheets.** There is one sheet for each task. It says in which squares each given value goes, and where each value of the answer goes. The marks of a value are evenly spaced, and no square belongs to two values. The learner writes the answer on squares that were blank in the question. The sheet can also show one mark that says what is asked, and put one fixed mark beside every mark of a value, such as a line under each digit.
- **Room.** A notation can have a mark that fills up the places in front of a word. So numbers can be written with leading zeros, and something can stand in front of them. All values on a page get the same number of places. The learner has to cope with any number that is enough.

Each of these limits closes a way to do the learner's work or to hide what it costs:

- The sheet is told neither the values nor how long they are. If it knew the length of a number that is written in strokes, it would know the number, and it could print the answer.
- There is no space for help that is the same on every question, such as a times table in the corner. Such help is useful, but nothing would count it. A learner who needs a table writes it, and that takes steps.
- Values can't be drawn over each other. With strokes on top of strokes, a sheet would show the larger of two numbers.
- An answer is the whole of what the learner wrote in its place: marks beside each other, with nothing of the same kind in front and a blank behind, seen along the line that the answer is on. No mark counts for two values. Otherwise the learner could copy 6 strokes, and a sheet that reads only every other stroke would call that half of 6.
- The answer can't be read from marks that are given or printed. Otherwise a sheet could print one more stroke behind the given ones and call the whole row the answer to "one more".
- A value has only one word. If "yes" could be written as any prime number, the 17 in the question could be the yes to "is 17 prime?", and nobody would have to test it.

So an untouched question doesn't count as answered, and a DAG that covers a task teaches something, unless the task accepts an answer without any values (`Covers.teaches`). These limits don't stop every trick. Two are known to remain:

- **The answer can lie inside a larger figure.** Only the squares in line with the answer are checked, and not those beside it. With "under two strokes side by side, write a stroke", a row of strokes grows into a triangle, and one diagonal of it is half as long as the row. So a sheet that reads that diagonal has half of 6. The learner does the work, about a quarter of the square of the number in steps, but nobody teaches them where the answer is. Forbidding marks beside an answer would also forbid a long multiplication, where the lines above the answer are digits too.
- **A notation can carry a table.** This is described under [facts in a notation](#facts-in-a-notation).

How much a DAG has to teach still depends on the notation. If a sheet puts a printed stroke behind the given ones, the learner only has to copy strokes to answer "one more". And two rows of strokes laid end to end are already their sum. That is a way of writing that makes adding easy, and not a trick. The price is that every number takes that many strokes.

Any tasks can be asked with any notations, on any sheets that keep the values apart (`Asks.any`). That doesn't mean that a DAG can cover them. If 0 is written as nothing, nobody can answer 3 − 3. Some usual ways of asking can't be written down yet:

- more than one printed mark, such as "=" and "+" together, or "yes" and "no" to circle;
- a value whose marks don't lie on one line, such as dots in rows. A mark can be anything, though, also a whole clock face;
- adding to a row that is given, such as "make one more stroke here";
- decimal numbers under each other with their points aligned, unless a mark of its own fills the empty places.

**Values in two notations.** A DAG may teach other notations as well. The learner then rewrites on the page, with steps that some skill teaches, so the rewriting has to be learned. Without this, a DAG could take numbers in prime factors for primality and in decimal for addition, and make both easy without ever teaching the factoring. If the values in two tasks, or in a question and its answer, never need to be the same thing, the tasks can list them as two kinds, each with its own notation. A learner who reads clock faces and answers in digits then does not have to learn to draw clock faces.

**A good notation is a real improvement.** The best choice depends on what the tasks ask a DAG to cover. Numbers written as prime factors make primality easy and addition hard, and tasks that include both show it. Strokes make "one more" easy to learn, because copying strokes and adding one takes the same two rules for any number. But the work grows with the number. In Lean, a DAG with one sign for each number and a DAG that copies strokes both cover "one more" up to 3. [Strokes and digits](../../../src/lean/Controls/Tallies.lean)

### Facts in a notation

This part is tentative. A notation may show facts about the value it writes. If "is this prime?" is the only task, a DAG may write 17 as "17, prime". Prime factors do the same, because 17 is then a single factor and 15 is two. In both cases somebody who already knew the answer wrote the number, and in both cases a learner who has to write a sum in that notation has to find out whether it is prime. So a rule against the first would also rule out the second. The learner of such a DAG can do the listed task. They can't tell whether a number is prime when they meet it as digits, but that is a different task, and it gives the digits.

What a learner has to put together depends on how the tasks list the values. Each value is written separately. If the task gives the digits 1 and 7, no notation can show that 17 is prime. If it gives 7, 8 and a plus sign, nothing on the page shows that 15 is the answer.

But one value can be written with its whole row of a table, and the other as a place in that row. For "does 3 divide 12?", write 12 as eight marks that say yes or no for 2 to 9, followed by a mark for 12 itself. Write 3 as a mark in the second place of a row. With one under the other, the learner only copies what stands over the mark, and nobody teaches dividing. This works for the small divisors in our [example](../../../examples/grade4-arithmetic/Divisibility.lean), because such a table has only eight places. It is the same concession as "17, prime", but it goes much further. Two things hold it back. A learner who has to write a number in that notation has to work out the table, and a learner who meets the number as digits can't use it. So a list of tasks where numbers are also answers of the same kind, or are worked with further, is harder to trick than a single task. Whether that is enough is open. Until then, a DAG that looks better only because its notation carries facts about the answers shouldn't be trusted.

If it gives the whole expression 7 + 8 as one value, a notation can write the result beside it, and a DAG that uses this notation has not taught adding, because the tasks don't ask for it. So whoever writes the tasks decides what has to be learned when they decide which values a question gives, and which values are of the same kind. If the answer to "one more" is a kind of its own, a DAG can write the answer 8 as seven strokes, and then the learner only copies.

### The Grade 4 tasks

All 22 can be asked in this way, and every given value can be read in its place. An expression is given as its numbers, signs and brackets from left to right, as usual. So the learner has to find out which operation comes first. A mixed number is given as three numbers, and nothing says that two of them are multiplied. These sheets are plain, with everything in one line. They show that the tasks can be asked, not that a DAG teaches them. [Grade 4 sheets](../../../examples/grade4-arithmetic/Grade4Sheets.lean)

### What the author still has to justify

The author chooses where the values go, and a good place can make a method easier to learn, as columns do for addition. It counts in the DAG's favor. The places are the same for every question of a task, so they can't depend on the answer.

## What the learner must observe

The learner sees only the page. Tasks are done with every skill mastered, and nothing on the side says which task is meant. If two questions look the same, some finished page has to be a right answer to both, also if they belong to two tasks (`same_page` in [Learner.lean](../../../src/lean/Learner.lean)). If each question has only one right answer, that means that questions with different answers must look different. A sheet that shows \(1/2\) and \(1/2\) for adding and shows the same for subtracting has no such page, so the sheets of a valid DAG have to show which is asked. The learner's cues can then tell the two apart. [Distinctions required by use](../responses/ink-observable-distinction.md)

Suppose that several questions look the same to the learner, and a hint is added to tell them apart. A given number of different hints is enough exactly when that many answers, or fewer, include a right answer to every one of the questions. Two questions with no right answer in common need different hints. [Advice](../../../src/lean/Advice.lean)

## What a later user can do with the result

The notation and the places for the answer determine which answer a page shows. A later user may need more. A correct answer can leave a page on which the next task cannot start, and one that commits to a single accepted answer has to serve every later prompt. For example, a chosen prime factor of 6 cannot be both even and equal to 3. If a service evaluates an expression left on the page, the evaluation stays outside the learner's work. A claim that the learner can evaluate it requires an observable response from the learner before that service supplies the answer. Covering a task asks only that it be performed correctly. [Adaptive use](../responses/ink-observable-distinction.md#adaptive-use-of-a-returned-board)
