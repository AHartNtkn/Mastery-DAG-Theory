# Grade 4 arithmetic in Lean

[Tasks.lean](Tasks.lean) specifies the 22 [frozen Grade 4 benchmark tasks](../../benchmarks/grade4_tasks.py) independently of their methods. [Methods.lean](Methods.lean) proves each named method correct on its full contract domain, using the column procedures in [Arithmetic.lean](Arithmetic.lean). [Examples.lean](Examples.lean) checks representative answers for every task, including `5/100 → 0.05`, `10/100 → 0.10`, and `8/6 → (1, 2, 6)`.

Expression inputs are supplied as parsed, ordered syntax trees. Their shape retains grouping, operand order, and precedence. Decimal values retain one or two fractional digits, including leading and trailing zeros in that field. Fractions retain their displayed numerator and denominator. Both GCD and LCM take positive integers, as the frozen benchmark's `verify_suite` explicitly requires.

The methods are Lean functions. They show that the tasks can be solved, and they are not skills.

## DAGs

[DAG.md](DAG.md) is a draft mastery DAG for all 22 tasks, for an author to revise.

[ColumnAddition.lean](ColumnAddition.lean), [Multiplying.lean](Multiplying.lean) and [Divisibility.lean](Divisibility.lean) give small mastery DAGs and prove that each covers its task. They do not say which DAG is better.

[Subtracting.lean](Subtracting.lean) gives the rules of column subtraction with borrowing, and proves that they lead to the right answer for numbers of any length. [Together.lean](Together.lean) proves that column addition, column subtraction and multiplying by one digit, learned one after the other, don't get in each other's way. A learner who also knows the digit sums and column addition still gets every subtraction and every multiplication right, and after learning those, they add just as before.

## Worksheets

[Suite.lean](Suite.lean) gives all 22 frozen tasks typed mathematical inputs and answers. [Displays.lean](Displays.lean) says where each printed mark of a question stands, and proves that the printed sheet of a task determines its question. The sheets of \(1/2+1/2\) and \(1/2-1/2\) are the same board, so nothing on them says which of the two is asked.

[InkSuiteSheets.lean](InkSuiteSheets.lean) gives every task except listing all factors a question sheet and a place for its answer, written in the notations of [InkSuiteContent.lean](InkSuiteContent.lean). An answer is read as written text. The file names the help that the sheets give a learner.

Addition can also be set in [decimal columns](InkAdditionWorksheet.lean) or in [tally marks](InkTallyAddition.lean). In decimal numerals no layout lets a learner add by doing nothing.

## Build

Use Lean 4.35.0. In the root of the repository, run:

```sh
make
```

This checks the library and the examples, and that no proof is left open or rests on an extra axiom. After a change, it checks only what depends on it. Put `lean` on `PATH` or set `LEAN` to its executable path.
