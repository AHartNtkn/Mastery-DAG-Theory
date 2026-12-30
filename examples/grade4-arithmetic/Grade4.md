# Grade 4 arithmetic in Lean

[Tasks.lean](Tasks.lean) specifies the 22 [frozen Grade 4 benchmark tasks](../../benchmarks/grade4_tasks.py) independently of their methods. [Methods.lean](Methods.lean) proves each named method correct on its full contract domain, using the column procedures in [Arithmetic.lean](Arithmetic.lean). [Examples.lean](Examples.lean) checks representative answers for every task, including `5/100 → 0.05`, `10/100 → 0.10`, and `8/6 → (1, 2, 6)`.

Expression inputs are supplied as parsed, ordered syntax trees. Their shape retains grouping, operand order, and precedence. Decimal values retain one or two fractional digits, including leading and trailing zeros in that field. Fractions retain their displayed numerator and denominator. Both GCD and LCM take positive integers, as the frozen benchmark's `verify_suite` explicitly requires.

The methods are Lean functions. They show that the tasks can be solved, and they are not skills.

## DAGs

[DAG.md](DAG.md) describes a draft mastery DAG with 32 skills for all 22 tasks, for an author to revise. [SkillRules.lean](SkillRules.lean) gives the rules of each skill, and [Covering.lean](Covering.lean) proves that the DAG covers the tasks: each comes out right with only its skill and the skills before it, and also with everything mastered.

[ColumnAddition.lean](ColumnAddition.lean), [Multiplying.lean](Multiplying.lean) and [Divisibility.lean](Divisibility.lean) give small mastery DAGs and prove that each covers its task. They do not say which DAG is better.

[Subtracting.lean](Subtracting.lean) gives the rules of column subtraction with borrowing, and proves that they lead to the right answer for numbers of any length. [Together.lean](Together.lean) proves that column addition, column subtraction and multiplying by one digit don't get in each other's way. [Adding.lean](Adding.lean) proves that every addition comes out right with those rules. [Dividing.lean](Dividing.lean) gives rules for long division that use the subtraction rules as they are, and proves that every division comes out right. [Phases.lean](Phases.lean) gives rules for tasks that take several calculations. A task can use another one as a step, such as lowest terms, which uses the greatest common divisor. That each of these tasks comes out right is proved in [WholeNumbers.lean](WholeNumbers.lean), [Fractions.lean](Fractions.lean), [Decimals.lean](Decimals.lean), [Factors.lean](Factors.lean) and [Expressions.lean](Expressions.lean). Dividing has other rules there than in Dividing.lean, so that it can be a step of other tasks. Both find each digit of the quotient by taking the divisor away until it doesn't fit any more, not by estimating.

## How the tasks are written

[Suite.lean](Suite.lean) gives all 22 frozen tasks typed mathematical inputs and answers. [Grade4Sheets.lean](Grade4Sheets.lean) gives one [notation](../../docs/research/results/writing-tasks.md) for all of them, with ordinary digits and signs, and proves that each question and each answer can be read in only one way. A DAG can use other notations. The examples of column addition, subtraction, multiplying by one digit and divisibility each have their own.

## Build

Use Lean 4.35.0. In the root of the repository, run:

```sh
make
```

This checks the library and the examples, and that no proof is left open or rests on an extra axiom. After a change, it checks only what depends on it. Put `lean` on `PATH` or set `LEAN` to its executable path.
