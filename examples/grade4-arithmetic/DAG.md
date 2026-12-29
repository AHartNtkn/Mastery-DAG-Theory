# Draft mastery DAG for Grade 4 arithmetic

This is a working draft of a mastery DAG for the 22 tasks in [Tasks.lean](Tasks.lean), for an author to revise. Every skill and every edge can be changed. [Diagram](dag.svg)

It is meant to cover all 22 tasks. That is judged by reading through the skills, and it isn't proved in Lean. A learner is assumed to be able to count and to read and write numbers.

## Skills

A skill with a task named beside it is meant to be enough for that task, together with everything that comes before it.

| Skill | What the learner does | Task |
| --- | --- | --- |
| digit places | Point to the digit in a named place, such as the hundreds digit of 4,582. A place to the left of the number counts as 0. |  |
| place value | Say what a digit is worth: the digit, followed by a zero for each place to its right. The 5 in 4,582 is worth 500. A digit 0 is worth 0. | `place_value` |
| compare whole numbers | Compare two numbers from the left, place by place. The first place where the digits differ decides. If none differ, the numbers are equal. | `compare` |
| digit sums | When two digits are to be added, recall their sum, such as 7 + 8 = 15. |  |
| column addition | Line up the places and add column by column from the right, carrying a ten to the next column. | `add` |
| rounding | Look at the digit just right of the rounding place. If it is 5 or more, add one to the part that is kept. Fill the places after it with zeros. | `round_to_place` |
| digit differences | Take a digit away from a number up to 18, when the answer is a single digit, such as 15 − 8 = 7. |  |
| subtracting without borrowing | Subtract column by column from the right, when no top digit is too small, such as 58 − 23. Above each column, note that nothing was borrowed from it. |  |
| borrowing | When the top digit is too small, borrow a ten from the next column and note it there. That column then has one less, as in 53 − 28. |  |
| column subtraction | Subtract any number from one that is at least as large. When a ten has to come from a 0, as in 503 − 128, the 0 becomes a 9, and the ten is borrowed from the column after it. | `subtract` |
| times tables | Recall the product of two digits, such as 7 × 8 = 56. |  |
| adding a carry | Add a number up to 8 to a product, such as 56 + 7 = 63. |  |
| multiplying without carrying | Multiply a number by a single digit, column by column from the right, when every product is below 10, such as 32 × 3. |  |
| writing down a sum | When a column makes 10 or more, write the last digit and carry the rest: for 63, write 3 and carry 6. |  |
| multiplying by one digit | Multiply any number by a single digit. In each column, add the carry to the product, then write down the sum. At the end, write the last carry in front. |  |
| multiplying by 10 and 100 | Multiply by 10, 100 and so on by writing zeros at the end. |  |
| long multiplication | Multiply by each digit of the second number, write each product in its place, and add them. | `multiply` |
| fitting a one-digit divisor | Find how many times a single digit fits into a number, when the answer is from 0 to 9, and what is left over. 8 fits into 59 seven times, because 56 is the largest multiple of 8 that isn't too big, and 3 is left. |  |
| dividing by one digit | Divide any number by a single digit. Bring down one digit at a time, fit the divisor, and write the quotient digit. What is left at the end is the remainder. |  |
| fitting a larger divisor | Do the same with a divisor such as 26. Round the divisor and estimate the digit from the first digits, starting at 9 if the estimate is larger. Multiply, and adjust the digit if the product is too big or too much is left. |  |
| long division | Divide in the same way by a divisor of any size. | `divmod` |
| order of operations | Find the operation to do next. Start inside the innermost parentheses. There, and then outside them, × and ÷ come first, from left to right, and then + and −, from left to right. |  |
| evaluating expressions | Do the operation that comes next, write its result in place of it, and repeat until one number is left. | `eval_expr` |
| quick divisibility tests | See from the digits what divides a number: 2 if the last digit is even, 5 if it is 0 or 5, 10 if it is 0, and 3 or 9 if it divides the sum of the digits. |  |
| testing a divisor | Decide whether one number divides another. Use a quick test if there is one. Otherwise divide and see whether the remainder is 0. |  |
| listing factors | Divide by 1, 2, 3 and so on. When one divides the number, write down both it and the quotient. Stop when the quotient is smaller than the number being tried. Then list all of them in order, writing a repeated one once. | `factors` |
| recognizing primes | Divide by 2, 3, 4 and so on. Stop when the quotient is smaller than the number being tried. If one divided the number before that, it is not prime. Otherwise it is prime. | `is_prime` |
| greatest common divisor | Divide one number by the other, then the divisor by the remainder, and so on until the remainder is 0. The last divisor is the answer. | `gcd` |
| least common multiple | Divide one number by the greatest common divisor of the two, then multiply by the other number. | `lcm` |
| meaning of a fraction | Read 3/8 as 3 of 8 equal parts of a whole, so that 8/8 is one whole. |  |
| equal fractions | Multiply the top and bottom of a fraction by the same digit, other than 0, to get an equal fraction, such as 3/8 = 6/16. |  |
| lowest terms | Divide the top and bottom of a fraction by their greatest common divisor. If the top is 0, the answer is 0/1. | `reduce_fraction` |
| common denominators | Give two fractions with different bottoms the same bottom, by multiplying the top and bottom of each by the bottom of the other. |  |
| comparing fractions | If the bottoms differ, first give both fractions the same bottom. Then compare the tops. | `compare_fraction` |
| fractions with the same bottom | Add or subtract the tops and keep the bottom, as in 3/8 + 2/8 = 5/8. |  |
| adding fractions | If the bottoms differ, first give both fractions the same bottom. Then add, and write the result in lowest terms. | `add_fraction` |
| subtracting fractions | If the bottoms differ, first give both fractions the same bottom. Then subtract, and write the result in lowest terms. | `subtract_fraction` |
| multiplying a fraction by a whole number | Multiply the top by the whole number, keep the bottom, and write the result in lowest terms. | `multiply_fraction_whole` |
| improper fraction to mixed number | Divide the top by the bottom. The quotient is the whole part, and the remainder goes over the same bottom, even if it is 0 or the fraction could be reduced: 10/4 is 2 2/4, and 12/4 is 3 0/4. | `improper_to_mixed` |
| mixed number to improper fraction | Multiply the whole part by the bottom, add the top, and keep the bottom. | `mixed_to_improper` |
| decimal places | Read the digits after the point: one digit counts tenths, and two digits count hundredths. A zero at the end, after the point, does not change the value. |  |
| fraction to decimal | For tenths, put the point before the last digit of the top. For hundredths, put it before the last two. Write zeros in front so that a digit always stands before the point, and keep zeros at the end: 5/10 is 0.5, 5/100 is 0.05 and 50/100 is 0.50. | `fraction_to_decimal` |
| decimal to fraction | Write the digits without the point over 10 or 100, then put the fraction in lowest terms. | `decimal_to_fraction` |
| comparing decimals | Give both decimals two digits after the point, then compare them as if the point were not there. | `compare_decimal` |

## Edges

Each row says that the first skill is mastered before the second is learned. A skill also comes after everything that comes before its own prerequisites, and those edges are not listed.

An edge marked **draft** is a judgment about what plausibly helps a learner, with the reason given. It becomes **proved** when there is a proof that mastering the first skill helps with the second, with everything known that comes before the second here. That proves neither the reason given in the table nor that it was a good idea to teach the two as separate skills.

Seven edges are proved, by a [draft test for an edge](../../docs/research/results/dag-comparison.md#a-tentative-test-for-an-edge): the three from digit differences to column subtraction, and the four from times tables, adding a carry and writing down a sum to multiplying by one digit. Whether an edge helps depends only on what the learner knows before the later skill. So [ColumnsDraft.lean](ColumnsDraft.lean) writes down column subtraction, multiplying by one digit and the ten skills that come before them here. Nothing else in this DAG can change the result. The learner can't always do the later skill's questions without the earlier one, even though they can already add, because the rules written for the later skill leave out what the earlier one teaches. Many ways of cutting a procedure into steps would give edges like these, so they are no evidence that these are good steps. Comparing DAGs gives some evidence for the steps after the digit differences and the times tables. It is described below, for a learner who can't add yet. The proofs hold for the rules and questions written down there. In them:

- **Digit sums go by a note that the column is to be added.** The learner copies this note from the plus sign over each column. It stands for remembering that this is an addition. In [ColumnAddition.lean](ColumnAddition.lean) the digit sums look only at two digits, one above the other. A learner with that habit can start adding in the middle of a subtraction. They still get the right answer, but learning to subtract costs more: 16 instead of 13 on 8 − 3 without borrowing, and 21 instead of 16 on 20 − 1 with borrowing. The note has a price too: learning the digit sums costs 300 instead of 200, and column addition gets 11 more rules. These costs are calculated on a few questions, not proved.
- **In an addition, the last carried 1 is written in front only after a column that was added.** A multiplication such as 7 × 2 = 14 can end with a carried 1 too. In a multiplication, the last carry is written in front only next to the line under the leftmost digit. That works because additions are written without a line here. If they had one, the learner would need another sign that this is a multiplication. So a learner who always gets the additions practiced there right still does after learning to subtract and to multiply, which is proved.
- **A borrowed ten looks different from a carried ten.** If both are a small 1 over the column, the learner has to tell them apart in some other way.
- **Subtracting without borrowing is practiced only on single digits.** The learner writes down four things for each column: what was borrowed from it, what is left of the top digit, what the bottom digit is taken from, and the answer.
- **The learner multiplies by a digit from 2 to 9.** They also write down and add a carry of 0. A product of 0 with a carry of 1 makes 1, and writing that down is learned together with the sums of 10 or more. Multiplying without carrying is practiced on two-digit numbers, and multiplying by one digit on numbers from 10 to 109.
- **No earlier skill teaches another way.** 53 − 28 can also be done by asking what goes with 28 to make 53, and 32 × 3 by adding 32 three times. If a skill before these taught that, the later skill's questions could be answered in another way. The edges could still help with what the later skill teaches, but that would need a new proof.

That column addition can be mastered with these rules was only checked by running them on 38 questions. The proofs don't depend on it.

Four other edges are proved not to help with the rules and questions written there, because the learner never uses a rule for addition in the later skill. That is a result about those rules, and not about the topics. Other rules for the same skill can give an edge. The four stay here as judgments:

- **Column addition → subtracting without borrowing.** The reason is that working in columns from the right is familiar. The rules don't say that by themselves. If addition and subtraction share a rule for starting in the units column, the edge does help, because the shared rule isn't new any more: subtracting then costs 378 instead of 379. But it costs only 301 without the shared rule, because that rule is one more step in every question.
- **Digit sums → digit differences.** Digit differences are recalled here, so the digit sums are never used, and the test is right to reject the edge. The reason in the table describes something else that the learner can do: turn 15 − 8 into "8 and what makes 15?". That is a skill of its own, and this DAG doesn't have it yet. With it, the digit sums would have a use.
- **Column addition → times tables.** The same holds here. Finding 6 × 7 from 5 × 7 is also a skill of its own, and the times tables written there are only recalled.
- **Digit sums → adding a carry.** Here 56 + 7 = 63 is recalled as one fact. A learner can also find it from 6 + 7 = 13, and then this edge does help. But a two-digit multiplication then takes about 22 steps instead of 12. So this is at best a tradeoff, and the draft keeps recalling the sum.

These costs are calculated, not proved.

[SubtractingEffort.lean](SubtractingEffort.lean) and [MultiplyingEffort.lean](MultiplyingEffort.lean) also compare teaching each of the two procedures in these steps with teaching its rules at once. For multiplying, the steps cost less to learn and the maximum load is no higher. For subtracting, the maximum load is lower, and which one costs less isn't proved. That is for a learner who has mastered the differences or the times tables first, and can't add yet.

For the same learner, [WritingSumsEffort.lean](WritingSumsEffort.lean) proves that it is better to learn writing down a sum before multiplying by one digit than along with it. That holds whichever questions the other DAG uses. The rules are the same, and the total is lower by at least 870. By calculation, the times tables and the four skills for multiplying by one digit cost 1287 on two-digit numbers, instead of 2615 without this skill. The maximum load stays 11. The measure [favors small skills with short questions in general](../../docs/research/results/dag-comparison.md#a-tentative-definition-of-effort), so that alone is no reason for a split. The reason here is that it is easy to write the 6 and carry the 3 by mistake. This way the learner can get that right before they also have to keep track of a whole multiplication. Column addition already teaches a part of this, since the learner writes 5 and carries 1 for 15. The rules written here don't share that part, so it is counted twice.

[Carrying.lean](../../src/lean/Carrying.lean) proves in general when an edge from a small DAG also helps in a larger one.

| Learn first | Then | Why it could help | Status |
| --- | --- | --- | --- |
| digit places | place value | The learner can find the digit at once and only has to work out what it is worth. | draft |
| digit places | compare whole numbers | Comparing goes place by place, so the learner has to match up the same places in both numbers. | draft |
| digit places | column addition | The columns are the places, so lining the numbers up takes no thought. | draft |
| place value | decimal places | A place is worth a tenth of the one to its left, and this goes on after the point. | draft |
| digit sums | column addition | With the sums known, the only new things are the columns and the carry. | draft |
| digit sums | digit differences | 15 − 8 can be found by asking what goes with 8 to make 15. That takes a skill that isn't here yet. | draft |
| place value | rounding | The zeros in a rounded number keep the other digits worth what they were. | draft |
| place value | multiplying by 10 and 100 | Each digit moves to a place where it is worth 10 or 100 times as much, which is what the zeros do. | draft |
| column addition | rounding | Rounding 3,960 up to the nearest hundred adds one to 39, which carries. | draft |
| column addition | subtracting without borrowing | Working from the right in columns is familiar. | draft |
| column addition | times tables | A product that is not yet known can be found from a known one: 6 × 7 is 5 × 7 plus 7. That takes a skill that isn't here yet. | draft |
| times tables | quick divisibility tests | The learner can see at once whether a small sum of digits is a multiple of 3 or 9. | draft |
| digit differences | subtracting without borrowing | With the differences known, the only new things are the columns and the notes above them. | proved |
| subtracting without borrowing | borrowing | The learner already checks each digit and notes what was borrowed, so the only new thing is what to do when a digit is too small. | proved |
| borrowing | column subtraction | The learner already knows when to borrow, so the only new thing is what to do with a 0. | proved |
| digit sums | adding a carry | 56 + 7 starts with 6 + 7 = 13, unless the sum is recalled at once. | draft |
| times tables | multiplying without carrying | With the products known, the only new things are the columns. | proved |
| adding a carry | multiplying by one digit | In 27 × 8 the learner has to add 5 to 16. With such sums known, that is no longer new. | proved |
| multiplying without carrying | multiplying by one digit | The columns are familiar, so the new things are fitting in the carries and writing the last one in front. | proved |
| writing down a sum | multiplying by one digit | The learner already knows which digit of 63 to write and which to carry, so attention can stay on the columns. | proved |
| multiplying by one digit | long multiplication | Each line of a long multiplication is one of these. | draft |
| multiplying by one digit | fitting a larger divisor | Trying a digit means multiplying the divisor by it. | draft |
| multiplying by 10 and 100 | long multiplication | The line for the tens digit is a multiplication by one digit with a zero at the end. | draft |
| times tables | fitting a one-digit divisor | The multiples of the divisor are known, so the learner only has to pick one. | draft |
| compare whole numbers | fitting a one-digit divisor | The learner has to see whether a product is too big, and whether what is left is smaller than the divisor. | draft |
| borrowing | fitting a one-digit divisor | What is left over is easy to find, as in 53 − 48. It never takes borrowing from a 0. | draft |
| fitting a one-digit divisor | dividing by one digit | Every quotient digit is found this way, so the only new thing is bringing down digits. | draft |
| fitting a one-digit divisor | fitting a larger divisor | To estimate how often 26 fits into 103, the learner sees how often 3 fits into 10. | draft |
| rounding | fitting a larger divisor | 26 is close to 30, so the first estimate is usually right or off by one. | draft |
| column subtraction | fitting a larger divisor | Finding what is left over can take borrowing from a 0, as in 103 − 78. | draft |
| dividing by one digit | long division | Bringing down digits is familiar, so attention can stay on the larger divisor. | draft |
| fitting a larger divisor | long division | Every quotient digit is found this way. | draft |
| dividing by one digit | testing a divisor | The learner can already divide, so the only new thing is what a remainder of 0 means. | draft |
| quick divisibility tests | testing a divisor | The learner is taught to use a quick test instead of dividing, and only someone who has one can practise that. | draft |
| testing a divisor | listing factors | Every number that is tried is tested this way. | draft |
| long division | listing factors | For a larger number, some of the numbers to try have two digits. | draft |
| listing factors | recognizing primes | It is nearly the same search. It starts at 2, and one factor is enough to decide. | draft |
| long division | greatest common divisor | Division takes little attention, so the learner can follow which two numbers to divide next. | draft |
| long multiplication | least common multiple | The learner can already do the product, so the only new thing is what to divide first. | draft |
| greatest common divisor | least common multiple | Dividing by the greatest common divisor leaves out the part that the two numbers share. | draft |
| order of operations | evaluating expressions | The learner can see which operation is next, and attention stays on doing it. | draft |
| long multiplication | evaluating expressions | Doing a product takes little attention, so the learner doesn't lose the place in the expression. | draft |
| long division | evaluating expressions | The same holds for a quotient. | draft |
| meaning of a fraction | equal fractions | The learner can see why the value stays the same: with twice as many parts, each half as big, twice as many are taken. | draft |
| multiplying by one digit | equal fractions | The products take little attention, so the learner can think about why the value stays the same. | draft |
| equal fractions | lowest terms | Lowest terms undoes a multiplication of the top and bottom by the same number. | draft |
| greatest common divisor | lowest terms | Dividing once by the greatest common divisor is enough. | draft |
| equal fractions | common denominators | Each fraction is replaced by an equal one. What is new is which number to multiply by, and that it can have two digits. | draft |
| long multiplication | common denominators | The bottoms can have two digits, as in 5/12 and 7/18. | draft |
| common denominators | comparing fractions | With the same bottom, only the tops matter. | draft |
| compare whole numbers | comparing fractions | The tops are compared as whole numbers. | draft |
| meaning of a fraction | fractions with the same bottom | 3 eighths and 2 eighths are 5 eighths, so the bottom is not added. | draft |
| column subtraction | fractions with the same bottom | The tops are added or subtracted as whole numbers. | draft |
| common denominators | adding fractions | It turns the problem into one with the same bottom. | draft |
| fractions with the same bottom | adding fractions | Once the bottoms agree, the learner already knows how to add. | draft |
| lowest terms | adding fractions | Only the adding is new, and tidying up the answer is not. | draft |
| common denominators | subtracting fractions | It turns the problem into one with the same bottom. | draft |
| fractions with the same bottom | subtracting fractions | Once the bottoms agree, the learner already knows how to subtract. | draft |
| lowest terms | subtracting fractions | Only the subtracting is new, and tidying up the answer is not. | draft |
| fractions with the same bottom | multiplying a fraction by a whole number | 3 × 2/7 is 2/7 + 2/7 + 2/7, which shows why the bottom stays the same. | draft |
| long multiplication | multiplying a fraction by a whole number | The top and the whole number can both have two digits. | draft |
| lowest terms | multiplying a fraction by a whole number | Only the multiplying is new, and tidying up the answer is not. | draft |
| meaning of a fraction | improper fraction to mixed number | The learner knows that 4 quarters make a whole, so the task is to count the wholes. | draft |
| long division | improper fraction to mixed number | The whole part and the new top are the quotient and remainder of a division. | draft |
| meaning of a fraction | mixed number to improper fraction | The learner knows how many parts each whole gives. | draft |
| long multiplication | mixed number to improper fraction | The whole part is turned into parts by a product, and the parts are then added. | draft |
| meaning of a fraction | decimal places | The learner already knows what a tenth and a hundredth are. | draft |
| decimal places | fraction to decimal | The learner knows that tenths take one digit after the point and hundredths take two. | draft |
| decimal places | decimal to fraction | The number of digits after the point says whether the bottom is 10 or 100. | draft |
| lowest terms | decimal to fraction | Only reading the decimal as a fraction is new, and tidying up the answer is not. | draft |
| decimal places | comparing decimals | The learner knows that 0.5 and 0.50 are equal. | draft |
| compare whole numbers | comparing decimals | Once both have two digits after the point, the digits are compared as whole numbers. | draft |

## Choices to reconsider

- **Greatest common divisor.** Repeated division could be replaced by listing: list the factors of the smaller number, and test them from the largest down until one divides the other number too. Neither method saves a skill, because long division and listing factors are both needed for tasks of their own. These numbers are calculated, not proved, and count a known division or factor as one step:
  - Repeated division is much quicker to use. Putting a fraction with numbers up to 48 in lowest terms takes about 3 divisions on average, against about 7 with listing. For sums of fractions with bottoms up to 20, where the bottoms are multiplied, it takes about 4 against 17.
  - Listing shows what a greatest common divisor is. Repeated division doesn't show why it works, and the [measure of effort](../../docs/research/results/dag-comparison.md#a-tentative-definition-of-effort) doesn't count that.

  The fraction skills use this one often, so repeated division stays for now. Teaching listing first on small numbers, and then repeated division as the quicker way, is worth considering.
- **Common denominators.** Multiplying by the other bottom always works and needs few rules. Using the least common multiple keeps the numbers smaller, but it takes more rules and doesn't save work. For sums with bottoms up to 20, it takes about as many products and between 1 and 4 more divisions on average, depending on which divisions are counted. That includes putting the answer in lowest terms, and one sum in four has the same bottoms to begin with. These counts are calculated, not proved.
- **Comparing fractions.** The bottoms don't have to be worked out, because only the tops are compared: for 3/8 and 2/5 it is enough to compare 3 × 5 with 2 × 8. That takes 2 products, against 3 with a common bottom. But it is a new procedure to learn, and it is often taught as a trick that hides why it works. Common denominators are needed for adding anyway.
- **Dividing.** Dividing by one digit comes before dividing by larger numbers, and it waits for neither multiplying by one digit nor borrowing from a 0. [Subtracting.lean](Subtracting.lean) proves that subtracting from a number below 100 never calls for borrowing from a 0 (`below_hundred`). When a one-digit divisor is fitted and the answer is one digit, the number is always below 90. That the split makes learning cheaper isn't proved. There are also two ways to fit a one-digit divisor, trying digits and recalling the multiples, and the first could be taught before the second.
- **Tables.** Digit sums and times tables are each one skill here, though each holds many separate facts. They could be split into smaller skills.

## Checking a change

After a change, run `python3 check-dag.py` in this directory. It checks that the edges form a DAG, that no listed edge already follows from the others, and that each task is named beside exactly one skill. Then it redraws the diagram, if Graphviz's `dot` is installed.

It doesn't check the proofs. If a new skill comes before column subtraction or multiplying by one digit, or one of the skills before them changes, the proved edges are drafts again until [ColumnsDraft.lean](ColumnsDraft.lean) is changed to match.
