# Draft mastery DAG for Grade 4 arithmetic

This is a working draft of a mastery DAG for the 22 tasks in [Tasks.lean](Tasks.lean), for an author to revise. Every skill and every edge can be changed. [Diagram](dag.svg)

It covers all 22 tasks, and that is proved ([Covering.lean](Covering.lean)). Every skill is written as rules in Lean ([SkillRules.lean](SkillRules.lean)). A learner who knows only the skill of a task and the skills before it gets every problem of the task right. So does a learner who knows all 32 skills (`grade4_valid`). The proof doesn't say that this is a good DAG. A learner is assumed to be able to count and to read and write numbers.

## Skills

A skill with a task named beside it is enough for that task, together with everything that comes before it.

| Skill | In Lean | What the learner does | Task |
| --- | --- | --- | --- |
| digit sums | `digitSums` | When two digits are to be added, recall their sum, such as 7 + 8 = 15. |  |
| column addition | `columnAddition` | Add column by column from the right, carrying a ten to the next column. Go by the plus sign, and note over each column that it is to be added. | `add` |
| digit differences | `digitDifferences` | Take a digit away from a number up to 18, when the answer is a single digit, such as 15 − 8 = 7. |  |
| subtracting without borrowing | `withoutBorrowing` | Subtract column by column from the right, when no top digit is too small, such as 58 − 23. Above each column, note that nothing was borrowed from it. |  |
| borrowing | `borrowing` | When the top digit is too small, borrow a ten from the next column and note it there. That column then has one less, as in 53 − 28. |  |
| column subtraction | `columnSubtraction` | Subtract any number from one that is at least as large. When a ten has to come from a 0, as in 503 − 128, the 0 becomes a 9, and the ten is borrowed from the column after it. | `subtract` |
| times tables | `timesTables` | Recall the product of two digits, such as 7 × 8 = 56. |  |
| multiplying by one digit | `oneDigit` | Multiply any number by a single digit. In each column, add the carry to the product, write the last digit and carry the rest. |  |
| comparing whole numbers | `comparing` | Compare two numbers from the left, place by place. The first place where the digits differ decides. If none differ, the numbers are equal. | `compare` |
| place value | `placeValue` | Say what a digit is worth: the digit, followed by a zero for each place to its right. The 5 in 4,582 is worth 500. A digit 0 is worth 0. | `place_value` |
| looking over two numbers | `lookingOver` | When two numbers have been copied under each other for a calculation, look over both from the left, digit by digit, to see that they are complete. When a task ends with one number, copy it to the place for the answer. |  |
| rounding | `rounding` | Look at the digit just right of the rounding place. If it is 5 or more, add one to the part that is kept. Fill the places after it with zeros. | `round_to_place` |
| long multiplication | `longMultiplication` | Multiply by each digit of the second number in turn, and add each product in its place to the total so far. | `multiply` |
| long division | `longDivision` | Write zeros after the divisor until it is too large, and then take the zeros away again one by one. Each time, take the divisor away until it doesn't fit any more, and count how often. The counts are the digits of the quotient, and what is left at the end is the remainder. | `divmod` |
| greatest common divisor | `gcd` | Divide one number by the other. Then divide the divisor by what is left, and go on like this until nothing is left. The last divisor is the answer. For 18 and 48: 48 ÷ 18 leaves 12, 18 ÷ 12 leaves 6, and 12 ÷ 6 leaves 0, so it is 6. | `gcd` |
| least common multiple | `lcm` | Divide the first number by the greatest common divisor, and multiply the result by the second number. | `lcm` |
| writing in a line of text | `textLine` | Write a number at the end of a line of text, digit by digit, and keep the place in that line while doing something else. |  |
| listing factors | `factors` | Write 1, then divide by 2, 3 and so on, and write each number that divides. Stop when the quotient is smaller than the number being tried. Then go back down to 1, divide by each number again, and when it divides, write the quotient, unless it is the same number. | `factors` |
| recognizing primes | `primes` | Divide by 2, 3, 4 and so on. Stop when the quotient is smaller than the number being tried: it is prime. If a number divides it before then, it is not prime. | `is_prime` |
| order of operations | `nextOperation` | Read an expression from the left until an operation has a number on both sides. Skip a + or − when × or ÷ comes next. Write down again what was passed. So 2 × 3 + (4 + 5) starts with 2 × 3, not with the parentheses. |  |
| evaluating expressions | `expressions` | Do that operation, write its result in place of it, without parentheses around it, and copy the rest. Repeat until one number is left. | `eval_expr` |
| common denominators | `commonBottoms` | If two fractions have different bottoms, multiply the top and bottom of each by the bottom of the other. |  |
| lowest terms | `lowestTerms` | Divide the top and bottom of a fraction by their greatest common divisor. If the top is 0, the answer is 0/1. | `reduce_fraction` |
| comparing fractions | `comparingFractions` | If the bottoms differ, first give both fractions the same bottom. Then compare the tops. | `compare_fraction` |
| adding fractions | `addingFractions` | If the bottoms differ, first give both fractions the same bottom. Then add the tops, keep the bottom, and write the result in lowest terms. | `add_fraction` |
| subtracting fractions | `subtractingFractions` | If the bottoms differ, first give both fractions the same bottom. Then subtract the tops, keep the bottom, and write the result in lowest terms. | `subtract_fraction` |
| multiplying a fraction by a whole number | `scaling` | Multiply the top by the whole number, keep the bottom, and write the result in lowest terms. | `multiply_fraction_whole` |
| mixed number to improper fraction | `mixedToImproper` | Multiply the whole part by the bottom, add the top, and keep the bottom. | `mixed_to_improper` |
| improper fraction to mixed number | `improperToMixed` | Divide the top by the bottom. The quotient is the whole part, and the remainder goes over the same bottom, even if it is 0 or the fraction could be reduced: 10/4 is 2 2/4, and 12/4 is 3 0/4. | `improper_to_mixed` |
| fraction to decimal | `fractionToDecimal` | For tenths, put the point before the last digit of the top. For hundredths, put it before the last two. Write zeros in front so that a digit always stands before the point, and keep zeros at the end: 5/10 is 0.5, 5/100 is 0.05 and 50/100 is 0.50. | `fraction_to_decimal` |
| decimal to fraction | `decimalToFraction` | Write the digits without the point over 10 or 100, then put the fraction in lowest terms. | `decimal_to_fraction` |
| comparing decimals | `comparingDecimals` | If one of the decimals has only one digit after the point, write a zero after it. Then compare them as if the points were not there. | `compare_decimal` |

## Edges

Each row says that the first skill is mastered before the second is learned. A skill also comes after everything that comes before its own prerequisites, and those edges are not listed.

Most of the first skills have rules that the second one uses, or that a task needs further on. The proof depends on that. The other edges are judgments about what plausibly helps a learner, and nothing here proves them. Two of them describe something that the learner can do only with a skill that isn't here yet.

| Learn first | Then | Why |
| --- | --- | --- |
| digit sums | column addition | The digits of each column are added this way. |
| digit sums | digit differences | 15 − 8 can be found by asking what goes with 8 to make 15. That takes a skill that isn't here yet. |
| column addition | subtracting without borrowing | Working from the right in columns is familiar. The rules for subtracting don't use this, but long division uses both. |
| digit differences | subtracting without borrowing | The digits of each column are taken away this way. |
| subtracting without borrowing | borrowing | The learner already checks each digit and notes what was borrowed, so the only new thing is what to do when a digit is too small. |
| borrowing | column subtraction | The learner already knows when to borrow, so the only new thing is what to do with a 0. |
| column addition | times tables | A product that is not yet known can be found from a known one: 6 × 7 is 5 × 7 plus 7. That takes a skill that isn't here yet. |
| times tables | multiplying by one digit | The digit of each column is multiplied this way. |
| place value | rounding | The zeros in a rounded number keep the other digits worth what they were. |
| column addition | rounding | Rounding 3,960 up to the nearest hundred adds one to 39, which carries. |
| looking over two numbers | rounding | The two numbers of that addition are looked over before the sign is written. |
| multiplying by one digit | long multiplication | The number is multiplied by each digit this way. |
| comparing whole numbers | long multiplication | The learner compares what is left of the second number with 0, to see when to stop. |
| looking over two numbers | long multiplication | The two numbers of each multiplication and addition are looked over before the sign is written. |
| column subtraction | long division | The divisor is taken away again and again, and that can take borrowing from a 0. |
| comparing whole numbers | long division | The learner has to see whether the divisor still fits. |
| looking over two numbers | long division | The two numbers of each subtraction and addition are looked over before the sign is written. |
| long division | greatest common divisor | Every step is a division, so the learner can follow which two numbers come next. |
| greatest common divisor | least common multiple | The product counts what both numbers share twice. Dividing one of them by it first takes that out once. |
| long multiplication | least common multiple | The last step is a product, and both numbers can have several digits. |
| long division | writing in a line of text | The tasks with a line of text divide, and the learner has to keep the place in the line meanwhile. |
| writing in a line of text | listing factors | The factors are written one after the other. |
| listing factors | recognizing primes | It is nearly the same search, and one factor is enough to decide. The rules for primes don't use the ones for listing. |
| writing in a line of text | order of operations | The learner writes the numbers that they pass. |
| order of operations | evaluating expressions | The learner can see which operation is next, and attention stays on doing it. |
| long multiplication | evaluating expressions | An expression can have products. |
| long multiplication | common denominators | The bottoms can have two digits, as in 5/12 and 7/18. |
| greatest common divisor | lowest terms | The top and bottom are divided by it. |
| common denominators | comparing fractions | With the same bottom, only the tops matter. |
| common denominators | adding fractions | It turns the problem into one with the same bottom. |
| lowest terms | adding fractions | Only the adding is new, and tidying up the answer is not. |
| common denominators | subtracting fractions | It turns the problem into one with the same bottom. |
| lowest terms | subtracting fractions | Only the subtracting is new, and tidying up the answer is not. |
| long multiplication | multiplying a fraction by a whole number | The top and the whole number can both have two digits. |
| lowest terms | multiplying a fraction by a whole number | Only the multiplying is new, and tidying up the answer is not. |
| long multiplication | mixed number to improper fraction | The whole part is multiplied by the bottom. |
| long division | improper fraction to mixed number | The whole part and the new top are the quotient and remainder of a division. |
| place value | fraction to decimal | A place is worth a tenth of the one to its left, and this goes on after the point. |
| place value | decimal to fraction | The places after the point are tenths and hundredths, and the last one gives the bottom. |
| lowest terms | decimal to fraction | Only reading the decimal as a fraction is new, and tidying up the answer is not. |
| place value | comparing decimals | A zero at the end, after the point, does not change what the other digits are worth. |
| comparing whole numbers | comparing decimals | Once both have two digits after the point, the digits are compared as whole numbers. |

## How the rules fit together

Most tasks take several calculations, and the rules also say how to write these one below the other. A note over each calculation says what to do next, and the numbers are copied to the next one. [Phases.lean](Phases.lean) lists what to do after each note, skill by skill. Most of the rules are about copying numbers, and each note has its own. So every skill that calculates teaches how to copy its two numbers under each other and write the sign.

- **A skill is used as it is.** Dividing is written once, and eleven other skills use it, some of them through another skill. What a later skill adds is where to go on afterwards: "when this division is done, go on with lowest terms" is taught with lowest terms, not with dividing.
- **Expressions and lists of factors go in a line of text** beside the calculations, because they can have any length. A learner who only ever divides has no such line. So keeping the place in it during a division is taught with *writing in a line of text*, and during a multiplication with *evaluating expressions*.
- **Small choices decide whether skills get in each other's way.** The digit sums go by a note over each column that it is to be added. If they looked only at two digits, one above the other, a learner could start adding in the middle of a subtraction (`loose_adds` in [Together.lean](Together.lean)). A borrowed ten also looks different from a carried ten.

The proofs for the tasks are in [WholeNumbers.lean](WholeNumbers.lean), [Fractions.lean](Fractions.lean), [Decimals.lean](Decimals.lean), [Factors.lean](Factors.lean) and [Expressions.lean](Expressions.lean). Each one names the skills whose rules it uses, and holds whatever other skills there are, as long as those are written as phases too and use the calculations that are already here. So when such a skill is added, these proofs stay as they are. There are two limits:

- A skill with a new kind of rule, such as another calculation in columns, takes more proof. It has to be shown that its rules and the ones here don't get in each other's way ([Following.lean](Following.lean)).
- Where to go on after a division is noted with a single digit, and all ten are in use. A new skill that divides would need a second digit there.

## Choices to reconsider

- **Greatest common divisor.** Dividing again and again is quick, but it doesn't show what a greatest common divisor is, or why the method works. Listing the factors of the smaller number, and testing them from the largest down, shows what it is.

  These numbers are calculated, not proved, and count a known division or factor as one step. Finding it for a fraction with numbers up to 48 takes about 3 divisions on average with repeated division, against about 7 with listing. For sums of fractions with bottoms up to 20, where the bottoms are multiplied, it takes about 4 against 17. Teaching listing first on small numbers, and then a quicker way, is worth considering.
- **Common denominators.** Multiplying by the other bottom always works and needs few rules. Using the least common multiple keeps the numbers smaller, but it takes more rules and doesn't save work. For sums with bottoms up to 20, it takes about as many products and between 1 and 4 more divisions on average, depending on which divisions are counted. That includes putting the answer in lowest terms, and one sum in four has the same bottoms to begin with. These counts are calculated, not proved.
- **Comparing fractions.** The bottoms don't have to be worked out, because only the tops are compared: for 3/8 and 2/5 it is enough to compare 3 × 5 with 2 × 8. That takes 2 products, against 3 with a common bottom. But it is a new procedure to learn, and it is often taught as a trick that hides why it works. Common denominators are needed for adding anyway.
- **Dividing.** The learner finds each digit of the quotient by taking the divisor away again and again, up to nine times. Estimating the digit would take fewer calculations, but it needs more rules. Dividing by one digit could also come first, as a skill of its own. It never takes borrowing from a 0, because a one-digit divisor is only ever fitted into a number below 90, and subtracting from a number below 100 never calls for that ([`below_hundred`](Subtracting.lean)).
- **Listing factors.** Writing only the small factors on the way up keeps the list in order from the start. But it takes nearly twice as many divisions as writing both factors at once and sorting them afterwards.
- **Quick divisibility tests.** A divisor is always tested by dividing. Seeing from the last digit that 2 or 5 divides a number would save many divisions.
- **What fractions and decimals mean.** The skills only say how to calculate. None of them teaches that 3/8 is 3 of 8 equal parts, or why 3/8 equals 6/16, because no task asks for it.
- **Tables.** Digit sums and times tables are each one skill here, though each holds many separate facts. They could be split into smaller skills.
- **Writing in a line of text.** This skill waits for long division only because it teaches how to keep the place in the line while dividing. Writing a number there takes no division.

## Checking a change

After a change, run `make` in the root of the repository to check the proof. Then run `python3 check-dag.py` in this directory. It checks that the tables above have the same skills, edges and tasks as the Lean files, and that no listed edge already follows from the others. Then it redraws the diagram, if Graphviz's `dot` is installed.
