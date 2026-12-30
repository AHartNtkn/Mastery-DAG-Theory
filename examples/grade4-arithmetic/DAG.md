# Draft mastery DAG for Grade 4 arithmetic

This is a working draft of a mastery DAG for the 22 tasks in [Tasks.lean](Tasks.lean), for an author to revise. Every skill and every edge can be changed. [Diagram](dag.svg)

It covers all 22 tasks, and that is proved ([Covering.lean](Covering.lean)). Every skill is written as rules in Lean, in full ([SkillRules.lean](SkillRules.lean)): column addition includes all digit sums, and long division includes the subtractions. What comes before a skill doesn't change what the skill is, only how much of it is still new. So each skill with a task is enough for it by itself (`skill_enough`). For the other thirteen, nothing proves that their parts are complete. A learner who also knows the skills before it gets every problem of the task right too, and so does one who knows all 35 skills (`grade4_valid`). The proof doesn't say that this is a good DAG. A learner is assumed to be able to count and to read and write numbers.

## Skills

A skill with a task named beside it is enough for that task. The descriptions say what is new in each skill. The rest is in the skills that are a part of it (`whole` in [SkillRules.lean](SkillRules.lean)).

| Skill | In Lean | What the learner does | Task |
| --- | --- | --- | --- |
| adding one | `addingOne` | Add 1 to a number, or 10, 100 or 1,000. When a 9 becomes 10, carry to the next column, as in 399 + 1. Go by the plus sign, and note over each column that it is to be added. |  |
| digit sums | `digitSums` | When two digits are to be added, recall their sum, such as 7 + 8 = 15. |  |
| column addition | `columnAddition` | Add column by column from the right, carrying a ten to the next column. | `add` |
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
| writing in a line of text | `textLine` | Write a number at the end of a line of text, digit by digit, and keep the place in that line meanwhile. |  |
| keeping the place while dividing | `keepingPlace` | Do a division beside a line of text that isn't finished, and find the place in the line again afterwards. |  |
| looking for divisors | `tryingDivisors` | Divide a number by 2, 3, 4 and so on. If nothing is left, the number that was tried is a divisor. Stop when the quotient is smaller than the number being tried: all the small divisors have been found. |  |
| listing factors | `factors` | Write 1, then look for divisors, and write each one. Then go back down to 1, divide by each number again, and when it divides, write the quotient, unless it is the same number. | `factors` |
| recognizing primes | `primes` | Look for a divisor. If there is one before the search stops, the number is not prime. Otherwise it is. | `is_prime` |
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

For 44 of the 45 edges, the first skill is a part of the second (`no_part` in [Covering.lean](Covering.lean)). The other one, from adding one to digit sums, is between two skills that share 20 sums. Either way, less of the second skill is new once the first is mastered ([`edges_better`](../../src/lean/Splitting.lean)). The table says what the second skill uses it for. A skill counts as a part even if only some of it is used: order of operations never carries when it adds, so it doesn't need all of column addition.

| Learn first | Then | Why |
| --- | --- | --- |
| adding one | digit sums | The sums with 0 and 1 are already known. |
| digit sums | column addition | The digits of each column are added this way. |
| digit differences | subtracting without borrowing | The digits of each column are taken away this way. |
| subtracting without borrowing | borrowing | The learner already checks each digit and notes what was borrowed, so the only new thing is what to do when a digit is too small. |
| borrowing | column subtraction | The learner already knows when to borrow, so the only new thing is what to do with a 0. |
| times tables | multiplying by one digit | The digit of each column is multiplied this way. |
| adding one | rounding | Rounding 3,960 up to the nearest hundred adds one to 39, which carries. |
| looking over two numbers | rounding | The two numbers of that addition are looked over before the sign is written. |
| multiplying by one digit | long multiplication | The number is multiplied by each digit this way. |
| column addition | long multiplication | Each product is added to the total so far. |
| comparing whole numbers | long multiplication | The learner compares what is left of the second number with 0, to see when to stop. |
| looking over two numbers | long multiplication | The two numbers of each multiplication and addition are looked over before the sign is written. |
| column subtraction | long division | The divisor is taken away again and again, and that can take borrowing from a 0. |
| adding one | long division | The learner counts how often the divisor was taken away. |
| comparing whole numbers | long division | The learner has to see whether the divisor still fits. |
| looking over two numbers | long division | The two numbers of each subtraction and addition are looked over before the sign is written. |
| long division | greatest common divisor | Every step is a division, so the learner can follow which two numbers come next. |
| greatest common divisor | least common multiple | The product counts what both numbers share twice. Dividing one of them by it first takes that out once. |
| long multiplication | least common multiple | The last step is a product, and both numbers can have several digits. |
| comparing whole numbers | writing in a line of text | The learner compares the number with 10, 100 and so on, to see how many digits it has. |
| writing in a line of text | keeping the place while dividing | The learner already knows how to keep the place while writing a number. |
| long division | keeping the place while dividing | The division itself is done as usual. |
| long division | looking for divisors | Each number is tried by dividing. |
| looking for divisors | listing factors | The small factors are found this way. |
| keeping the place while dividing | listing factors | The factors are written one after the other, with divisions in between. |
| looking for divisors | recognizing primes | One divisor is enough to decide. |
| writing in a line of text | order of operations | The learner writes the numbers that they pass. |
| column addition | order of operations | A number is read digit by digit, and each digit is added to ten times the number so far. |
| looking over two numbers | order of operations | The two numbers of that addition are looked over before the sign is written. |
| order of operations | evaluating expressions | The learner can see which operation is next, and attention stays on doing it. |
| long multiplication | evaluating expressions | An expression can have products. |
| keeping the place while dividing | evaluating expressions | An expression can have quotients. |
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
| lowest terms | decimal to fraction | Only reading the decimal as a fraction is new, and tidying up the answer is not. |
| comparing whole numbers | comparing decimals | Once both have two digits after the point, the digits are compared as whole numbers. |

### Edges that are not here

Some edges that an author may expect are missing, because the second skill has nothing in it that the first one teaches. That depends on how the skills are written here. It doesn't mean that the first skill can't help a real learner, and an author can still teach them in that order, or write a skill that connects them.

- **Digit sums before digit differences, and column addition before times tables.** 15 − 8 can be found by asking what goes with 8 to make 15, and 6 × 7 is 5 × 7 plus 7. Here the learner just memorizes these facts. If they are to be found from known ones at first, that is a skill to add, and then the two edges belong here.
- **Column addition before subtraction.** Both go from right to left, but each has notes of its own over the columns, so knowing the ones for adding doesn't help with subtracting.
- **Place value before rounding and decimals.** Place value and rounding both fill the places after a digit with zeros, but each has its own rules for that. A skill for filling places with zeros could come before both. The decimal skills place or remove a point, write a zero, or write 10 or 100. They never ask what a digit is worth, because no skill here teaches [what decimals mean](#choices-to-reconsider).

## How the rules fit together

Most tasks take several calculations, and the rules also say how to write these one below the other. A note over each calculation says what to do next, and the numbers are copied to the next one. [Phases.lean](Phases.lean) lists what to do after each note, skill by skill. Most of the rules are about copying numbers, and each note has its own. So every skill that calculates teaches how to copy its two numbers under each other and write the sign.

- **A skill is used as it is.** Dividing is written once and is a part of thirteen other skills. What a later skill adds is where to go on afterwards: "when this division is done, go on with lowest terms" is new in lowest terms, and isn't a part of dividing.
- **Expressions and lists of factors go in a line of text** beside the calculations, because they can have any length. A learner who only ever divides has no such line. So keeping the place in it during a division is a small skill of its own. Keeping it during a multiplication is new in *evaluating expressions*.
- **Small choices decide whether skills get in each other's way.** The digit sums go by a note over each column that it is to be added. If they looked only at two digits, one above the other, a learner could start adding in the middle of a subtraction (`loose_adds` in [Together.lean](Together.lean)). A borrowed ten also looks different from a carried ten.

The proofs for the tasks are in [WholeNumbers.lean](WholeNumbers.lean), [Fractions.lean](Fractions.lean), [Decimals.lean](Decimals.lean), [Factors.lean](Factors.lean) and [Expressions.lean](Expressions.lean). Each one names the skills that it goes through, and holds whatever other skills there are, as long as those are written as phases too and use the calculations that are already here. So when such a skill is added, these proofs stay as they are. There are two limits:

- A skill with a new kind of rule, such as another calculation in columns, takes more proof. It has to be shown that its rules and the ones here don't get in each other's way ([Following.lean](Following.lean)).
- Where to go on after a division is noted with a single digit, and nine are in use. After one more, that takes a second digit.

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
- **Order of operations.** This is by far the largest skill, with about 1,700 new rules. Most of them are for reading a number digit by digit and for copying what the learner keeps in mind to the next calculation. Reading a number could be a skill of its own.
- **Multiplying by one digit.** The learner memorizes the result of each product with each carry, such as 56 + 5 = 61. They could add 6 + 5 instead and carry once more. That is far less to memorize, but it takes more steps whenever there is a carry to add.

## Checking a change

After a change, run `make` in the root of the repository to check the proof. Then run `python3 check-dag.py` in this directory. It checks that the tables above have the same skills, edges and tasks as the Lean files, and that no listed edge already follows from the others. Then it redraws the diagram, if Graphviz's `dot` is installed.
