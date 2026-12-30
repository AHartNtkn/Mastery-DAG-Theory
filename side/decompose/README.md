# Decomposing programs into a DAG

An experiment on its own branch. It doesn't use the project's measures of effort, and nothing in the project depends on it.

The author describes a subject as a set of programs and lists the questions that they answer. The tool cuts the programs into their smallest pieces and works out which pieces come before which.

## Programs

A program is a set of rules in the style of Constraint Handling Rules, for someone who works on a chalkboard. A rule has a cue and says what to write when the cue is seen:

    column(P, Q, K, R), used(K, i) ==> more(Q[i], K[i], w), sum(w, P[i], u), tens(u, K[i+1], R[i]), ...

- The board holds lines of squares, and marks that say what is to be done with them. Nothing is nested.
- Rules only add to the board. Two programs are combined by putting their rules together.
- Facts known by heart, such as sums of digits, are relations. They fill in whichever square follows from the others, so the same column rule adds and subtracts.
- Only one mark is written at a time. How many marks a cue has and how many are written for a problem are counted, but not limited.

[arithmetic.txt](arithmetic.txt) has the 22 Grade 4 tasks, and [french.txt](french.txt) has a small part of the French present tense.

## From programs to a DAG

1. **Unfold.** Marks that only stand for a group of steps are replaced by the steps, so the groups that the author happened to name don't count.
2. **Share.** Steps that occur together more than once become a group again, if naming the group leaves fewer pieces than repeating it.
3. **Split.** A rule that writes several marks is one piece for each. A table of facts is one piece for each direction in which it is used.
4. **Order.** Doing problems shows what each piece can need: everything that is set off by what it writes. Piece A comes before piece B if everything that can need B can also need A. If two pieces need each other, the one that the other needs every time comes first. If that doesn't settle it, they have no order.

## Choosing between methods

[arithmetic-methods.txt](arithmetic-methods.txt) has other methods for eight of the questions or steps, which makes 384 combinations. [choose.py](choose.py) decomposes each one and counts three things: pieces from rules, facts to know by heart, and marks written on 236 problems. It doesn't add them up.

- Four combinations are not beaten on all three. They come from two choices: knowing the times tables or adding again and again, and finding a greatest common divisor by dividing or by taking away.
- A method can't be judged alone. Least common multiples as common bottoms add 2 pieces when used for adding and subtracting fractions, 3 when used for comparing them, and only 1 when used for both.
- Which method is less work depends on the numbers. For 48 and 18, taking away needs half the marks of dividing. For 3 and 299 it needs five times as many.
- **Small differences in pieces mean nothing.** Rewriting the column rules so that one big mark takes the place of several saves 7 of 194 pieces, and learning gets no easier. Most of the differences between methods are no bigger than that.
- What a method shows about the subject is not counted. Trying every possible common divisor takes more pieces and more work, although it shows what a greatest common divisor is.

So the counts can point out what a method costs, and the author chooses.

## Run it

    python3 run.py arithmetic                       pieces, order, drawing, and a comparison with the DAG made by hand
    python3 run.py french
    python3 choose.py                               what the 384 combinations of methods take
    python3 rewrite_test.py arithmetic.txt 200      the same subject written in 200 different ways

The results are in [arithmetic-pieces.md](arithmetic-pieces.md), [french-pieces.md](french-pieces.md) and the [drawing](arithmetic.svg). The drawing leaves out the small steps. Blue is a question, yellow is facts, and green is a group or step inside the questions. The names in it were written by hand.

## Limits

- The author still chooses the method for each question, the marks and the tables of facts. The tool keeps them as they are.
- The order comes from doing a finite range of problems. On about three times as many problems, about 1% of the order between pieces fell away.
- Sharing is greedy and doesn't always find the fewest pieces.
- Two groups are shared when their steps are the same, even if they mean different things.
- Answers were checked on the problems in [problems.py](problems.py). Nothing is proved.
- The list of factors is given in pairs, not in order, and an expression is given sign by sign with its numbers already read.
