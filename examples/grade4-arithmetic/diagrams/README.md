# Arithmetic method diagrams

The blue boxes are the frozen task entry methods. Each arrow runs from a method to a routine it directly calls. These are calls between Lean functions. They are not mastery prerequisites, and the DAG comparison does not judge these graphs. Dashed boxes link to the same routine in another view. Recursive calls are marked on the routine itself.

- [Whole-number operations](whole-numbers.svg)
- [Expressions, factors, and multiples](number-reasoning.svg)
- [Fraction operations](fractions.svg)
- [Decimal notation and place value](decimals.svg)

Run `python3 render-dag.py` from the project directory after Lean rebuilds [DAG.md](../DAG.md). The renderer requires Graphviz's `dot` command and reads the edges directly from Lean's graph.
