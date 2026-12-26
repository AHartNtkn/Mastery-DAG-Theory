# Grade 4 arithmetic method call DAG

An edge from a method to another method means that the first method calls the second. These edges record method composition. The Ink preparation experiment measures changes in residual work under mastery and reports that measurement separately.

| Task | Method | Operation | Direct calls | Recursive |
|---|---|---|---|---|
| `add` | `add` | add | `addColumns` | — |
| `subtract` | `subtract` | subtract | `subtractColumns` | — |
| `multiply` | `multiply` | multiply | `multiplyColumns` | — |
| `divmod` | `divmod` | divmod | `longDivision` | — |
| `compare` | `compareWhole` | compareWhole | `compareColumns` | — |
| `round_to_place` | `roundToPlace` | Keep the leading columns and round using the first discarded digit. | `splitDigit`, `add`, `shiftPlaces`, `splitPlaces` | — |
| `eval_expr` | `evalExpr` | evalExpr | `eval` | — |
| `is_prime` | `isPrime` | A number at least two is prime exactly when it has no factor pair with both entries at least two. | `factorPairs` | — |
| `gcd` | `gcd` | gcd | `gcdEuclidean` | — |
| `lcm` | `lcm` | Divide the product by the greatest common divisor. | `gcd`, `longDivision`, `multiply` | — |
| `reduce_fraction` | `reduceFraction` | Divide both terms by their greatest common divisor. | `longDivision`, `gcdEuclidean` | — |
| `compare_fraction` | `compareFraction` | compareFraction | `crossProducts`, `compareWhole` | — |
| `add_fraction` | `addFraction` | addFraction | `crossProducts`, `add`, `overProduct`, `reduceFraction` | — |
| `subtract_fraction` | `subtractFraction` | subtractFraction | `crossProducts`, `subtractColumns`, `overProduct`, `reduceFraction` | — |
| `multiply_fraction_whole` | `multiplyFractionWhole` | multiplyFractionWhole | `reduceFraction`, `multiply` | — |
| `improper_to_mixed` | `improperToMixed` | improperToMixed | `longDivision` | — |
| `mixed_to_improper` | `mixedToImproper` | Join the whole groups and remaining parts over the original denominator. | `add`, `multiply` | — |
| `fraction_to_decimal` | `fractionToDecimal` | Put the decimal point before the last one or two columns. | `fractionalWidth`, `splitPlaces` | — |
| `decimal_to_fraction` | `decimalToFraction` | decimalToFraction | `joinDecimal`, `reduceFraction` | — |
| `compare_decimal` | `compareDecimal` | Align both decimals to hundredths by appending zeros. | `joinDecimal`, `compareWhole`, `shiftPlaces`, `fractionalWidth` | — |
| `factors` | `factors` | factors | `factorPairs` | — |
| `place_value` | `placeValue` | Extract a single base-ten column and restore its place. | `splitDigit`, `shiftPlaces`, `splitPlaces` | — |
| — | `addColumns` | Add from the units column upwards, carrying into the next column. | `splitDigit`, `addDigitColumn`, `appendDigit` | Yes |
| — | `addDigitColumn` | Add two digits and the incoming carry, producing the new carry and digit. | `splitDigit` | — |
| — | `appendDigit` | Put a units digit below the already written higher columns. | — | — |
| — | `compareColumns` | Compare higher columns first, then compare the units digits on a tie. | `splitDigit` | Yes |
| — | `crossProducts` | Scale each numerator by the other fraction's denominator. | `multiply` | — |
| — | `divideDigit` | Fit one quotient digit by subtracting the divisor at most nine times. | `subtractColumns`, `compareColumns` | Yes |
| — | `eval` | Evaluate the two subexpressions before applying the operation at their parent. | `longDivision`, `add`, `subtractColumns`, `multiply` | Yes |
| — | `factorPairs` | Search for factor pairs from the outside in. Each division tests the next small factor and gives its possible large partner. Once the quotient is smaller than the trial divisor, all pairs have been tried. | `longDivision` | Yes |
| — | `fractionalWidth` | fractionalWidth | — | — |
| — | `gcdEuclidean` | Repeat Euclidean division until the remainder vanishes. | `longDivision` | Yes |
| — | `joinDecimal` | Join the whole and fractional parts as consecutive decimal columns. | `add`, `shiftPlaces`, `fractionalWidth` | — |
| — | `longDivision` | Bring down one decimal column at a time, from the highest column to the units. | `splitDigit`, `divideDigit`, `appendDigit` | Yes |
| — | `multiplyByDigit` | Multiply by one digit, propagating carry from each column to the next. | `splitDigit`, `multiplyDigitColumn`, `appendDigit` | Yes |
| — | `multiplyColumns` | Write the shifted partial products and add them. | `splitDigit`, `addColumns`, `appendDigit`, `multiplyByDigit` | Yes |
| — | `multiplyDigitColumn` | Multiply one column and split the result into its carry and units digit. | `splitDigit` | — |
| — | `overProduct` | Form an unreduced fraction over the product of the two denominators. | `multiply` | — |
| — | `shiftPlaces` | Append a specified number of zero columns. | `appendDigit` | Yes |
| — | `splitDigit` | Split off the units digit. | — | — |
| — | `splitPlaces` | Split a numeral at the requested number of low decimal columns. | `splitDigit`, `appendDigit` | Yes |
| — | `subtractColumns` | Subtract from the units column upwards, borrowing from the next column. | `splitDigit`, `appendDigit` | Yes |
