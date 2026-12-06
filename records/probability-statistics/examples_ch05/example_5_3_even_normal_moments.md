[Probability and Statistics: records](../README.md) / [`examples_ch05`](README.md)

### Example (5.3 even normal moments)

**Depends on:** Theorem 5.6, Definition A.9

**Statement.**
For a definition of the double factorial $k!!$ see Section A.3. Using Theorem 5.6 we find $𝔼\left[Z^{4}\right]=3$, $𝔼\left[Z^{6}\right]=15, 𝔼\left[Z^{8}\right]=105$, and $𝔼\left[Z^{10}\right]=945$.

**Note (addendum).** Mathematical completion: Inherits $Z \sim \mathrm{N}(0, 1)$ from `Theorem 5.5` and `Theorem 5.6`; applying `Theorem 5.6` ($𝔼[Z^{2m}] = (2m - 1)!!$; `hansen_2022_econometrics :: Theorem 5.1`) and `Definition A.9` at $m = 2, 3, 4, 5$ gives $3!! = 3 \times 1 = 3$, $5!! = 5 \times 3!! = 15$, $7!! = 7 \times 5!! = 105$, and $9!! = 9 \times 7!! = 945$.

**Note.** Section 5.3 Moments of the Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 70-70; manuscript p. 114.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
