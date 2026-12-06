[Econometrics: records](../README.md) / [`ch01`](README.md)

### Definition (1.3 observation indices)

**Depends on:** Definition (1.3 observations), Definition (1.3 explained and conditioning variables)

**Statement.**
We denote the number of observations by the natural number $n$, and subscript the variables by the index $i$ to denote the individual observation, e.g. $Y _ {i}$. In some contexts we use indices other than $i$, such as in time series applications where the index $t$ is common. In panel studies we typically use the double index $i t$ to refer to individual $i$ at a time period $t$.

**Note (addendum).** Mathematical completion: Although $ℕ$ in Lean 4 / `Mathlib` (`Nat`) includes ${0}$, a sample of observations indexed by $i \in \lbrace1, \dots, n\rbrace$ and any sample average $n^{-1}\sum _ {i=1}^{n}$ require a strictly positive integer sample size $n \in ℕ \setminus \lbrace0\rbrace$ ($n \ge 1$, modeled via `Fin n` or `Finset.Icc 1 n`; `hansen_2022_probabilitystatistics :: Definition 6.3` and `hansen_2022_probabilitystatistics :: Definition 6.7`). Similarly, discrete time-series samples index $t \in \lbrace1, \dots, T\rbrace$ with $T \ge 1$, while panel data index pairs $(i, t)$ either over a balanced Cartesian product $\lbrace1, \dots, n\rbrace \times \lbrace1, \dots, T\rbrace$ ($n \ge 1, T \ge 1$, total observations $N = n T$) or over an unbalanced ragged index set $\lbrace(i, t) : 1 \le i \le n,\thinspace t \in 𝒯 _ {i}\rbrace$ with nonempty finite time sets $𝒯 _ {i} \subseteq ℤ$ ($T _ {i} := \vert 𝒯 _ {i}\vert \ge 1$, total observations $N = \sum _ {i=1}^{n} T _ {i}$).

**Note.** Section 1.3 Econometric Terms. Source passage: Ch_01/Ch_01.md, lines 57-57; manuscript p. 3.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
