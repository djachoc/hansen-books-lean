[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.16 Example 1 continued)

**Depends on:** Example (4.14 Example 1 continued), Definition 4.15, Result (4.16 conditional variance in terms of conditional moments)

**Statement.**
**Example 1**: (continued): The conditional variance for the number of drinks per customer is

$$
    \begin{aligned}
    & 𝔼\left[Y^{2} \mid X=1\right]-(𝔼[Y \mid X=1])^{2}=\frac{1^{2} \times 0.4+2^{2} \times 0.1}{0.5}-1.2^{2}=0.16 \cr
    & 𝔼\left[Y^{2} \mid X=2\right]-(𝔼[Y \mid X=2])^{2}=\frac{1^{2} \times 0.2+2^{2} \times 0.3}{0.5}-1.6^{2}=0.24 .
    \end{aligned}
$$

The variability of the number of drinks purchased is greater for customers who purchase two slices of pizza.

**Note (addendum).** Mathematical completion: Checking `Theorem 4.14` (`hansen_2022_econometrics :: Theorem 2.8`), within-group variance is $𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] = 0.16 \times 0.5 + 0.24 \times 0.5 = 0.20$ and across-group variance is $\mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]] = (1.2 - 1.4)^{2} \times 0.5 + (1.6 - 1.4)^{2} \times 0.5 = 0.04$, summing to $0.20 + 0.04 = 0.24 = \mathop{\mathrm{var}}\nolimits[Y]$ (`Example (4.7 Example 1 continued)`), while $\sigma^{2}(1) = 0.16 \ne 0.24 = \sigma^{2}(2)$ exhibits conditional heteroskedasticity (`hansen_2022_econometrics :: Definition 2.4`).

**Note.** Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 949-958; manuscript p. 98.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
