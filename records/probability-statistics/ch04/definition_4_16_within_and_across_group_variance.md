[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition (4.16 within and across group variance)

**Depends on:** Definition (4.16 conditional variance as a random variable), Definition (4.15 conditional expectation as a random variable)

**Statement.**
The first term on the right-hand side is often called the **within group variance**, while the second term is called the **across group variance**.

**Note (addendum).** Mathematical completion: Under $0 \lt \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$, both $𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] = 𝔼[(Y - m(X))^{2}] \ge 0$ (unexplained CEF error variance; `hansen_2022_econometrics :: Definition (2.10 regression variance)`) and $\mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]] = 𝔼[(m(X) - 𝔼[Y])^{2}] \ge 0$ (explained CEF variance) lie in $[0, \mathop{\mathrm{var}}\nolimits[Y]]$, defining Pearson's correlation ratio (nonparametric population $R^{2}$) $\eta _ {Y \mid X}^{2} := \frac{\mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]]}{\mathop{\mathrm{var}}\nolimits[Y]} = 1 - \frac{𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]]}{\mathop{\mathrm{var}}\nolimits[Y]} \in [0, 1]$, with $\eta _ {Y \mid X}^{2} = 0 \iff 𝔼[Y \mid X] = 𝔼[Y]$ $ℙ$-a.s. (mean independence; `hansen_2022_econometrics :: Definition (2.8 mean independence)`) and $\eta _ {Y \mid X}^{2} = 1 \iff Y = 𝔼[Y \mid X]$ $ℙ$-a.s.

**Note.** The two terms are the expected conditional variance and the variance of the conditional mean, in the order displayed in Theorem 4.14. Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 934-934; manuscript p. 97.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
