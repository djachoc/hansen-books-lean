[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.3 asymptotic distribution)

**Depends on:** none

**Statement.**
In this section we derive an approximation typically called the **asymptotic distribution**.

**Note (addendum).** Mathematical completion: Because consistency $\widehat{\beta} _ {n} \xrightarrow{p} \beta$ (`Theorem 7.1`) implies that the unscaled sampling law of $\widehat{\beta} _ {n}$ converges weakly to the degenerate Dirac mass $\delta _ {\beta}$ at $\beta$ (`hansen_2022_probabilitystatistics :: Result (8.2 convergence to a constant)`), the nondegenerate "asymptotic distribution" refers to the weak limit law (`Definition 6.2`) of the centered, $\sqrt{n}$-scaled sequence $\sqrt{n}(\widehat{\beta} _ {n} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta})$, which motivates the $\text{finite-}n$ normal approximation $\widehat{\beta} _ {n} \approx \mathrm{N}(\beta, n^{-1}𝑽 _ {\beta})$ pointwise for each fixed data-generating distribution $P$ satisfying `Assumption 7.2`.

**Note.** Here the object being approximated is the sampling distribution of the OLS estimator. Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 110-110; manuscript p. 165.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
