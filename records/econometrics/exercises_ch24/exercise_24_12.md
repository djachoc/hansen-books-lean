[Econometrics: records](../README.md) / [`exercises_ch24`](README.md)

### Exercise 24.12

**Depends on:** Definition (24.11 quantile treatment effect and quantile regression derivative), Assumption 24.1, Theorem 24.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.12** Take the treatment response setting of Theorem 24.5. Suppose $h\left(0, X _ {2}, U\right)=0$, meaning that the response variable $Y$ is zero whenever there is no treatment. Show that Assumption 24.1.3 is not necessary for Theorem 24.5.

**Note (printed slip).** The statement prints $\text{"}h(0, X _ {2}, U)=0$"; read $\text{"}h(0, X, U)=0$", matching the control vector $X$ in Section 24.11 and Assumption 24.1.

**Note (addendum).** Mathematical completion (problem hypotheses): Read $h(0, X, U) = 0$ for the printed $h(0, X _ {2}, U) = 0$, assume $\tau \in (0, 1)$ and overlap $0 \lt ℙ[D = 1 \mid X = x] \lt 1$, and define conditional quantiles via the generalized inverse $ℚ _ {\tau}[W \mid \cdot] := \inf\lbrace w \in ℝ : ℙ[W \le w \mid \cdot] \ge \tau\rbrace$ (`hansen_2022_probabilitystatistics :: Definition 11.2`) together with left-continuity of $u \mapsto C(x, u)$ in part 2 of `Assumption 24.1`: because $Y = 0$ identically when $D = 0$, the conditional distribution of $Y \mid D = 0, X = x$ is the degenerate point mass $\delta _ {0}$ whose CDF jumps from ${0}$ to ${1}$ at ${0}$, so no solution to `Definition 24.2`'s literal equation $ℙ[Y \le q \mid D = 0, X = x] = \tau$ exists for $\tau \in (0, 1)$, whereas the generalized quantile gives $ℚ _ {\tau}[0 \mid D = 0, X = x] = 0$.

**Note.** Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 765-765; manuscript p. 810.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
