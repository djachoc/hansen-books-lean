[Probability and Statistics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.6 Example 1)

**Depends on:** Theorem 7.4

**Statement.**
**Example 1:** Assume the observations have the structure $X _ {i}=Z+U _ {i}$ where $Z$ is a common component and $U _ {i}$ is an individual-specific component. Suppose that $Z$ and $U _ {i}$ are independent, and that $U _ {i}$ are i.i.d. with $𝔼[U]=0$. Then

$$
    \bar{X} _ {n}=Z+\bar{U} _ {n} \xrightarrow[p]{ } Z .
$$

The sample mean converges in probability but not to the population mean. Instead it converges to the common component $Z$. This holds regardless of the relative variances of $Z$ and $U$.

This example shows the importance of the assumption of independence across the observations. Violations of independence can lead to a violation of the WLLN.

**Note (addendum).** Mathematical completion: Assume $Z$ and $(U _ {i}) _ {i \ge 1}$ are defined on a common probability space $(\Omega, ℱ, ℙ)$ with $𝔼\vert U _ {1}\vert \lt \infty$, $𝔼[U _ {1}] = 0$, and $𝔼\vert Z\vert \lt \infty$ (so $𝔼[X _ {i}] = 𝔼[Z]$ exists; finite variances are not required), and assume $Z$ is non-degenerate ($ℙ[Z = 𝔼[Z]] \lt 1$, since if $Z = \mu$ a.s. then $\bar{X} _ {n} \xrightarrow{p} \mu$ still satisfies the WLLN). Structurally, $(X _ {i}) _ {i \ge 1}$ is an exchangeable sequence that is conditionally i.i.d. given $\sigma(Z)$ (de Finetti's theorem, Kallenberg (2005, Theorem 1.1)), making $(X _ {i})$ strictly stationary but non-ergodic (`hansen_2022_econometrics :: Definition (14.7 time-shift invariant and trivial events)`). Here $\bar{X} _ {n} \xrightarrow{p} Z$ denotes convergence in probability to the random limit $Z$: because $\vert\bar{X} _ {n} - Z\vert = \vert\bar{U} _ {n}\vert$ identically on $\Omega$, `Theorem 7.4` applied to $(U _ {i}) _ {i \ge 1}$ gives $ℙ[\vert\bar{X} _ {n} - Z\vert \gt \delta] = ℙ[\vert\bar{U} _ {n}\vert \gt \delta] \to 0$ for every ${\delta \gt 0}$ (and $\bar{X} _ {n} \overset{a.s.\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} Z$ by `Theorem 7.12`). When $ℙ[Z = c] \lt 1$ for every $c \in ℝ$, picking ${\delta \gt 0}$ with $\eta = ℙ[\vert Z - c\vert \gt 2\delta] \gt 0$ yields $ℙ[\vert\bar{X} _ {n} - c\vert \gt \delta] \ge ℙ[\vert Z - c\vert \gt 2\delta] - ℙ[\vert\bar{U} _ {n}\vert \gt \delta] \to \eta \gt 0$, proving $\bar{X} _ {n}$ cannot converge in probability to $𝔼[X]$ (or to any constant).

**Note.** Section 7.6 Counter-Examples. Source passage: Ch_07/Ch_07.md, lines 167-175; manuscript p. 153.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kallenberg, Olav (2005): *Probabilistic Symmetries and Invariance Principles*, Springer. · [DOI 10.1007/0-387-28861-9](https://doi.org/10.1007/0-387-28861-9) · [ISBN 978-0-387-25115-8](https://openlibrary.org/isbn/9780387251158)
