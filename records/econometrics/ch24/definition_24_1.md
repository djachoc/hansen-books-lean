[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition 24.1

**Depends on:** none

**Statement.**
**Definition 24.1** The **conditional median** of $Y$ given $X=x$ is the value $m(x)=$ med $[Y \mid X=x]$ such that $ℙ[Y \leq m(x) \mid X=x]=0.5$.

**Note (addendum).** Mathematical completion: Measure-theoretically, conditioning on $\lbrace X = x\rbrace$ when $ℙ[X = x] = 0$ is formalized via a regular conditional probability kernel $\kappa _ {Y \mid X}(x, B)$ on the Polish space $ℝ$ (`ProbabilityTheory.condDistrib` in Mathlib, uniquely determined for $P _ {X}$-a.e. $x$) with conditional CDF $F(y \mid x) := \kappa _ {Y \mid X}(x, (-\infty, y])$. The literal equation $F(m(x) \mid x) = 0.5$ can fail to have a solution if $F(\cdot \mid x)$ has atoms (e.g., $Y \mid X = x \sim \mathrm{Bernoulli}(0.7){}$) and can have an interval of solutions if $F(\cdot \mid x)$ is flat at height ${0.5}$ (e.g., $\frac{1}{2}\mathrm{Uniform}[-2,-1] + \frac{1}{2}\mathrm{Uniform}[1,2]$ yields $[-1, 1]$). The canonical generalized conditional median valid for every joint law (`hansen_2022_probabilitystatistics :: Definition 11.2`; van der Vaart (1998, Lemma 21.1)) is $m(x) := \inf\lbrace y \in ℝ : F(y \mid x) \ge 0.5\rbrace \in ℝ$, which is Borel measurable in $x$ (since $\lbrace x : m(x) \le y\rbrace = \lbrace x : F(y \mid x) \ge 0.5\rbrace$ by right-continuity of $F(\cdot \mid x){}$), satisfies $F(m(x)- \mid x) \le 0.5 \le F(m(x) \mid x)$, solves $F(m(x) \mid x) = 0.5$ whenever $F(\cdot \mid x)$ is continuous at $m(x)$, and is the unique solution to $F(m \mid x) = 0.5$ if and only if $F(m(x) \mid x) = 0.5 \lt F(m(x) + \varepsilon \mid x)$ for every ${\varepsilon \gt 0}$ ($F(m(x) - \varepsilon \mid x) \lt 0.5$ always holds).

**Note.** Section 24.2 Median Regression. Source passage: Ch_24/Ch_24.md, lines 19-19; manuscript p. 789.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
