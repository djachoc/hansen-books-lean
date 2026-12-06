[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition 24.2

**Depends on:** Definition (24.4 quantile and quantile operator)

**Statement.**
**Definition 24.2** The **conditional quantile** of $Y$ given $X=x$ is the value $q _ {\tau}(x)$ such that $ℙ\left[Y \leq q _ {\tau}(x) \mid X=x\right]=\tau$.

**Note (addendum).** Mathematical completion: For $\tau \in (0, 1)$ and a regular conditional distribution $\kappa _ {Y \mid X}(x, \cdot)$ on Polish $ℝ$ with conditional CDF $F(y \mid x) := \kappa _ {Y \mid X}(x, (-\infty, y])$, the generalized conditional quantile $q _ {\tau}(x) := \inf\lbrace y \in ℝ : F(y \mid x) \ge \tau\rbrace$ is finite for every $x$ and jointly Borel measurable in $(x, \tau) \in 𝒳 \times (0, 1)$ (since $\lbrace(x, \tau) : q _ {\tau}(x) \le y\rbrace = \lbrace(x, \tau) : F(y \mid x) \ge \tau\rbrace$). It satisfies $F(q _ {\tau}(x)- \mid x) \le \tau \le F(q _ {\tau}(x) \mid x)$, solves $F(q _ {\tau}(x) \mid x) = \tau$ whenever $y \mapsto F(y \mid x)$ is continuous at $q _ {\tau}(x)$, and is the unique solution to $F(q \mid x) = \tau$ iff $F(q _ {\tau}(x) \mid x) = \tau \lt F(q _ {\tau}(x) + \varepsilon \mid x)$ for all ${\varepsilon \gt 0}$ ($F(q _ {\tau}(x) - \varepsilon \mid x) \lt \tau$ always holds).

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 161-161; manuscript p. 793.
