[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.2 quantiles and percentiles)

**Depends on:** Definition (2.2 probability distribution), Definition (2.2 median)

**Statement.**
Another useful way to summarize the probability distribution $F(y)$ is in terms of its **quantiles**. For any $\alpha \in(0,1)$, the $\alpha^{th}$ quantile of the continuous ${ }^{6}$ distribution $F$ is the real number $q _ {\alpha}$ which satisfies $F\left(q _ {\alpha}\right)=\alpha$. The quantile function $q _ {\alpha}$, viewed as a function of $\alpha$, is the inverse of the distribution function $F$. The most commonly used quantile is the median, that is, $q _ {0.5}=m$. We sometimes refer to quantiles by the percentile representation of $\alpha$ and in this case they are called **percentiles**. E.g. the median is the $50^{t h}$ percentile.

${ }^{6}$ If $F$ is not continuous the definition is $q _ {\alpha}=\inf \lbrace y: F(y) \geq \alpha\rbrace$

**Note (addendum).** Mathematical completion: For $\alpha \in (0, 1)$, the equation $F(q _ {\alpha}) = \alpha$ admits a unique solution $q _ {\alpha} \in ℝ$ and defines a true two-sided inverse $q _ {\alpha} = F^{-1}(\alpha)$ on $(0, 1)$ if and only if $F$ is both continuous on $ℝ$ and strictly increasing on $\lbrace y \in ℝ : 0 \lt F(y) \lt 1\rbrace$. For a general right-continuous CDF $F$, the generalized inverse $q _ {\alpha} := \inf\lbrace y \in ℝ : F(y) \ge \alpha\rbrace$ in Footnote 6 is finite for every $\alpha \in (0, 1)$ (since $\lim _ {y \to -\infty} F(y) = 0 \lt \alpha \lt 1 = \lim _ {y \to +\infty} F(y)$ makes the set nonempty and bounded below), weakly increasing and left-continuous on $(0, 1)$, and characterized by the Galois equivalence $q _ {\alpha} \le y \iff \alpha \le F(y)$ for all $\alpha \in (0, 1)$ and $y \in ℝ$ (taking $y = q _ {\alpha}$ by right-continuity of $F$ gives $F(q _ {\alpha}) \ge \alpha$, with strict inequality possible at jump atoms of $F$).

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 70-70, 2166-2166; manuscript p. 14.
