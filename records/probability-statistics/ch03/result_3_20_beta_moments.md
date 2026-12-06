[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.20 beta moments)

**Depends on:** Definition (3.20 beta distribution and beta function)

**Regime.** One beta variable with ${\alpha\gt0}$ and ${\beta\gt0}$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\frac{\alpha}{\alpha+\beta} \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\frac{\alpha \beta}{(\alpha+\beta)^{2}(\alpha+\beta+1)} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of beta moments and MGF): For ${\alpha \gt 0}$, ${\beta \gt 0}$, and real $p \in ℝ$, `Definition (3.20 beta distribution and beta function)` shows that $𝔼[X^{p}] = \frac{1}{B(\alpha, \beta)}\int _ {0}^{1} x^{(\alpha+p)-1}(1-x)^{\beta-1}\thinspace dx$ is finite if and only if $p \gt -\alpha$ ($+\infty$ for $p \le -\alpha$), where $𝔼[X^{p}] = \frac{B(\alpha+p, \beta)}{B(\alpha, \beta)} = \frac{\Gamma(\alpha+p)\Gamma(\alpha+\beta)}{\Gamma(\alpha)\Gamma(\alpha+\beta+p)}$ (Gupta and Nagar (1999, Theorem 5.3.17); also $1 - X \sim \mathop{\mathrm{Beta}}\nolimits(\beta, \alpha){}$). Applying $\Gamma(y+1) = y\Gamma(y)$ (part 2 of Theorem A.28) at $p = 1$ gives $𝔼[X] = \frac{\alpha}{\alpha+\beta}$, and at $p = 2$ gives $𝔼[X^{2}] = \frac{\alpha(\alpha+1)}{(\alpha+\beta)(\alpha+\beta+1)}$, whence $\mathop{\mathrm{var}}\nolimits[X] = \frac{\alpha(\alpha+1)(\alpha+\beta) - \alpha^{2}(\alpha+\beta+1)}{(\alpha+\beta)^{2}(\alpha+\beta+1)} = \frac{\alpha\beta}{(\alpha+\beta)^{2}(\alpha+\beta+1)}$. Because $0 \lt X \lt 1$ almost surely ($\sum _ {k=0}^{\infty} \frac{\vert t\vert^{k}}{k!}X^{k} \le e^{\vert t\vert}$), Fubini's Theorem (Theorem A.23) yields an entire confluent-hypergeometric MGF $M _ {X}(t) = {\rule{0pt}{1ex}} _ {1}F _ {1}(\alpha; \alpha+\beta; t) = \sum _ {k=0}^{\infty} \frac{t^{k}}{k!} \frac{\Gamma(\alpha+k)\Gamma(\alpha+\beta)}{\Gamma(\alpha)\Gamma(\alpha+\beta+k)} \lt \infty$ for all $t \in ℝ$.

**Note.** Section 3.20 Beta Distribution. Source passage: Ch_03/Ch_03.md, lines 503-508; manuscript p. 65.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L609-L647)
