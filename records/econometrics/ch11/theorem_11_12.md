[Econometrics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.12

**Depends on:** Theorem 11.10, Theorem 11.11, Definition (11.17 Hotelling T-squared statistic)

**Regime.** Independent observations Y_i ~ N(mu, Sigma), i = 1, ..., n, with n > m and Sigma > 0.

**Delivers.** Exact finite-sample scaled F(m, n - m) distribution of Hotelling's T^2 statistic (with scaling factor misprinted in source; see remark).

**Statement.**
**Theorem 11.12** If $Y \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ then

$$
    T^{2} \sim \frac{m}{(n-m)(n-1)} F(m, n-m)
$$

a scaled F distribution.

**Proof.**
To prove this recall that $\bar{Y}$ is independent of $\widehat{\Sigma}$. Apply Theorem 11.11 with $\alpha=\bar{Y}-\mu$. Conditional on $\bar{Y}$ and using the fact that $\widehat{\Sigma} \sim W _ {m}\left(n-1, \frac{1}{n-1} \Sigma\right)$,

$$
    \begin{aligned}
    \frac{n}{T^{2}} & =\left((\bar{Y}-\Sigma)^{\prime} \widehat{\Sigma}^{-1}(\bar{Y}-\Sigma)\right)^{-1} \cr
    & \sim \frac{\chi _ {n-1-m+1}^{2}}{(\bar{Y}-\mu)^{\prime}\left(\frac{1}{n-1} \Sigma\right)^{-1}(\bar{Y}-\mu)} \cr
    & \sim n(n-1) \frac{\chi _ {n-m}^{2}}{\chi _ {m}^{2}} .
    \end{aligned}
$$

Since the two chi-square variables are independent, this is the stated result.

**Note (printed slip).** In the first line of the proof display, $(\bar{Y}-\Sigma)$ is printed twice; read $(\bar{Y}-\mu)$.

**Note (addendum).** Theorem 11.12 is false as printed: for $n$ independent observations $Y _ {i}\sim\mathrm{N}(\mu,\Sigma)$, Hotelling's statistic satisfies $T^{2}\sim\frac{m(n-1)}{n-m}F(m,n-m)$, not $\frac{m}{(n-m)(n-1)}F(m,n-m)$ (at $m=1$, $T^{2}=t^{2}\sim F(1,n-1){}$). In the proof, $(\bar{Y}-\mu)^{\prime}\left(\frac{1}{n-1}\Sigma\right)^{-1}(\bar{Y}-\mu)=(n-1)(\bar{Y}-\mu)^{\prime}\Sigma^{-1}(\bar{Y}-\mu)\sim\frac{n-1}{n}\chi _ {m}^{2}$, so $\frac{n}{T^{2}}\sim\frac{n}{n-1}\frac{\chi _ {n-m}^{2}}{\chi _ {m}^{2}}$ rather than $n(n-1)\frac{\chi _ {n-m}^{2}}{\chi _ {m}^{2}}$; inverting $\frac{n}{T^{2}}$ then yields $T^{2}\sim\frac{m(n-1)}{n-m}F(m,n-m)$.

**Note (addendum).** Mathematical completion (valid statement and complete proof of $T^{2} \sim \frac{m(n-1)}{n-m}F(m, n-m){}$): Assume $Y _ {1}, \dots, Y _ {n} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N} _ {m}(\mu, \Sigma)$ (supplying the i.i.d. sample subscript omitted in $Y \sim \mathrm{N}(\mu, \Sigma){}$) with ${\Sigma \gt 0}$ and **$n \gt m \ge 1$** (for $n \le m$, $\widehat{\Sigma}$ is singular almost surely). *Complete proof of the corrected scaling* $\frac{m(n-1)}{n-m}F(m, n-m)$ (cf. Gupta and Nagar (1999, Theorem 3.3.14) and Gupta and Nagar (1999, Theorem 3.3.28)): (1) By the proof of `Theorem 11.10` (Gupta and Nagar (1999, Theorem 3.3.6)), $\bar{Y} \sim \mathrm{N} _ {m}(\mu, \frac{1}{n}\Sigma)$ and $W := (n - 1)\widehat{\Sigma} \sim W _ {m}(n - 1, \Sigma)$ are independent, and since ${\Sigma \gt 0}$ and $n - 1 \ge m$, the event $E := \lbrace\bar{Y} \ne \mu,\thinspace W \gt 0\rbrace$ satisfies $ℙ(E) = 1$. (2) Set $U := n(\bar{Y} - \mu)^{\prime}\Sigma^{-1}(\bar{Y} - \mu)$; because $\sqrt{n}(\bar{Y} - \mu) \sim \mathrm{N} _ {m}(0, \Sigma)$, `hansen_2022_probabilitystatistics :: Theorem 5.19` gives $U \sim \chi _ {m}^{2}$. (3) On $E$, define $V := \frac{(\bar{Y} - \mu)^{\prime}\Sigma^{-1}(\bar{Y} - \mu)}{(\bar{Y} - \mu)^{\prime}W^{-1}(\bar{Y} - \mu)}$. Because $W \perp \bar{Y}$, conditional on $\bar{Y} = y \ne \mu$, $W$ retains its central Wishart law $W _ {m}(n - 1, \Sigma)$, so `Theorem 11.11` applied with $n - 1 \ge m$ degrees of freedom and nonzero vector $\alpha = y - \mu$ yields $V \mid (\bar{Y} = y) \sim \chi _ {(n-1)-m+1}^{2} = \chi _ {n-m}^{2}$! (4) Because this conditional distribution does not depend on $y \ne \mu$ and $U$ is $\sigma(\bar{Y})$-measurable, for all Borel sets $A, B \subseteq ℝ$ the law of iterated expectations gives $ℙ(U \in A,\thinspace V \in B) = 𝔼[\mathbb{1} _ {A}(U)ℙ(V \in B \mid \bar{Y})] = ℙ(U \in A)ℙ(\chi _ {n-m}^{2} \in B)$, proving simultaneously that $V \sim \chi _ {n-m}^{2}$ and $U \perp V$. (5) On $E$, substituting $\widehat{\Sigma} = \frac{1}{n-1}W$ gives $T^{2} = n(n - 1)(\bar{Y} - \mu)^{\prime}W^{-1}(\bar{Y} - \mu) = (n - 1)\frac{U}{V} = \frac{m(n - 1)}{n - m}\frac{U/m}{V/(n - m)} \sim \frac{m(n - 1)}{n - m}F(m, n - m)$ by `hansen_2022_probabilitystatistics :: Theorem 5.21`.

**Note.** The proof follows immediately after the box by conditioning on Y_bar and applying Theorem 11.10 and Theorem 11.11. Section 11.17 Multivariate Normal. Source passage: Ch_11/Ch_11.md, lines 1140-1146; proof lines 1148-1158; manuscript p. 330.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L6668-L6971)
