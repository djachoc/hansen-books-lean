[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.17 gamma special cases and rescaling)

**Depends on:** Definition (3.17 gamma distribution), Definition (3.16 chi-square distribution), Definition (3.9 exponential distribution)

**Regime.** Gamma shape ${\alpha\gt0}$ and parameter ${\beta\gt0}$.

**Delivers.** Chi-square and exponential special cases and the scaled chi-square representation.

**Statement.**
The gamma distribution includes the chi-square as a special case when $\beta=1 / 2$ and $\alpha=r / 2$. That is, $\chi _ {r}^{2} \sim \mathop{\mathrm{gamma}}\nolimits(r / 2,1 / 2)$ and $\mathop{\mathrm{gamma}}\nolimits(\alpha, \beta) \sim \chi _ {2 \alpha}^{2} / 2 \beta$. The gamma distribution when $\alpha=1$ is exponential with $\lambda=1 / \beta$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of gamma special cases and rescaling): (1) Setting $\alpha = r/2 \gt 0$ and $\beta = 1/2$ in `Definition (3.17 gamma distribution)` yields $f(x \mid r/2, 1/2) = \frac{(1/2)^{r/2}}{\Gamma(r/2)}x^{r/2-1}\exp(-x/2) = \frac{1}{2^{r/2}\Gamma(r/2)}x^{r/2-1}\exp(-x/2)$, which is the $\chi _ {r}^{2}$ density (3.2) of `Definition (3.16 chi-square distribution)`. (2) Reading $\chi _ {2\alpha}^{2}/2\beta$ with operator precedence $Q/(2\beta)$ for $Q \sim \chi _ {2\alpha}^{2}$ (${\alpha \gt 0, \beta \gt 0}$), the linear bijection $x = q/(2\beta)$ on $(0, \infty)$ has inverse $q = 2\beta x$ and Jacobian $dq/dx = 2\beta \gt 0$ (Theorem 2.4), so $f _ {Q/(2\beta)}(x) = 2\beta f _ {\chi _ {2\alpha}^{2}}(2\beta x) = 2\beta\frac{1}{2^{\alpha}\Gamma(\alpha)}(2\beta x)^{\alpha-1}\exp(-\beta x) = \frac{\beta^{\alpha}}{\Gamma(\alpha)}x^{\alpha-1}\exp(-x\beta) = f(x \mid \alpha, \beta)$ (more generally, $cX \sim \mathop{\mathrm{gamma}}\nolimits(\alpha, \beta/c)$ for $X \sim \mathop{\mathrm{gamma}}\nolimits(\alpha, \beta)$ and $c \gt 0$, cf. Jørgensen (1982, Result (Eqs. 2.4-2.5))). (3) At $\alpha = 1$, $\Gamma(1) = 1$ (part 4 of Theorem A.28) gives $f(x \mid 1, \beta) = \beta\exp(-x\beta) = \frac{1}{1/\beta}\exp(-\frac{x}{1/\beta})$, the $\mathop{\mathrm{exponential}}\nolimits(\lambda)$ density of `Definition (3.9 exponential distribution)` with scale $\lambda = 1/\beta$.

**Note.** Section 3.17 Gamma Distribution. Source passage: Ch_03/Ch_03.md, lines 417-417; manuscript p. 63.

**Note (references).** (1) Jørgensen, B. (1982). Statistical Properties of the Generalized Inverse Gaussian Distribution. Lecture Notes in Statistics 9. Springer-Verlag, New York. · [DOI 10.1007/978-1-4612-5698-4](https://doi.org/10.1007/978-1-4612-5698-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L127-L137)
