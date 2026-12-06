[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.18 F mean)

**Depends on:** Definition (3.18 F distribution)

**Regime.** One $F _ {m,r}$ variable with $r\gt2$.

**Delivers.** Mean of the F distribution.

**Statement.**

$$
    𝔼[X]=\frac{r}{r-2} \quad \text { if } r\gt2 .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $F$ moments, variance, and moment threshold): Assume $m \gt 0$ and $r \gt 0$. Substituting $u = \frac{(m/r)x}{1 + (m/r)x} \in (0, 1)$ in (3.3) yields $𝔼[X^{p}] = \left(\frac{r}{m}\right)^{p}\frac{\Gamma((m+r)/2)}{\Gamma(m/2)\Gamma(r/2)}\int _ {0}^{1} u^{(m/2+p)-1}(1-u)^{(r/2-p)-1}\thinspace du$, which is finite if and only if $-m/2 \lt p \lt r/2$ (and equals $+\infty$ for $p \ge r/2$ or $p \le -m/2$), with $𝔼[X^{p}] = \left(\frac{r}{m}\right)^{p}\frac{\Gamma(m/2+p)\Gamma(r/2-p)}{\Gamma(m/2)\Gamma(r/2)}$ (Gupta and Nagar (1999, Theorem 5.3.17)). At $p = 1$, $𝔼[X] \lt \infty$ if and only if $r \gt 2$ ($𝔼[X] = +\infty$ when $0 \lt r \le 2$), where part 2 of Theorem A.28 gives $𝔼[X] = \frac{r}{m}\cdot\frac{m/2}{(r-2)/2} = \frac{r}{r-2}$, independent of $m$ (matching $𝔼[Q _ {1}/m]\thinspace 𝔼[r/Q _ {2}] = 1\cdot\frac{r}{r-2}$ via `Result (3.16 chi-square moments)` and Theorem 3.3). Similarly, at $p = 2$, $\mathop{\mathrm{var}}\nolimits[X] \lt \infty$ if and only if $r \gt 4$ ($\mathop{\mathrm{var}}\nolimits[X] = +\infty$ for $2 \lt r \le 4$), where $𝔼[X^{2}] = \frac{r^{2}(m+2)}{m(r-2)(r-4)}$ gives $\mathop{\mathrm{var}}\nolimits[X] = \frac{2r^{2}(m+r-2)}{m(r-2)^{2}(r-4)}$ (Gupta and Nagar (1999, Theorem 5.3.20)); because moments of order $p \ge r/2$ diverge, $M _ {X}(t) = +\infty$ for every $t \gt 0$ (while $M _ {X}(t) \le 1 \lt \infty$ for $t \le 0$).

**Note.** Section 3.18 F Distribution. Source passage: Ch_03/Ch_03.md, lines 447-449; manuscript p. 64.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L196-L239). Also: [`result_3_18_f_mean_not_integrable`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L251-L302), [`result_3_18_f_mean_hasLaw`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L241-L249)
