[Probability and Statistics: records](../README.md) / [`ch03`](../ch03.md) / part 3 of 3

### Result (3.17 gamma moments)

**Depends on:** Definition (3.17 gamma distribution)

**Regime.** One gamma variable with ${\alpha\gt0}$ and ${\beta\gt0}$ in the density of Section 3.17.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\frac{\alpha}{\beta} \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\frac{\alpha}{\beta^{2}} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of gamma moments, MGF, and convolution): For ${\alpha \gt 0}$, ${\beta \gt 0}$, and real $p \in ℝ$, part 3 of Theorem A.28 shows that $𝔼[X^{p}] = \frac{\beta^{\alpha}}{\Gamma(\alpha)}\int _ {0}^{\infty} x^{(\alpha+p)-1}\exp(-\beta x)\thinspace dx$ is finite if and only if $p \gt -\alpha$, where $𝔼[X^{p}] = \frac{\Gamma(\alpha+p)}{\beta^{p}\Gamma(\alpha)}$ (and $+\infty$ for $p \le -\alpha$; at $p = -1$ with ${\alpha \gt 1}$, the inverse-gamma mean is $𝔼[1/X] = \frac{\beta}{\alpha - 1}$). Using $\Gamma(y+1) = y\Gamma(y)$ (part 2 of Theorem A.28) at $p = 1$ and $p = 2$ gives $𝔼[X] = \frac{\alpha}{\beta}$ and $𝔼[X^{2}] = \frac{\alpha(\alpha+1)}{\beta^{2}}$, so $\mathop{\mathrm{var}}\nolimits[X] = \frac{\alpha(\alpha+1) - \alpha^{2}}{\beta^{2}} = \frac{\alpha}{\beta^{2}}$ (with skewness $\frac{2}{\sqrt{\alpha}}$ and excess kurtosis $\frac{6}{\alpha}$; under the shape-scale convention $\beta _ {\mathrm{scale}} = 1/\beta$ of `Example (12.2 gamma likelihood derivatives)`, these read $\alpha\beta _ {\mathrm{scale}}$ and $\alpha\beta _ {\mathrm{scale}}^{2}$). In the rate parameterization, Definition 2.21 gives $M _ {X}(t) = \frac{\beta^{\alpha}}{\Gamma(\alpha)}\int _ {0}^{\infty} x^{\alpha-1}\exp(-(\beta - t)x)\thinspace dx$, which converges if and only if $t \lt \beta$, where $M _ {X}(t) = (1 - t/\beta)^{-\alpha}$, and equals $+\infty$ for $t \ge \beta$; consequently, independent $X _ {1} \sim \mathop{\mathrm{gamma}}\nolimits(\alpha _ {1}, \beta)$ and $X _ {2} \sim \mathop{\mathrm{gamma}}\nolimits(\alpha _ {2}, \beta)$ satisfy $X _ {1} + X _ {2} \sim \mathop{\mathrm{gamma}}\nolimits(\alpha _ {1} + \alpha _ {2}, \beta)$.

**Note.** Section 3.17 Gamma Distribution. Source passage: Ch_03/Ch_03.md, lines 421-426; manuscript p. 63.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L172-L182). Also: [`result_3_17_gamma_moments_hasLaw`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L184-L192)

---

### Definition (3.18 F distribution)

**Depends on:** Definition A.20

**Statement.**
An F random variable, typically written $X \sim F _ {m, r}$ or $F(m, r)$, has density

$$
    f(x \mid m, r)=\frac{\left(\frac{m}{r}\right)^{m / 2} x^{m / 2-1} \Gamma\left(\frac{m+r}{2}\right)}{\Gamma\left(\frac{m}{2}\right) \Gamma\left(\frac{r}{2}\right)\left(1+\frac{m}{r} x\right)^{(m+r) / 2}}, \quad x\gt0, \qquad (3.3)
$$

where $\Gamma(\alpha)$ is the gamma function (Definition A.20).

**Note (addendum).** Mathematical completion: Requires real degrees of freedom $m \gt 0$ and $r \gt 0$, setting $f(x \mid m, r) = 0$ for $x \le 0$ (also note that $x^{m/2-1}$ diverges at $x = 0$ when $0 \lt m \lt 2$; Gupta and Nagar (1999, Definition 5.2.2); Johnson, Kotz, and Balakrishnan (1995, Chapter 27)). Substituting $u = \frac{(m/r)x}{1 + (m/r)x} \in (0, 1)$ on $(0, \infty)$ ($(m/r)x = \frac{u}{1-u}$ and $(m/r)\thinspace dx = (1-u)^{-2}\thinspace du$) transforms $X$ to $U \sim \mathop{\mathrm{Beta}}\nolimits(m/2, r/2)$ and yields $\int _ {0}^{\infty} f(x \mid m, r)\thinspace dx = \frac{\Gamma((m+r)/2)}{\Gamma(m/2)\Gamma(r/2)} \int _ {0}^{1} u^{m/2-1}(1-u)^{r/2-1}\thinspace du = 1$ by `Definition (3.20 beta distribution and beta function)`. Moreover, if $Q _ {1} \sim \chi _ {m}^{2}$ and $Q _ {2} \sim \chi _ {r}^{2}$ are independent (Gupta and Nagar (1999, Theorem 5.2.5) at dimension ${1}$) and $(X, W) = (\frac{Q _ {1}/m}{Q _ {2}/r}, Q _ {2}) : (0, \infty)^{2} \to (0, \infty)^{2}$, the inverse map $(q _ {1}, q _ {2}) = (\frac{m}{r}xw, w)$ has Jacobian determinant $\frac{m}{r}w \gt 0$ (Theorem 4.24); integrating out $w \in (0, \infty)$ via Tonelli's Theorem (Theorem A.23) and part 3 of Theorem A.28 gives $f _ {X}(x) = \int _ {0}^{\infty} f _ {\chi _ {m}^{2}}(\frac{m}{r}xw)f _ {\chi _ {r}^{2}}(w)\frac{m}{r}w\thinspace dw = f(x \mid m, r)$, establishing $\frac{Q _ {1}/m}{Q _ {2}/r} \sim F _ {m,r}$ (with reciprocal symmetry $1/X \sim F _ {r,m}$ and $T^{2} \sim F _ {1,r}$ for $T \sim t _ {r}$, underlying exact joint regression $F$-tests in companion `hansen_2022_econometrics :: Result (5.13 equivalent F statistic)` and `hansen_2022_econometrics :: Theorem 5.13`).

**Note.** Section 3.18 F Distribution. Source passage: Ch_03/Ch_03.md, lines 438-444; manuscript p. 64.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html)

---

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

---

### Theorem 3.4

**Depends on:** Definition (3.18 F distribution), Definition (3.16 chi-square distribution), Theorem A.28

**Regime.** One $F _ {m,r}$ variable with $m$ fixed as $r\to\infty$.

**Delivers.** Pointwise convergence of the scaled F density to a chi-square density.

**Statement.**
**Theorem 3.4** Let $X \sim F _ {m, r}$. As $r \rightarrow \infty$, the density of $m X$ approaches that of $\chi _ {m}^{2}$.

**Referenced equations:**

$$
    \lim _ {r \rightarrow \infty}\left(1+\frac{x^{2}}{r}\right)^{r / 2}=\exp \left(\frac{x^{2}}{2}\right) . \qquad (3.5)
$$

**Proof.**
Applying change-of-variables to the density in Theorem 3.3, the density of $m F$ is

$$
    \frac{x^{m / 2-1} \Gamma\left(\frac{m+r}{2}\right)}{r^{m / 2} \Gamma\left(\frac{m}{2}\right) \Gamma\left(\frac{r}{2}\right)\left(1+\frac{x}{r}\right)^{(m+r) / 2}} . \qquad (3.7)
$$

Using Theorem A.28.6 with $n=r / 2$ and $x=m / 2$ we have

$$
    \lim _ {r \rightarrow \infty} \frac{\Gamma\left(\frac{m+r}{2}\right)}{r^{m / 2} \Gamma\left(\frac{r}{2}\right)}=2^{-m / 2}
$$

and similarly to (3.5) we have

$$
    \lim _ {r \rightarrow \infty}\left(1+\frac{x}{r}\right)^{\left(\frac{m+r}{2}\right)}=\exp \left(\frac{x}{2}\right) .
$$

Together, (3.7) tends to

$$
    \frac{x^{m / 2-1} \exp \left(-\frac{x}{2}\right)}{2^{m / 2} \Gamma\left(\frac{m}{2}\right)}
$$

which is the $\chi _ {m}^{2}$ density.

**Note (printed slip).** The proof starts from “the density in Theorem 3.3”. Theorem 3.3 is the chi-square inverse moment; the density meant is the F density of equation (3.3).

**Note (addendum).** Mathematical completion: Fix $m \gt 0$ and evaluate the densities on $x \gt 0$ (since for $0 \lt m \lt 2$, $x^{m/2-1}$ diverges at $x = 0$). Writing $Y = m X$ for $X \sim F _ {m,r}$ (printed as $m F$), the linear transformation $x _ {F} = x/m$ with Jacobian ${1}/m$ (Theorem 2.4) applied to (3.3) yields $f _ {Y}(x \mid r) = \frac{1}{m}f(x/m \mid m, r)$, giving (3.7). Avoiding the proof's reuse of the symbol $x$ in part 6 of Theorem A.28, Stirling's Approximation (part 8 of Theorem A.28, as in Theorem 3.1) gives $\lim _ {y \to +\infty} \frac{\Gamma(y+a)}{\Gamma(y)y^{a}} = 1$ for real $y = r/2 \to +\infty$ and fixed $a = m/2$, so $\frac{\Gamma((m+r)/2)}{r^{m/2}\Gamma(r/2)} = 2^{-m/2}\frac{\Gamma(r/2 + m/2)}{\Gamma(r/2)(r/2)^{m/2}} \to 2^{-m/2}$, while for fixed $x \gt 0$, $(1 + x/r)^{(m+r)/2} = (1 + x/r)^{m/2}\exp(\frac{r}{2}\log(1 + x/r)) \to \exp(x/2) \gt 0$. By Dominated Convergence applied to $(f _ {\chi _ {m}^{2}} - f _ {mX}(\cdot \mid r)) _ {+} \le f _ {\chi _ {m}^{2}}$ (Theorem A.26; Bass (2024, Theorem 7.9); Scheffé (1947)), pointwise convergence $f _ {mX}(x \mid r) \to f _ {\chi _ {m}^{2}}(x)$ on $(0, \infty)$ implies $\int _ {0}^{\infty} \vert f _ {mX}(x \mid r) - f _ {\chi _ {m}^{2}}(x)\vert\thinspace dx \to 0$ and $mX \xrightarrow{d} \chi _ {m}^{2}$ as $r \to \infty$ (matching $mX = Q _ {1}/(Q _ {2}/r) \xrightarrow{d} Q _ {1} \sim \chi _ {m}^{2}$ since $Q _ {2}/r \xrightarrow{p} 1$, underpinning asymptotic Wald $\chi _ {m}^{2}$ tests).

**Note.** The power limit refers to (3.5) in the proof of Theorem 3.1. The F density is given in (3.3). Section 3.18 F Distribution. Source passage: Ch_03/Ch_03.md, lines 453-453; proof lines 711-735; manuscript p. 64.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Scheffé, Henry (1947): “A useful convergence theorem for probability distributions,” *The Annals of Mathematical Statistics*, 18, 434-438. · [DOI 10.1214/aoms/1177730390](https://doi.org/10.1214/aoms/1177730390)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L304-L389)

---

### Definition (3.19 non-central chi-square distribution)

**Depends on:** Definition (3.16 chi-square distribution), Definition (3.6 Poisson distribution)

**Statement.**
A **Non-Central Chi-Square** random variable, typically written $X \sim \chi _ {r}^{2}(\lambda)$ or $\chi^{2}(r, \lambda)$, has density

$$
    f(x)=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {r+2 i}(x), \quad x\gt0 \qquad (3.4)
$$

where $f _ {r}(x)$ is the $\chi _ {r}^{2}$ density function (3.2). This is a weighted average of chi-square densities with Poisson weights. The non-central chi-square is used for theoretical analysis in the multivariate normal model and in asymptotic statistics. The parameter $\lambda$ is called a **non-centrality parameter**.

**Referenced equations:**

$$
    \begin{aligned}
    f(x \mid r) & =\frac{1}{2^{r / 2} \Gamma(r / 2)} x^{r / 2-1} \exp (-x / 2), \quad x \geq 0 \qquad (3.2)\cr
    r & \gt0,
    \end{aligned}
$$

**Note (printed slip).** The text says plots of the $\chi _ r^2(\lambda)$ density for $r=3$ and $\lambda=0,2,4,6$ are displayed in Figure 3.4(c). Figure 3.4 has only panels (a) chi-square and (b) F, and the chapter prints no plot of the non-central density.

**Note (addendum).** Mathematical completion: Requires $r \gt 0$ and ${\lambda \ge 0}$ (using $0^{0} = 1$ at $\lambda = 0$ and setting $f(x) = 0$ for $x \le 0$; Gupta and Nagar (1999, Definition 3.5.1) and Gupta and Nagar (1999, Theorem 3.5.4) at dimension ${1}$; Johnson, Kotz, and Balakrishnan (1995, Chapter 29)). For every $x \gt 0$, the series (3.4) has nonnegative terms and converges everywhere (since $f _ {r+2i}(x) = \frac{x^{r/2-1}e^{-x/2}}{2^{r/2}\Gamma(r/2+i)}(x/2)^{i}$), and Tonelli's Theorem for series of nonnegative functions (Bass (2024, Proposition 7.6); equivalently `Theorem A.25` applied to the increasing partial sums) gives $\int _ {0}^{\infty} f(x)\thinspace dx = \sum _ {i=0}^{\infty} \frac{e^{-\lambda/2}(\lambda/2)^{i}}{i!}\int _ {0}^{\infty} f _ {r+2i}(x)\thinspace dx = 1$, realized hierarchically (`Definition (4.24 hierarchical distribution)`) by drawing $N \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda/2)$ and $X \mid (N = i) \sim \chi _ {r+2i}^{2}$ (satisfying the derivative-shift recurrence in `Result (15.9 noncentral chi-square density recurrence)`). To derive (3.4) when $r \in ℕ$ and $Z \sim \mathrm{N}(\mu, 𝑰 _ {r})$ with $\lambda = \mu^{\prime}\mu$, choose an orthogonal matrix $𝑯$ with first row $\mu^{\prime}/\sqrt{\lambda}$ (for ${\lambda \gt 0}$); by Theorem 5.15, $U = 𝑯Z \sim \mathrm{N}((\sqrt{\lambda}, 0, \dots, 0)^{\prime}, 𝑰 _ {r})$ satisfies $Z^{\prime}Z = U^{\prime}U = (U _ {1})^{2} + \sum _ {j=2}^{r} U _ {j}^{2}$. For $y \gt 0$, $W = U _ {1}^{2}$ has density $f _ {W}(y) = \frac{1}{2\sqrt{y}}[\phi(\sqrt{y}-\sqrt{\lambda}) + \phi(-\sqrt{y}-\sqrt{\lambda})] = \frac{e^{-(y+\lambda)/2}}{\sqrt{2\pi y}}\cosh(\sqrt{\lambda y}) = \frac{e^{-(y+\lambda)/2}}{\sqrt{2\pi y}}\sum _ {i=0}^{\infty} \frac{(\lambda y)^{i}}{(2i)!}$; applying Legendre's Duplication Formula (part 7 of Theorem A.28 at $i + 1/2$, $(2i)! = \pi^{-1/2}2^{2i}i!\thinspace\Gamma(i + 1/2){}$) rewrites $f _ {W}(y) = \sum _ {i=0}^{\infty} \frac{e^{-\lambda/2}(\lambda/2)^{i}}{i!} f _ {1+2i}(y)$, and convolving termwise via Tonelli's Theorem with $\sum _ {j=2}^{r} U _ {j}^{2} \sim \chi _ {r-1}^{2}$ (Theorem 4.25 and Theorem 3.2) yields (3.4) (used for local power and post-selection distributions in companion `hansen_2022_econometrics :: Definition (28.32 non-central chi-square density expansion)`, `hansen_2022_econometrics :: Theorem 28.16`, and `hansen_2022_econometrics :: Theorem 28.17`).

**Note.** Section 3.19 Non-Central Chi-Square. Source passage: Ch_03/Ch_03.md, lines 463-469; manuscript p. 64-65.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html)

---

### Result (3.19 central chi-square special case)

**Depends on:** Definition (3.19 non-central chi-square distribution), Definition (3.16 chi-square distribution)

**Regime.** Non-centrality parameter $\lambda=0$.

**Delivers.** Reduction to the central chi-square law.

**Statement.**
The non-central chi-square includes the chi-square as a special case when $\lambda=0$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $\lambda = 0$ special case): Under the standard power-series convention $0^{0} = 1$ and $0^{i} = 0$ for all $i \ge 1$, setting $\lambda = 0$ in (3.4) annihilates every summand with $i \ge 1$ (matching $\mathop{\mathrm{Poisson}}\nolimits(0) = \delta _ {0}$ in `Definition (3.6 Poisson distribution)`) and leaves the single $i = 0$ term $\frac{e^{0}}{0!}0^{0}f _ {r}(x) = f _ {r}(x)$ for $x \gt 0$, recovering the central $\chi _ {r}^{2}$ density (3.2) of `Definition (3.16 chi-square distribution)`.

**Note.** Section 3.19 Non-Central Chi-Square. Source passage: Ch_03/Ch_03.md, lines 471-471; manuscript p. 65.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L393-L405)

---

### Result (3.19 non-central chi-square moments)

**Depends on:** Definition (3.19 non-central chi-square distribution)

**Regime.** One non-central chi-square variable with parameters $r$ and $\lambda$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =r+\lambda \cr
    \mathop{\mathrm{var}}\nolimits[X] & =2(r+2 \lambda) .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of non-central chi-square moments, MGF, and convolution): Assume $r \gt 0$ and ${\lambda \ge 0}$, and let $N \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda/2)$, so `Result (3.6 Poisson moments)` gives $𝔼[N] = \mathop{\mathrm{var}}\nolimits[N] = \lambda/2$ and $𝔼[N^{2}] = \lambda/2 + \lambda^{2}/4$. Because all summands in (3.4) are nonnegative on $(0, \infty)$, Tonelli's Theorem for series of nonnegative functions (Bass (2024, Proposition 7.6); equivalently `Theorem A.25` applied to the increasing partial sums) and `Result (3.16 chi-square moments)` give $𝔼[X] = \sum _ {i=0}^{\infty} ℙ[N=i]\int _ {0}^{\infty} xf _ {r+2i}(x)\thinspace dx = 𝔼[r + 2N] = r + \lambda$, and $𝔼[X^{2}]$ ${} = \sum _ {i=0}^{\infty} ℙ[N=i]\int _ {0}^{\infty} x^{2}f _ {r+2i}(x)\thinspace dx$ ${} = 𝔼[2(r + 2N) + (r + 2N)^{2}]$ ${} = 2(r + \lambda) + r^{2} + 4r(\lambda/2) + 4(\lambda/2 + \lambda^{2}/4)$ ${} = (r + \lambda)^{2} + 2(r + 2\lambda)$, whence $\mathop{\mathrm{var}}\nolimits[X] = 2(r + 2\lambda)$ (also immediate from Theorem 4.14: $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[2(r + 2N)] + \mathop{\mathrm{var}}\nolimits[r + 2N] = 2(r + \lambda) + 4(\lambda/2) = 2(r + 2\lambda){}$). Similarly, by Tonelli's Theorem and Theorem 3.2, $M _ {X}(t)$ is finite if and only if $t \lt 1/2$, where $M _ {X}(t) = \sum _ {i=0}^{\infty} \frac{e^{-\lambda/2}(\lambda/2)^{i}}{i!}(1 - 2t)^{-(r+2i)/2} = (1 - 2t)^{-r/2}\exp\left(\frac{\lambda t}{1 - 2t}\right)$ (giving cumulants $\kappa _ {k} = 2^{k-1}(k-1)!(r + k\lambda)$, while $M _ {X}(t) = +\infty$ for $t \ge 1/2$); hence independent $\chi _ {r _ {1}}^{2}(\lambda _ {1})$ and $\chi _ {r _ {2}}^{2}(\lambda _ {2})$ variables sum to $\chi _ {r _ {1}+r _ {2}}^{2}(\lambda _ {1}+\lambda _ {2})$.

**Note.** Section 3.19 Non-Central Chi-Square. Source passage: Ch_03/Ch_03.md, lines 473-478; manuscript p. 65.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L407-L534). Also: [`result_3_19_non_central_chi_square_moments_real`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L536-L542)

---

### Definition (3.20 beta distribution and beta function)

**Depends on:** Definition A.20

**Statement.**
A **Beta** random variable has density

$$
    \begin{aligned}
    f(x \mid \alpha, \beta) & =\frac{1}{B(\alpha, \beta)} x^{\alpha-1}(1-x)^{\beta-1}, \quad 0 \leq x \leq 1 \cr
    \alpha & \gt0 \cr
    \beta & \gt0
    \end{aligned}
$$

where

$$
    B(\alpha, \beta)=\int _ {0}^{1} t^{\alpha-1}(1-t)^{\beta-1} d t=\frac{\Gamma(\alpha) \Gamma(\beta)}{\Gamma(\alpha+\beta)}
$$

is the beta function, and $\Gamma(\alpha)$ is the gamma function (Definition A.20).

**Note (addendum).** Mathematical completion: When ${0 \lt \alpha \lt 1}$ (resp. ${0 \lt \beta \lt 1}$), $x^{\alpha-1}$ (resp. $(1-x)^{\beta-1}$) diverges at $x = 0$ (resp. $x = 1$), and $\alpha = 1$ or $\beta = 1$ uses $0^{0} = 1$ at the endpoints, so the density is canonically supported on $(0, 1)$ with $f(x \mid \alpha, \beta) = 0$ outside $(0, 1)$ (Gupta and Nagar (1999, Definition 5.2.1); Johnson, Kotz, and Balakrishnan (1995, Chapter 25); specializing to $U(0, 1)$ at $\alpha = \beta = 1$ and the arcsine density $(\pi\sqrt{x(1-x)})^{-1}$ at $\alpha = \beta = 1/2$). For all ${\alpha \gt 0, \beta \gt 0}$, $B(\alpha, \beta) \in (0, \infty)$ because $t^{\alpha-1}(1-t)^{\beta-1}$ is bounded by $\max(1, 2^{1-\beta})t^{\alpha-1}$ on $(0, 1/2]$ and by $\max(1, 2^{1-\alpha})(1-t)^{\beta-1}$ on $[1/2, 1)$, ensuring $\int _ {0}^{1} f(x \mid \alpha, \beta)\thinspace dx = 1$. To prove $B(\alpha, \beta) = \frac{\Gamma(\alpha)\Gamma(\beta)}{\Gamma(\alpha+\beta)}$ (Gupta and Nagar (1999, Theorem 1.4.2) at dimension ${1}$), apply Tonelli's Theorem (Theorem A.23) to $\Gamma(\alpha)\Gamma(\beta) = \int _ {0}^{\infty}\int _ {0}^{\infty} u^{\alpha-1}v^{\beta-1}e^{-(u+v)}\thinspace du\thinspace dv$ and change variables via the diffeomorphism $(s, x) = (u + v, \frac{u}{u+v}) : (0, \infty)^{2} \to (0, \infty) \times (0, 1)$, whose inverse $(u, v) = (s x, s(1-x))$ has Jacobian determinant $\frac{\partial(u,v)}{\partial(s,x)} = x(-s) - s(1-x) = -s$ ($\vert-s\vert = s \gt 0$, Theorem 4.24): this factors $\Gamma(\alpha)\Gamma(\beta) = (\int _ {0}^{\infty} s^{\alpha+\beta-1}e^{-s}\thinspace ds)(\int _ {0}^{1} x^{\alpha-1}(1-x)^{\beta-1}\thinspace dx) = \Gamma(\alpha+\beta)B(\alpha, \beta)$, and simultaneously proves that for independent $U \sim \mathop{\mathrm{gamma}}\nolimits(\alpha, \theta)$ and $V \sim \mathop{\mathrm{gamma}}\nolimits(\beta, \theta)$ (${\theta \gt 0}$), $U + V \sim \mathop{\mathrm{gamma}}\nolimits(\alpha+\beta, \theta)$ and $\frac{U}{U+V} \sim \mathop{\mathrm{Beta}}\nolimits(\alpha, \beta)$ are independent (see also `Example (16.7 Beta)` for Binomial–Beta conjugacy).

**Note.** Section 3.20 Beta Distribution. Source passage: Ch_03/Ch_03.md, lines 484-500; manuscript p. 65.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html)

---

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

---

### Definition (3.21 Pareto distribution)

**Depends on:** none

**Statement.**
A **Pareto** random variable has density

$$
    \begin{aligned}
    f(x \mid \alpha, \beta) & =\frac{\alpha \beta^{\alpha}}{x^{\alpha+1}} \quad x \geq \beta \cr
    \alpha & \gt0, \cr
    \beta & \gt0 .
    \end{aligned}
$$

It is used to model thick-tailed distributions. The parameter $\alpha$ controls the rate at which the tail of the density declines to zero.

**Note (addendum).** Mathematical completion: Setting $f(x \mid \alpha, \beta) = 0$ for $x \lt \beta$, for all ${\alpha \gt 0}$ and ${\beta \gt 0}$ we have $f(x \mid \alpha, \beta) \gt 0$ on $[\beta, \infty)$ and $\int _ {-\infty}^{\infty} f(x \mid \alpha, \beta)\thinspace dx = \alpha\beta^{\alpha}\int _ {\beta}^{\infty} x^{-\alpha-1}\thinspace dx = \beta^{\alpha}\left[-x^{-\alpha}\right] _ {\beta}^{\infty} = 1$, with CDF $F(x \mid \alpha, \beta) = (1 - (\beta/x)^{\alpha})\mathbb{1}\lbrace x \ge \beta\rbrace$ (Johnson, Kotz, and Balakrishnan (1994, Chapter 20)). Equivalently, $X \sim \mathop{\mathrm{Pareto}}\nolimits(\alpha, \beta)$ if and only if $\log(X/\beta) \sim \mathop{\mathrm{exponential}}\nolimits(1/\alpha)$ (`Definition (3.9 exponential distribution)`), the conditional exceedance law is scale-invariant ($X \mid (X \ge c) \sim \mathop{\mathrm{Pareto}}\nolimits(\alpha, c)$ for all $c \ge \beta$), and the survival tail $1 - F(x \mid \alpha, \beta) = \beta^{\alpha}x^{-\alpha}$ is regularly varying of index $-\alpha$, placing $\mathop{\mathrm{Pareto}}\nolimits(\alpha, \beta)$ in the Fréchet maximum domain of attraction $D(\Phi _ {\alpha})$ (Resnick (1987, Proposition 1.11)).

**Note.** Section 3.21 Pareto Distribution. Source passage: Ch_03/Ch_03.md, lines 514-524; manuscript p. 65.

**Note (references).** (1) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1994): *Continuous Univariate Distributions*, Volume 1, Second Edition, Wiley. · [ISBN 0-471-58495-9](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584959,descCd-description.html) (2) Resnick, Sidney I. (1987): *Extreme Values, Regular Variation, and Point Processes*, Springer. · [DOI 10.1007/978-0-387-75953-1](https://doi.org/10.1007/978-0-387-75953-1)

---

### Result (3.21 Pareto moments)

**Depends on:** Definition (3.21 Pareto distribution)

**Regime.** One Pareto variable with ${\beta\gt0}$. The mean requires ${\alpha\gt1}$ and the variance requires ${\alpha\gt2}$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\frac{\alpha \beta}{\alpha-1} \quad \text { if } \alpha\gt1 \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\frac{\alpha \beta^{2}}{(\alpha-1)^{2}(\alpha-2)} \quad \text { if } \alpha\gt2 .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Pareto moments and moment threshold): Let ${\alpha \gt 0}$, ${\beta \gt 0}$, and $p \in ℝ$. Since $X \ge \beta \gt 0$ almost surely, $𝔼[X^{p}] = \alpha\beta^{\alpha}\int _ {\beta}^{\infty} x^{p-\alpha-1}\thinspace dx$ converges if and only if $p - \alpha - 1 \lt -1$, i.e., $p \lt \alpha$, in which case $𝔼[X^{p}] = \alpha\beta^{\alpha}\left[\frac{x^{p-\alpha}}{p-\alpha}\right] _ {\beta}^{\infty} = \frac{\alpha\beta^{p}}{\alpha - p} \lt \infty$; for $p \ge \alpha$, $x^{p-\alpha-1} \ge \beta^{p-\alpha}x^{-1}$ on $[\beta, \infty)$ gives $𝔼[X^{p}] = +\infty$ (so $𝔼[X] = +\infty$ for ${0 \lt \alpha \le 1}$ and $\mathop{\mathrm{var}}\nolimits[X] = +\infty$ for ${1 \lt \alpha \le 2}$). Taking $p = 1$ (${\alpha \gt 1}$) yields $𝔼[X] = \frac{\alpha\beta}{\alpha-1}$, and taking $p = 2$ (${\alpha \gt 2}$) yields $𝔼[X^{2}] = \frac{\alpha\beta^{2}}{\alpha-2}$, so $\mathop{\mathrm{var}}\nolimits[X] = \frac{\alpha\beta^{2}}{\alpha-2} - \frac{\alpha^{2}\beta^{2}}{(\alpha-1)^{2}} = \frac{\alpha\beta^{2}}{(\alpha-1)^{2}(\alpha-2)}$. For every $t \gt 0$, choosing an integer $k \ge \alpha$ gives $e^{tx} \ge \frac{(tx)^{k}}{k!}$ on $[\beta, \infty)$, so $M _ {X}(t) = +\infty$ for all $t \gt 0$ (while $M _ {X}(t) \le e^{\beta t} \lt \infty$ for $t \le 0$).

**Note.** Section 3.21 Pareto Distribution. Source passage: Ch_03/Ch_03.md, lines 526-531; manuscript p. 65.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L746-L757). Also: [`result_3_21_pareto_moments_not_integrable_pow`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L759-L783), [`result_3_21_pareto_moments_not_integrable`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L785-L792), [`result_3_21_pareto_moments_not_memLp_two`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L794-L801)

---

### Definition (3.22 lognormal distribution)

**Depends on:** Definition (3.12 normal distribution)

**Statement.**
A **Lognormal** random variable has density

$$
    \begin{aligned}
    f(x \mid \theta, v) & =\frac{1}{\sqrt{2 \pi v}} x^{-1} \exp \left(-\frac{(\log x-\theta)^{2}}{2 v}\right), \quad x\gt0 \cr
    \theta & \in ℝ \cr
    v & \gt0 .
    \end{aligned}
$$

The name comes from the fact that $\log (X) \sim \mathrm{N}(\theta, v)$. It is very common in applied econometrics to apply a normal model to variables after taking logarithms, which implicitly is applying a lognormal model to the levels. The lognormal distribution is highly skewed with a thick right tail.

**Note (addendum).** Mathematical completion: Setting $f(x \mid \theta, v) = 0$ for $x \le 0$, the smooth strictly increasing bijection $y \mapsto x = e^{y}$ from $ℝ$ onto $(0, \infty)$ has inverse $y = \log x$ with Jacobian $dy/dx = x^{-1} \gt 0$ (Theorem 2.4; Johnson, Kotz, and Balakrishnan (1994, Chapter 14)). Hence if $Y \sim \mathrm{N}(\theta, v)$ ($\theta \in ℝ, v \gt 0$) and $X = \exp(Y)$, change of variables gives $f _ {X}(x) = f _ {Y}(\log x)x^{-1} = f(x \mid \theta, v)$ for $x \gt 0$, confirming $\int _ {0}^{\infty} f(x \mid \theta, v)\thinspace dx = \int _ {-\infty}^{\infty} f _ {Y}(y)\thinspace dy = 1$, $\log(X) \sim \mathrm{N}(\theta, v)$, CDF $F(x \mid \theta, v) = \Phi((\log x - \theta)/\sqrt{v})$ for $x \gt 0$ (${0}$ for $x \le 0$), median $e^{\theta}$, and unique mode $e^{\theta - v}$ (used for wage distributions and random-coefficients demand in `Example (10.17 fitting log-normal wages)`, `Example (11.8 log normal)`, companion `hansen_2022_econometrics :: Example (2.2 mean and log wages)`, and `hansen_2022_econometrics :: Definition (26.12 BLP contraction mapping and nonlinear GMM estimator)`).

**Note.** Section 3.22 Lognormal Distribution. Source passage: Ch_03/Ch_03.md, lines 543-553; manuscript p. 66.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1994): *Continuous Univariate Distributions*, Volume 1, Second Edition, Wiley. · [ISBN 0-471-58495-9](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584959,descCd-description.html)

---

### Result (3.22 lognormal moments)

**Depends on:** Definition (3.22 lognormal distribution)

**Regime.** One lognormal variable with $\theta\in ℝ$ and $v\gt0$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\exp (\theta+v / 2) \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\exp (2 \theta+2 v)-\exp (2 \theta+v) .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of lognormal moments and MGF nonexistence): Representing $X = \exp(Y)$ with $Y \sim \mathrm{N}(\theta, v)$ ($\theta \in ℝ, v \gt 0$) as in `Definition (3.22 lognormal distribution)`, for every $p \in ℝ$ `Result (3.12 normal moments)` gives $𝔼[X^{p}] = 𝔼[e^{pY}] = M _ {Y}(p) = \exp(p\theta + \frac{1}{2}p^{2}v) \lt \infty$. Setting $p = 1$ and $p = 2$ yields $𝔼[X] = \exp(\theta + v/2) \gt e^{\theta}$ (strict Jensen inequality since $v \gt 0$) and $𝔼[X^{2}] = \exp(2\theta + 2v)$, whence $\mathop{\mathrm{var}}\nolimits[X] = \exp(2\theta + 2v) - \exp(2\theta + v) = \exp(2\theta + v)(e^{v} - 1)$. Although all real moments $𝔼[X^{p}]$ are finite, for every $t \gt 0$ we have $t e^{y} - \frac{(y-\theta)^{2}}{2v} \to +\infty$ as $y \to +\infty$, so $M _ {X}(t) = \int _ {-\infty}^{\infty} (2\pi v)^{-1/2}\exp(te^{y} - \frac{(y-\theta)^{2}}{2v})\thinspace dy = +\infty$ for all $t \gt 0$ (while $M _ {X}(t) \le 1 \lt \infty$ for $t \le 0$). Moreover, the lognormal law is not uniquely determined by its integer moments (Heyde (1963)): for ${\vert\epsilon\vert \le 1}$, $g _ {\epsilon}(x) := f(x \mid 0, 1)[1 + \epsilon\sin(2\pi\log x)]$ ($x \gt 0$) is a distinct density for ${\epsilon \ne 0}$, yet substituting $u = \log x - k$ gives $\int _ {0}^{\infty} x^{k}f(x \mid 0, 1)\sin(2\pi\log x)\thinspace dx = \frac{e^{k^{2}/2}}{\sqrt{2\pi}}\int _ {-\infty}^{\infty} e^{-u^{2}/2}\sin(2\pi(u+k))\thinspace du = 0$ for every $k \in ℤ$ by oddness.

**Note.** Section 3.22 Lognormal Distribution. Source passage: Ch_03/Ch_03.md, lines 555-560; manuscript p. 66.

**Note (references).** (1) Heyde, C. C. (1963): “On a property of the lognormal distribution,” *Journal of the Royal Statistical Society: Series B*, 25, 392-393. · [DOI 10.1111/j.2517-6161.1963.tb00521.x](https://doi.org/10.1111/j.2517-6161.1963.tb00521.x)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L805-L840)

---

### Definition (3.23 Weibull distribution)

**Depends on:** none

**Statement.**
A **Weibull** random variable has density and distribution function

$$
    \begin{aligned}
    f(x \mid \alpha, \lambda) & =\frac{\alpha}{\lambda}\left(\frac{x}{\lambda}\right)^{\alpha-1} \exp \left(-\left(\frac{x}{\lambda}\right)^{\alpha}\right), \quad x \geq 0 \cr
    F(x \mid \alpha, \lambda) & =1-\exp \left(-\left(\frac{x}{\lambda}\right)^{\alpha}\right) \cr
    \alpha & \gt0 \cr
    \lambda & \gt0 .
    \end{aligned}
$$

The Weibull distribution is used in survival analysis. The parameter $\alpha$ controls the shape and the parameter $\lambda$ controls the scale.

**Note (printed slip).** The sentence on Figure 3.6(a) and the legend of that figure write $k=1/2,1,2,4$ for the shape parameter. This $k$ is the $\alpha$ of the Weibull density.

**Note (addendum).** Mathematical completion: Extend $F(x \mid \alpha, \lambda) = 0$ and $f(x \mid \alpha, \lambda) = 0$ for $x \lt 0$, and note that at $x = 0$, $(x/\lambda)^{\alpha-1}$ diverges when ${0 \lt \alpha \lt 1}$ and uses $0^{0} = 1$ when $\alpha = 1$ (Johnson, Kotz, and Balakrishnan (1994, Chapter 21)). For ${\alpha \gt 0}$ and ${\lambda \gt 0}$, $x \mapsto (x/\lambda)^{\alpha}$ increases continuously from ${0}$ to $+\infty$ on $[0, \infty)$, so $F(\cdot \mid \alpha, \lambda)$ satisfies Theorem 2.2 with $F(0 \mid \alpha, \lambda) = 0$ and $F'(x \mid \alpha, \lambda) = f(x \mid \alpha, \lambda) \gt 0$ on $(0, \infty)$, confirming $\int _ {0}^{\infty} f(x \mid \alpha, \lambda)\thinspace dx = 1$. Its hazard rate $h(x) = \frac{f(x \mid \alpha, \lambda)}{1 - F(x \mid \alpha, \lambda)} = \frac{\alpha}{\lambda}\left(\frac{x}{\lambda}\right)^{\alpha-1}$ is strictly decreasing for ${0 \lt \alpha \lt 1}$, constant at $\alpha = 1$, and strictly increasing for ${\alpha \gt 1}$; for i.i.d. draws, $n^{1/\alpha}\min(X _ {1}, \dots, X _ {n}) \sim \mathop{\mathrm{Weibull}}\nolimits(\alpha, \lambda)$ is minimum-stable (corresponding under negation to Type III extreme value $\Psi _ {\alpha}$ in Resnick (1987, Proposition 0.3)), while its upper tail lies in the Gumbel maximum domain $D(\Lambda)$ by Resnick (1987, Proposition 1.1).

**Note.** Section 3.23 Weibull Distribution. Source passage: Ch_03/Ch_03.md, lines 566-577; manuscript p. 66-67.

**Note (references).** (1) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1994): *Continuous Univariate Distributions*, Volume 1, Second Edition, Wiley. · [ISBN 0-471-58495-9](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584959,descCd-description.html) (2) Resnick, Sidney I. (1987): *Extreme Values, Regular Variation, and Point Processes*, Springer. · [DOI 10.1007/978-0-387-75953-1](https://doi.org/10.1007/978-0-387-75953-1)

---

### Result (3.23 Weibull moments)

**Depends on:** Definition (3.23 Weibull distribution), Definition A.20

**Regime.** One Weibull variable with shape ${\alpha\gt0}$ and scale ${\lambda\gt0}$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\lambda \Gamma(1+1 / \alpha) \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\lambda^{2}\left(\Gamma(1+2 / \alpha)-(\Gamma(1+1 / \alpha))^{2}\right)
    \end{aligned}
$$

where $\Gamma(\alpha)$ is the gamma function (Definition A.20).

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Weibull moments and MGF domain): For ${\alpha \gt 0}$, ${\lambda \gt 0}$, and real $p \in ℝ$, substituting $u = (x/\lambda)^{\alpha}$ ($x = \lambda u^{1/\alpha}$, $f(x \mid \alpha, \lambda)\thinspace dx = e^{-u}\thinspace du$) on $(0, \infty)$ and applying Definition A.20 shows that $𝔼[X^{p}] = \lambda^{p}\int _ {0}^{\infty} u^{p/\alpha}e^{-u}\thinspace du$ is finite if and only if $p \gt -\alpha$ ($+\infty$ for $p \le -\alpha$), where $𝔼[X^{p}] = \lambda^{p}\Gamma(1 + p/\alpha)$ (cf. Resnick (1987, Proposition 2.1)). Setting $p = 1$ and $p = 2$ gives $𝔼[X] = \lambda\Gamma(1 + 1/\alpha)$ and $𝔼[X^{2}] = \lambda^{2}\Gamma(1 + 2/\alpha)$, so $\mathop{\mathrm{var}}\nolimits[X] = \lambda^{2}(\Gamma(1 + 2/\alpha) - (\Gamma(1 + 1/\alpha))^{2})$. Its MGF domain depends sharply on $\alpha$: when ${\alpha \gt 1}$, $(x/\lambda)^{\alpha} - tx \to +\infty$ as $x \to +\infty$ for every $t \in ℝ$, so $M _ {X}(t) = \sum _ {k=0}^{\infty} \frac{(\lambda t)^{k}}{k!}\Gamma(1 + k/\alpha) \lt \infty$ for all $t \in ℝ$; when $\alpha = 1$, $X \sim \mathop{\mathrm{exponential}}\nolimits(\lambda)$ has $M _ {X}(t) = (1 - \lambda t)^{-1}$ for $t \lt 1/\lambda$ and $+\infty$ for $t \ge 1/\lambda$; when ${0 \lt \alpha \lt 1}$, $tx - (x/\lambda)^{\alpha} \to +\infty$ for every $t \gt 0$, so $M _ {X}(t) = +\infty$ for all $t \gt 0$ (and $M _ {X}(t) \le 1 \lt \infty$ for $t \le 0$).

**Note.** Section 3.23 Weibull Distribution. Source passage: Ch_03/Ch_03.md, lines 579-586; manuscript p. 67.

**Note (references).** (1) Resnick, Sidney I. (1987): *Extreme Values, Regular Variation, and Point Processes*, Springer. · [DOI 10.1007/978-0-387-75953-1](https://doi.org/10.1007/978-0-387-75953-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L979-L1020)

---

### Result (3.23 power of an exponential variable)

**Depends on:** Definition (3.23 Weibull distribution), Definition (3.9 exponential distribution)

**Regime.** One exponential variable with scale $\lambda$ and the positive Weibull shape $\alpha$.

**Delivers.** Weibull distribution of the power transformation.

**Statement.**
If $Y \sim \mathop{\mathrm{exponential}}\nolimits(\lambda)$ then $X=Y^{1 / \alpha} \sim \mathop{\mathrm{Weibull}}\nolimits\left(\alpha, \lambda^{1 / \alpha}\right)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $Y^{1/\alpha} \sim \mathop{\mathrm{Weibull}}\nolimits(\alpha, \lambda^{1/\alpha}){}$): Assume ${\lambda \gt 0}$ and ${\alpha \gt 0}$. Since $Y \sim \mathop{\mathrm{exponential}}\nolimits(\lambda)$ (`Definition (3.9 exponential distribution)`) satisfies $Y \ge 0$ almost surely and $y \mapsto y^{1/\alpha}$ is strictly increasing on $[0, \infty)$ with inverse $x^{\alpha}$, we have $ℙ[X \le x] = 0$ for $x \lt 0$ and, for $x \ge 0$, $ℙ[X \le x] = ℙ[Y^{1/\alpha} \le x] = ℙ[Y \le x^{\alpha}] = 1 - \exp(-x^{\alpha}/\lambda) = 1 - \exp(-(x/\lambda^{1/\alpha})^{\alpha})$, matching the $\mathop{\mathrm{Weibull}}\nolimits(\alpha, \lambda^{1/\alpha})$ CDF in `Definition (3.23 Weibull distribution)` (conversely, if $W \sim \mathop{\mathrm{Weibull}}\nolimits(\alpha, \lambda)$, then $W^{\alpha} \sim \mathop{\mathrm{exponential}}\nolimits(\lambda^{\alpha}){}$).

**Note.** Section 3.23 Weibull Distribution. Source passage: Ch_03/Ch_03.md, lines 596-596; manuscript p. 67.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L1082-L1152)

---

### Definition (3.24 Type I extreme value distribution)

**Depends on:** none

**Statement.**
The **Type I Extreme Value** distribution (also known as the **Gumbel**) takes two forms. The density and distribution functions for the most common case are

$$
    \begin{aligned}
    & f(x)=\exp (-x) \exp (-\exp (-x)), \quad x \in ℝ \cr
    & F(x)=\exp (-\exp (-x)) .
    \end{aligned}
$$

The density and distriubtion functions for the alternative (minimum) case are

$$
    \begin{aligned}
    & f(x)=\exp (x) \exp (-\exp (x)), \quad x \in ℝ \cr
    & F(x)=1-\exp (-\exp (x)) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: In the first (maximum / standard Gumbel) form ($\Lambda(x)$ in Resnick (1987, Proposition 0.3); Johnson, Kotz, and Balakrishnan (1995, Chapter 22)), $F(x) = \exp(-e^{-x}) \in (0, 1)$ satisfies Theorem 2.2 with $F'(x) = e^{-x}\exp(-e^{-x}) = f(x) \gt 0$ (unique mode at $x = 0$ and median $-\log(\log 2){}$); the alternative (minimum) form $1 - \exp(-e^{x})$ is the exact law of $-X$ since $ℙ[-X \le x] = 1 - F(-x) = 1 - \exp(-e^{x})$ with derivative $e^{x}\exp(-e^{x}) \gt 0$. Substituting $y = e^{-x} \in (0, \infty)$ ($x = -\log y$, $f(x)\thinspace dx = e^{-y}\thinspace dy$) in the maximum form yields $M _ {X}(t) = \int _ {0}^{\infty} y^{-t}e^{-y}\thinspace dy$, which is finite if and only if $t \lt 1$, where Definition A.20 gives $M _ {X}(t) = \Gamma(1 - t)$ (and $M _ {X}(t) = +\infty$ for $t \ge 1$, while $M _ {-X}(t) = \Gamma(1 + t)$ iff $t \gt -1$ in the minimum form). Differentiating under the integral sign (Theorem 2.17; Resnick (1987, Proposition 2.1), $𝔼[X^{k}] = (-1)^{k}\Gamma^{(k)}(1){}$) yields the Euler–Mascheroni mean $𝔼[X] = -\Gamma'(1) = \gamma _ {\mathrm{Euler}} \approx 0.5772156649$ (`Real.eulerMascheroniConstant` in `Mathlib`; $-\gamma _ {\mathrm{Euler}}$ in the minimum form) and variance $\mathop{\mathrm{var}}\nolimits[X] = \mathop{\mathrm{var}}\nolimits[-X] = \frac{d^{2}}{dt^{2}}\log\Gamma(1-t)\big\vert _ {t=0} = \sum _ {n=1}^{\infty} \frac{1}{n^{2}} = \frac{\pi^{2}}{6}$ (via Weierstrass's product $\frac{1}{\Gamma(z)} = ze^{\gamma _ {\mathrm{Euler}} z}\prod _ {n=1}^{\infty}(1 + \frac{z}{n})e^{-z/n}$). Maximum Gumbel errors generate McFadden's multinomial and GEV/nested logit models in companion `hansen_2022_econometrics :: Definition 26.1`, `hansen_2022_econometrics :: Definition 26.2`, and `hansen_2022_econometrics :: Theorem 26.1`.

**Note.** Section 3.24 Extreme Value Distribution. Source passage: Ch_03/Ch_03.md, lines 602-618; manuscript p. 67.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Johnson, Norman L., Samuel Kotz, and N. Balakrishnan (1995): *Continuous Univariate Distributions*, Volume 2, Second Edition, Wiley. · [ISBN 0-471-58494-0](https://gov.wiley.com/WileyCDA/WileyTitle/productCd-0471584940,descCd-description.html) (3) Resnick, Sidney I. (1987): *Extreme Values, Regular Variation, and Point Processes*, Springer. · [DOI 10.1007/978-0-387-75953-1](https://doi.org/10.1007/978-0-387-75953-1)

---

### Result (3.24 extreme value transformations)

**Depends on:** Definition (3.24 Type I extreme value distribution), Definition (3.9 exponential distribution), Definition (3.15 logistic distribution)

**Regime.** One unit-scale exponential variable in the first construction and two independent Type I extreme value variables in the second.

**Delivers.** Extreme value law of a negative logarithm and logistic law of a difference.

**Statement.**
If $Y \sim \mathop{\mathrm{exponential}}\nolimits(1)$ then $X=-\log Y \sim$ Type I extreme value. If $X _ {1}$ and $X _ {2}$ are independent Type I extreme value, then $Y=X _ {1}-X _ {2} \sim$ Logistic.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of extreme value and logistic transformations): (1) In the first claim, Type I extreme value refers specifically to the first (maximum) Gumbel form $F(x) = \exp(-\exp(-x))$ (whereas $+\log Y$ has the alternative minimum form $1 - \exp(-e^{x}){}$): for $Y \sim \mathop{\mathrm{exponential}}\nolimits(1)$ (`Definition (3.9 exponential distribution)`), $ℙ[Y \gt 0] = 1$ makes $X = -\log Y \in ℝ$ well-defined almost surely, and for all $x \in ℝ$, $ℙ[X \le x] = ℙ[Y \ge e^{-x}] = \exp(-e^{-x})$. (2) In the second claim, if $X _ {1}, X _ {2}$ are independent and both follow the maximum Gumbel form, setting $U _ {i} = \exp(-X _ {i})$ ($i = 1, 2$) gives independent $\mathop{\mathrm{exponential}}\nolimits(1)$ variables ($ℙ[U _ {i} \le u] = ℙ[X _ {i} \ge -\log u] = 1 - e^{-u}$ for $u \gt 0$), so $Y = X _ {1} - X _ {2} = \log U _ {2} - \log U _ {1} \sim \mathop{\mathrm{Logistic}}\nolimits$ by `Result (3.15 logistic transformations)` (and $M _ {X _ {1}-X _ {2}}(t) = \Gamma(1-t)\Gamma(1+t) = \frac{\pi t}{\sin(\pi t)}$ on $\vert t\vert \lt 1$, matching `Result (3.15 logistic moments)`); if $X _ {1}, X _ {2}$ instead follow the minimum Gumbel form, then $(-X _ {1}), (-X _ {2})$ are independent maximum Gumbel variables and $X _ {1} - X _ {2} = (-X _ {2}) - (-X _ {1}) \sim \mathop{\mathrm{Logistic}}\nolimits$ as well (explaining why two-alternative McFadden Gumbel utility maximization in companion `hansen_2022_econometrics :: Theorem 26.1` reduces to `hansen_2022_econometrics :: Definition (25.3 logit model)`).

**Note.** Section 3.24 Extreme Value Distribution. Source passage: Ch_03/Ch_03.md, lines 622-622; manuscript p. 67.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L1418-L1428). Also: [`result_3_24_extreme_value_transformations_part1_min`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L1430-L1440), [`result_3_24_extreme_value_transformations_part2_min`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L1442-L1462)

---

### Definition (3.25 mixture of normals)

**Depends on:** Definition (3.12 standard normal and scaled density notation)

**Statement.**
A **Mixture of Normals** density function is

$$
    \begin{aligned}
    f\left(x \mid p _ {1}, \mu _ {1}, \sigma _ {1}^{2}, \ldots, p _ {M}, \mu _ {M}, \sigma _ {M}^{2}\right) & =\sum _ {m=1}^{M} p _ {m} \phi _ {\sigma _ {m}}\left(x-\mu _ {m}\right) \cr
    \sum _ {m=1}^{M} p _ {m} & =1 .
    \end{aligned}
$$

$M$ is the number of mixture components.

**Note (addendum).** Mathematical completion: Well-posedness as a probability density requires an integer $M \ge 1$, nonnegative mixture weights $p _ {m} \ge 0$ for all $m \in \lbrace1, \dots, M\rbrace$ alongside $\sum _ {m=1}^{M} p _ {m} = 1$, component means $\mu _ {m} \in ℝ$, and component variances $\sigma _ {m}^{2} \gt 0$ with $\sigma _ {m} = +\sqrt{\sigma _ {m}^{2}} \gt 0$: if negative weights are allowed under $\sum _ {m=1}^{M} p _ {m} = 1$ (for instance $M = 2$, $p _ {1} = 3$, $p _ {2} = -2$, $\mu _ {1} = \mu _ {2} = 0$, $\sigma _ {1} = 1$, $\sigma _ {2} = 1/2$), then $f(0) = \frac{3 - 4}{\sqrt{2\pi}} = -\frac{1}{\sqrt{2\pi}} \lt 0$ violates Theorem 2.3. Under $p _ {m} \ge 0$ and $\sum _ {m=1}^{M} p _ {m} = 1$, $X$ has CDF $F(x) = \sum _ {m=1}^{M} p _ {m}\Phi((x - \mu _ {m})/\sigma _ {m})$ and is realized hierarchically (`Definition (4.24 hierarchical distribution)`; Robert and Casella (2004, Definition (the hierarchical decomposition of a distribution))) by drawing a latent component index $S \in \lbrace1, \dots, M\rbrace$ with $ℙ[S = m] = p _ {m}$ and $X \mid (S = m) \sim \mathrm{N}(\mu _ {m}, \sigma _ {m}^{2})$, giving $𝔼[X] = \bar{\mu} := \sum _ {m=1}^{M} p _ {m}\mu _ {m}$, $\mathop{\mathrm{var}}\nolimits[X] = \sum _ {m=1}^{M} p _ {m}\sigma _ {m}^{2} + \sum _ {m=1}^{M} p _ {m}(\mu _ {m} - \bar{\mu})^{2}$ (Theorem 4.13 and Theorem 4.14), and $M _ {X}(t) = \sum _ {m=1}^{M} p _ {m}\exp(\mu _ {m}t + \frac{1}{2}\sigma _ {m}^{2}t^{2}) \lt \infty$ for all $t \in ℝ$.

**Note.** Section 3.25 Mixtures of Normals. Source passage: Ch_03/Ch_03.md, lines 628-637; manuscript p. 68.

**Note (references).** (1) Robert, C. P. and G. Casella (2004). "Monte Carlo Statistical Methods." 2nd ed. Springer Texts in Statistics. Springer, New York. · [DOI 10.1007/978-1-4757-4145-2](https://doi.org/10.1007/978-1-4757-4145-2) · ISBN 978-1-4419-1939-7 (softcover reprint of the hardcover 2nd edition)

---

[Previous part](part_02.md) · End of [`ch03`](../ch03.md)
