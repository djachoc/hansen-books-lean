[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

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
