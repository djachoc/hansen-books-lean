[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Definition (17.3 kernel density estimator)

**Depends on:** Condition (17.1 density estimation setting), Definition 17.1, Definition 17.3

**Statement.**
These considerations give rise to what is called the **kernel density estimator** of $f(x)$ :

$$
    \widehat{f}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) . \qquad (17.2)
$$

where $K(u)$ is a weighting function known as a **kernel function** and $h\gt0$ is a scalar known as a **bandwidth**. The estimator (17.2) is the sample average of the "kernel smooths" $h^{-1} K\left(\frac{X _ {i}-x}{h}\right)$. The estimator (17.2) was first proposed by Rosenblatt (1956) and Parzen (1962), and is often called the Rosenblatt or Rosenblatt-Parzen kernel density estimator.

**Note (addendum).** Mathematical completion: Well-posedness requires $n \ge 1$, $h \gt 0$, and Borel measurability of $K : ℝ \to ℝ$, ensuring that $(x, \omega) \mapsto \widehat{f}(x)(\omega)$ is jointly $ℬ(ℝ) \otimes ℱ$-measurable (Bass (2024, Theorem 11.3)). Historically, Rosenblatt (1956) introduced the centered moving-window difference quotient $\frac{F _ n(x + h) - F _ n(x - h)}{2h}$ of the empirical distribution function $F _ n(t) = n^{-1}\sum _ {i=1}^n \mathbb{1}\lbrace X _ i \le t\rbrace$ (`Definition (11.12 empirical distribution function)`), which Parzen (1962) generalized to arbitrary kernel weights in (17.2) (see also Li and Racine (2007, Theorem 1.1) and Tsybakov (2009, Section 1.2)). Note the sign convention inside (17.2): writing $K((X _ i - x)/h)$ rather than $K((x - X _ i)/h)$ expresses $\widehat{f}$ as the measure convolution $(\widetilde{K} _ h \ast ℙ _ n)(x) = \int _ {-\infty}^\infty \widetilde{K} _ h(x - v)\thinspace dℙ _ n(v)$ of the empirical measure $ℙ _ n = n^{-1}\sum _ {i=1}^n \delta _ {X _ i}$ with the reflected rescaled kernel $\widetilde{K} _ h(v) := h^{-1}K(-v/h)$; under symmetry $K(u) = K(-u)$ (item 2 of `Definition 17.1`), $\widetilde{K} _ h = K _ h$ and both conventions coincide identically. In companion nonparametric regression, $\widehat{f}(x)$ in (17.2) also serves directly as the random denominator of the Nadaraya–Watson kernel regression estimator in `hansen_2022_econometrics :: Definition (19.3 Nadaraya-Watson estimator)` (and Tsybakov (2009, Definition 1.7)).

**Note.** Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 39-45; manuscript p. 337.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (4) Parzen, Emanuel (1962): “On estimation of a probability density function and mode,” *The Annals of Mathematical Statistics*, 33, 1065-1076. · [DOI 10.1214/aoms/1177704472](https://doi.org/10.1214/aoms/1177704472) (5) Rosenblatt, Murrey (1956): “Remarks on some non-parametric estimates of a density function,” *Annals of Mathematical Statistics*, 27, 832-837. · [DOI 10.1214/aoms/1177728190](https://doi.org/10.1214/aoms/1177728190) (6) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)
