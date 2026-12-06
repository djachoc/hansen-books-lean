[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.9 Rule-of-Thumb bandwidth)

**Depends on:** Definition (19.4 local linear estimator), Definition (19.8 AMSE and AIMSE)

**Statement.**
Theorem 19.3 and a little re-writing reveals that the optimal bandwidth equals

$$
    h _ {0}=\left(\frac{R _ {K}}{4}\right)^{1 / 5}\left(\frac{\bar{\sigma}^{2}}{n \bar{B}}\right)^{1 / 5} \simeq 0.58\left(\frac{\bar{\sigma}^{2}}{n \bar{B}}\right)^{1 / 5} \qquad (19.7)
$$

where the approximation holds for all single-peaked kernels by similar calculations ${ }^{3}$ as in Section 17.9 of *Probability and Statistics for Economists*.

A reference approach can be used to develop a rule-of-thumb for regression estimation. In particular, Fan and Gijbels (1996, Section 4.2) develop what they call the ROT (rule of thumb) bandwidth for the local linear estimator. We now describe their derivation.

First, set $w(x)=\mathbb{1}\left\lbrace\xi _ {1} \leq x \leq \xi _ {2}\right\rbrace$. Second, form a pilot or preliminary estimator of the regression function $m(x)$ using a $q^{t h}$-order polynomial regression

$$
    m(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2} x^{2}+\cdots+\beta _ {q} x^{q}
$$

for $q \geq 2$. (Fan and Gijbels (1996) suggest $q=4$ but this is not essential.) By least squares we obtain the coefficient estimates $\widehat{\beta} _ {0}, \ldots, \widehat{\beta} _ {q}$ and implied second derivative $\widehat{m}^{\prime \prime}(x)=2 \widehat{\beta} _ {2}+6 \widehat{\beta} _ {3} x+12 \widehat{\beta} _ {4} x^{2}+\cdots+q(q-1) \widehat{\beta} _ {q} x^{q-2}$. Third, notice that $\bar{B}$ can be written as an expectation

$$
    \bar{B}=𝔼\left[B(X)^{2} w(X)\right]=𝔼\left[\left(\frac{1}{2} m^{\prime \prime}(X)\right)^{2} \mathbb{1}\left\lbrace\xi _ {1} \leq X \leq \xi _ {2}\right\rbrace\right] .
$$

A moment estimator is

$$
    \widehat{B}=\frac{1}{n} \sum _ {i=1}^{n}\left(\frac{1}{2} \widehat{m}^{\prime \prime}\left(X _ {i}\right)\right)^{2} \mathbb{1}\left\lbrace\xi _ {1} \leq X _ {i} \leq \xi _ {2}\right\rbrace . \qquad (19.8)
$$

Fourth, assume that the regression error is homoskedastic $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$ so that $\bar{\sigma}^{2}=\sigma^{2}\left(\xi _ {2}-\xi _ {1}\right)$. Estimate $\sigma^{2}$ by the error variance estimate $\widehat{\sigma}^{2}$ from the preliminary regression. Plugging these into (19.7) we obtain the reference bandwidth

$$
    h _ {\mathrm{rot}}=0.58\left(\frac{\widehat{\sigma}^{2}\left(\xi _ {2}-\xi _ {1}\right)}{n \widehat{B}}\right)^{1 / 5} . \qquad (19.9)
$$

Fan and Gijbels (1996) call this the **Rule-of-Thumb (ROT) bandwidth**.

**Referenced equations:**

$$
    h _ {0}=\left(\frac{R _ {K} \bar{\sigma}^{2}}{4 \bar{B}}\right)^{1 / 5} n^{-1 / 5} . \qquad (19.6)
$$

**Note (addendum).** Mathematical completion: Across the normalized kernels in Table 19.1, the exact factor $(R _ {K}/4)^{1/5}$ in (19.7) equals $(3\sqrt{5}/100)^{1/5} \approx 0.5825$ (Epanechnikov), $(5\sqrt{7}/196)^{1/5} \approx 0.5832$ (Biweight), $(\sqrt{6}/36)^{1/5} \approx 0.5842$ (Triangular), and $(8\sqrt{\pi})^{-1/5} \approx 0.5884$ (Gaussian), while for the flat Rectangular kernel it is $(8\sqrt{3})^{-1/5} \approx 0.5911$. Algebraic well-posedness of $h _ {\mathrm{rot}} \gt 0$ in (19.9) requires $\xi _ {1} \lt \xi _ {2}$, $n \gt q + 1$ with at least $q + 1$ distinct regressor values $X _ {i}$ so the pilot $\text{degree-}q$ OLS estimator $\widehat{\beta}$ and residual variance $\widehat{\sigma}^{2} = (n - q - 1)^{-1}\sum _ {i=1}^{n}(Y _ {i} - \widehat{m} _ {\mathrm{pilot}}(X _ {i}))^{2}$ (or $n^{-1}\sum _ {i=1}^{n}\widehat{u} _ {i}^{2}$) are uniquely defined, $\widehat{\sigma}^{2} \gt 0$, and $\widehat{B} \gt 0$ (which requires at least one $X _ {i} \in [\xi _ {1}, \xi _ {2}]$ with $\widehat{m}''(X _ {i}) \ne 0$). Because $h _ {\mathrm{rot}}$ is data-dependent whereas `Theorem 19.1`, `Theorem 19.2`, and `Theorem 19.9` assume deterministic $h _ {n}$, asymptotic validity of plugging $\widehat{h} _ {n} = h _ {\mathrm{rot}}$ into $\widehat{m}(x, \widehat{h} _ {n})$ relies on $n^{1/5}\widehat{h} _ {n} \xrightarrow{p} c _ {\mathrm{rot}} \in (0, \infty)$ (when the pilot projection limit has $B _ {\mathrm{pilot}} \gt 0$ and $\sigma _ {\mathrm{pilot}}^{2} \gt 0$) together with stochastic equicontinuity of $(c) \mapsto \sqrt{n\cdot c n^{-1/5}}(\widehat{m}(x, c n^{-1/5}) - m(x) - (c n^{-1/5})^{2}B(x))$ for smooth kernels ($K \in C^{1}$).

**Note.** Footnote 3 notes that $(R _ K / 4)^{1/5}$ lies between ${0.58}$ and ${0.59}$ across single-peaked normalized kernels. Under a uniform reference density ($f'(x) = 0$), the optimal bandwidths for Nadaraya-Watson and local linear regression coincide, motivating (19.9) for both estimators. Section 19.9 Reference Bandwidth. Source passage: Ch_19/Ch_19.md, lines 334-368; manuscript p. 681-682.

**Note (references).** (1) Fan, Jianqing and Irene Gijbels (1996): *Local Polynomial Modelling and Its Applications*, Chapman-Hall. · [Digital reprint DOI 10.1201/9780203748725](https://doi.org/10.1201/9780203748725) · [Print ISBN 0-412-98321-4](https://openlibrary.org/isbn/0412983214)
