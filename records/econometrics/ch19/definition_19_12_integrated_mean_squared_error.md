[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.12 integrated mean-squared error)

**Depends on:** Definition (19.1 nonparametric regression model), Definition (19.8 AMSE and AIMSE)

**Statement.**
To be explicit about the dependence of the estimator on the bandwidth let us write an estimator of $m(x)$ with a given bandwidth $h$ as $\widehat{m}(x, h)$.

Ideally, we would like to select $h$ to minimize the **integrated mean-squared error (IMSE)** of $\widehat{m}(x, h)$ as a estimator of $m(x)$ :

$$
    \mathop{\mathrm{IMSE}}\nolimits _ {n}(h)=\int _ {S} 𝔼\left[(\widehat{m}(x, h)-m(x))^{2}\right] f(x) w(x) d x
$$

where $f(x)$ is the marginal density of $X$ and $w(x)$ is an integrable weight function. The weight $w(x)$ is the same as used in (19.5) and can be omitted when $X$ has bounded support.

**Referenced equations:**

$$
    \mathop{\mathrm{AIMSE}}\nolimits \stackrel{\text { def }}{=} \int _ {S} \mathop{\mathrm{AMSE}}\nolimits(x) f(x) w(x) d x=\int _ {S}\left(h^{4} B(x)^{2}+\frac{R _ {K} \sigma^{2}(x)}{n h f(x)}\right) f(x) w(x) d x=h^{4} \bar{B}+\frac{R _ {K}}{n h} \bar{\sigma}^{2} \qquad (19.5)
$$

**Note (addendum).** Mathematical completion: Assuming $(x, \omega) \mapsto \widehat{m}(x, h)(\omega)$ is jointly $ℬ(ℝ) \otimes ℱ$-measurable (with a deterministic fallback on zero-denominator events) and $w : S \to [0, \infty)$ is Borel measurable, Tonelli's theorem implies $\mathop{\mathrm{IMSE}}\nolimits _ {n}(h) = 𝔼\bigl[\int _ {S}(\widehat{m}(x, h) - m(x))^{2}f(x)w(x)\thinspace dx\bigr] \in [0, \infty]$. Note the finite-sample integrability distinction between Nadaraya–Watson and local linear regression (Härdle and Marron (1985); Seifert and Gasser (1996)): for Nadaraya–Watson with a strictly positive kernel ($K \gt 0$ on $ℝ$, e.g. Gaussian), convex-weight boundedness $\vert\widehat{m} _ {\mathrm{nw}}(x, h)\vert \le \max _ {1 \le i \le n}\vert Y _ {i}\vert$ ensures $𝔼[\widehat{m} _ {\mathrm{nw}}(x, h)^{2}] \le n𝔼[Y^{2}] \lt \infty$ whenever $𝔼[Y^{2}] \lt \infty$, so $\mathop{\mathrm{IMSE}}\nolimits _ {n}(h) \lt \infty$ holds for every $n \ge 1$ and $h \gt 0$ when $\Vert w\Vert _ {\infty} \lt \infty$; by contrast, for compactly supported $K$ (where $ℙ(\widehat{f}(x) = 0) \gt 0$) or unregularized local linear regression at very small sample sizes (where near-collinear local designs produce heavy inverse-determinant tails), exact finite-sample $𝔼[\widehat{m} _ {\mathrm{LL}}(x, h)^{2}]$ can be infinite unless small denominators/determinants are trimmed or regularized, which is why asymptotic theory analyzes conditional MSE given $𝑿$ or density-trimmed risk.

**Note.** Section 19.12 Cross-Validation Bandwidth Selection. Source passage: Ch_19/Ch_19.md, lines 477-485; manuscript p. 685.

**Note (references).** (1) Härdle, W. and J. S. Marron (1985), "Optimal bandwidth selection in nonparametric regression function estimation," The Annals of Statistics, 13(4), 1465-1481. · [DOI 10.1214/aos/1176349748](https://doi.org/10.1214/aos/1176349748) (2) Seifert, Burkhardt and Theo Gasser (1996): “Finite-sample variance of local polynomials: analysis and solutions,” *Journal of the American Statistical Association*, 91, 267-275. · [DOI 10.1080/01621459.1996.10476685](https://doi.org/10.1080/01621459.1996.10476685)
