[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Definition (17.10 plug-in bandwidth)

**Depends on:** Definition (17.10 integrated squared density derivative), Definition (17.10 derivative roughness estimator)

**Statement.**
A **plug-in bandwidth** $h$ is obtained by replacing the unknown $S _ {2}=R\left(f^{\prime \prime}\right)$ in (17.11) with $\widetilde{S} _ {2}$. Its performance, however, depends critically on the preliminary bandwidth $b _ {2}$ which depends on the reference rule estimator $\widetilde{S} _ {3}$.

**Referenced equations:**

$$
    h _ {0}=\left(\frac{R _ {K}}{R\left(f^{\prime \prime}\right)}\right)^{1 / 5} n^{-1 / 5} . \qquad (17.11)
$$

**Note (addendum).** Mathematical completion: Making $\widetilde{S} _ 2 = \widehat{S} _ 2(\widetilde{b} _ 2)$ genuinely data-dependent requires replacing the unknown $\sigma$ inside $\widetilde{b} _ 2 = 1.24\sigma n^{-1/7}$ with a positive sample scale estimator $\widehat{\sigma} \gt 0$ (cf. Park and Marron (1990) and Li and Racine (2007, Section 1.7)). Once $\widetilde{b} _ 2 \gt 0$, the Gaussian semigroup convolution identity $\widetilde{S} _ 2 = \int _ {-\infty}^\infty \bigl(\widehat{f} _ {\widetilde{b} _ 2/\sqrt{2}}''(t)\bigr)^2\thinspace dt \gt 0$ from `Definition (17.10 derivative roughness estimator)` guarantees that $\widetilde{S} _ 2$ is strictly positive on every sample, so the plug-in bandwidth $h = (R _ K / \widetilde{S} _ 2)^{1/5} n^{-1/5} \gt 0$ is always well-defined without division by zero or sign failure.

**Note.** The reference estimates with tildes are defined in Section 17.10 below (17.19). Section 17.10 Sheather-Jones Bandwidth. Source passage: Ch_17/Ch_17.md, lines 466-466; manuscript p. 348.

**Note (references).** (1) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (2) Park, Byeong U. and J. S. Marron (1990): “Comparison of data-driven bandwidth selectors,” *Journal of the American Statistical Association*, 85, 66-72. · [DOI 10.1080/01621459.1990.10475307](https://doi.org/10.1080/01621459.1990.10475307)
