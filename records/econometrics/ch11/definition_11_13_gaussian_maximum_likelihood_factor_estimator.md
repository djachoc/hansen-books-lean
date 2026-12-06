[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.13 Gaussian maximum likelihood factor estimator)

**Depends on:** Definition (11.13 factor model), Definition (11.13 communality and uniqueness)

**Statement.**
The model is often ${ }^{1}$ estimated by **maximum likelihood**. Under joint normality of $(F, u)$ the distribution of $X$ is $\mathrm{N}\left(0, \Lambda \Lambda^{\prime}+\Psi\right)$. The parameters are $\Lambda$ and $\Psi=\mathop{\mathrm{diag}}\nolimits\left(\psi _ {1}, \ldots, \psi _ {k}\right)$. The log-likelihood function of a random sample $\left(X _ {1}, \ldots, X _ {n}\right)$ is

$$
    \ell _ {n}(\Lambda, \Psi)=-\frac{n k}{2} \log (2 \pi)-\frac{n}{2} \log \mathop{\mathrm{det}}\nolimits\left(\Lambda \Lambda^{\prime}+\Psi\right)-\frac{n}{2} \mathop{\mathrm{tr}}\nolimits\left(\left(\Lambda \Lambda^{\prime}+\Psi\right)^{-1} \widehat{\Sigma}\right) . \qquad (11.25)
$$

The MLE $(\widehat{\Lambda}, \widehat{\Psi})$ maximizes $\ell _ {n}(\Lambda, \Psi)$. There is not an algebraic solution so the estimator is found using numerical methods. Fortunately, computational algorithms are available in standard packages. A detailed description and analysis can be found in Anderson (2003, Chapter 14).

**Note (addendum).** Mathematical completion: Well-posedness of (11.25) on $\lbrace(\Lambda, \Psi) \in ℝ^{k \times r} \times ℝ^{k} : \Psi = \mathop{\mathrm{diag}}\nolimits(\psi _ {1}, \dots, \psi _ {k}),\thinspace \Lambda\Lambda^{\prime} + \Psi \gt 0\rbrace$ requires $\widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X})(X _ {i} - \bar{X})^{\prime}$ (or $\frac{1}{n}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}$ for centered data): when $\widehat{\Sigma} \gt 0$ (which holds a.s. for $n \gt k$ under a joint Lebesgue density), the Gaussian Kullback–Leibler inequality (`hansen_2022_probabilitystatistics :: Theorem 10.2`; Magnus and Neudecker (2019, Theorem 17.10)) bounds $\ell _ {n}(\Lambda, \Psi) \le -\frac{nk}{2}(\log(2\pi) + 1) - \frac{n}{2}\log\det\widehat{\Sigma} \lt \infty$ from above, whereas on the open uniqueness cone $\psi _ {j} \gt 0$ a finite-sample **Heywood case** can arise in which $\sup\ell _ {n}$ is approached on the boundary $\psi _ {j} \downarrow 0$ (prevented in standard ML implementations by imposing $\psi _ {j} \ge \epsilon \gt 0$; Magnus and Neudecker (2019, Section 17.4)). Furthermore, counting free covariance equations $k(k + 1)/2$ against $k r + k - r(r - 1)/2$ free parameters modulo $O(r)$ rotations yields the necessary Ledermann bound $\frac{1}{2}((k - r)^{2} - (k + r)) \ge 0$ for the factor structure to restrict $\Sigma$ non-trivially.

**Note.** Here Sigma_hat denotes the sample correlation (or covariance) matrix of (X_1, ..., X_n); Footnote 1 notes that other estimators exist in applied factor analysis beyond MLE and principal components. In Stata, the Gaussian MLE is computed with `factor, ml factors(r)`; in R, `factanal(X,factors=r,rotation="none")` computes the MLE and optional `scores`. Section 11.13 Factor Models. Source passage: Ch_11/Ch_11.md, lines 881-887; manuscript p. 323.

**Note (references).** (1) Anderson, Theodore W. (2003): *An Introduction to Multivariate Statistical Analysis*, Third Edition, Wiley. · [ISBN 0-471-36091-0](https://www.wiley.com/en-us/shop/general-introductory-statistics/an-introduction-to-multivariate-statistical-analysis-3rd-edition-p-9780471360919) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
