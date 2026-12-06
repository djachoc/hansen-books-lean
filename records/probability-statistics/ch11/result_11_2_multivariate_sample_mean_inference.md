[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Result (11.2 multivariate sample mean inference)

**Depends on:** Definition (11.2 multivariate sample mean), Theorem 8.5

**Regime.** i.i.d. random vectors with finite covariance, inherited: Theorem 8.5.

**Delivers.** Multivariate normal limit, consistent covariance estimation and componentwise standard errors.

**Statement.**
The asymptotic distribution of $\widehat{\beta}$ is provided by Theorem 8.5:

$$
    \sqrt{n}(\widehat{\mu}-\mu) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma)
$$

where $\Sigma=\mathop{\mathrm{var}}\nolimits[X]$.

The asymptotic covariance matrix $\Sigma$ is estimated by the sample covariance matrix

$$
    \widehat{\Sigma}=\frac{1}{n-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)\left(X _ {i}-\bar{X} _ {n}\right)^{\prime} .
$$

This estimator is consistent for $\Sigma: \widehat{\Sigma} \xrightarrow[p]{} \Sigma$. Standard errors for the elements of $\widehat{\mu}$ are square roots of the diagonal elements of $n^{-1} \widehat{\Sigma}$.

**Proof.** Not proved in source. The book says: “The asymptotic distribution of β̂ is provided by Theorem 8.5:”

**Note (printed slip).** The lead-in sentence prints “The asymptotic distribution of β̂ is provided by Theorem 8.5”; read μ̂, matching the estimator in the adjoining display.

**Note (addendum).** Mathematical completion (omitted proof of asymptotic normality and covariance consistency): Assume $X _ {1}, \dots, X _ {n} \in ℝ^{k}$ are i.i.d. Borel-measurable random vectors with $𝔼\Vert X\Vert^{2} \lt \infty$ (so $\mu = 𝔼[X] \in ℝ^{k}$ and $\Sigma = 𝔼[(X - \mu)(X - \mu)^{\prime}] \in ℝ^{k \times k}$ exist and are finite, with $\Sigma$ symmetric positive semidefinite) and $n \ge 2$ so $\widehat{\Sigma}$ is well-defined; when $\Sigma$ is singular, $\mathrm{N}(0, \Sigma)$ denotes the centered Gaussian law with characteristic function $t \mapsto \exp(-t^{\prime}\Sigma t / 2)$ (cf. `hansen_2022_econometrics :: Result (6.4 singular covariance in the CLT)`), while nondegenerate componentwise studentized inference additionally requires $\Sigma _ {jj} \gt 0$. (1) *Finite-sample properties*: By linearity of expectation and independence, $𝔼[\widehat{\mu}] = \mu$, $\mathop{\mathrm{var}}\nolimits[\widehat{\mu}] = n^{-1}\Sigma$, $v^{\prime}\widehat{\Sigma}v = \frac{1}{n-1}\sum _ {i=1}^{n}(v^{\prime}(X _ {i} - \bar{X} _ {n}))^{2} \ge 0$ for all $v \in ℝ^{k}$ (so $\widehat{\Sigma} _ {jj} \ge 0$ and $s(\widehat{\mu} _ {j}) = \sqrt{n^{-1}\widehat{\Sigma} _ {jj}} \in [0, \infty)$ is always real), and expanding $\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})(X _ {i} - \bar{X} _ {n})^{\prime} = \sum _ {i=1}^{n}(X _ {i} - \mu)(X _ {i} - \mu)^{\prime} - n(\bar{X} _ {n} - \mu)(\bar{X} _ {n} - \mu)^{\prime}$ gives $𝔼[\widehat{\Sigma}] = \frac{1}{n-1}(n\Sigma - n(n^{-1}\Sigma)) = \Sigma$ (`Result (6.15 properties of multivariate sample means)`). (2) *Asymptotic normality*: Theorem 8.5 (`hansen_2022_econometrics :: Theorem 6.3`; van der Vaart (1998, Example 2.18)) directly yields $\sqrt{n}(\widehat{\mu} - \mu) \xrightarrow{d} \mathrm{N}(0, \Sigma)$. (3) *Covariance consistency without fourth moments*: Write $\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})(X _ {i} - \bar{X} _ {n})^{\prime} = \frac{1}{n}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} - \bar{X} _ {n}\bar{X} _ {n}^{\prime}$. By Cauchy-Schwarz (Theorem 4.11), each entry satisfies $𝔼\vert X _ {ia}X _ {ib}\vert \le (𝔼[X _ {ia}^{2}]𝔼[X _ {ib}^{2}])^{1/2} \le 𝔼\Vert X\Vert^{2} \lt \infty$ and $𝔼\Vert X\Vert \le (𝔼\Vert X\Vert^{2})^{1/2} \lt \infty$, so Theorem 7.6 (`hansen_2022_econometrics :: Theorem 6.2`) gives $\frac{1}{n}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \xrightarrow{p} 𝔼[XX^{\prime}]$ and $\bar{X} _ {n} \xrightarrow{p} \mu$. Since $\frac{n}{n-1} \to 1$, Theorem 7.7 and Theorem 8.7 yield $\widehat{\Sigma} = \frac{n}{n-1}(\frac{1}{n}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} - \bar{X} _ {n}\bar{X} _ {n}^{\prime}) \xrightarrow{p} 𝔼[XX^{\prime}] - \mu\mu^{\prime} = \Sigma$, and for each coordinate $j \in \lbrace1, \dots, k\rbrace$, $\sqrt{n}\thinspace s(\widehat{\mu} _ {j}) = \sqrt{\widehat{\Sigma} _ {jj}} \xrightarrow{p} \sqrt{\Sigma _ {jj}}$ (with $(\widehat{\mu} _ {j} - \mu _ {j})/s(\widehat{\mu} _ {j}) \xrightarrow{d} \mathrm{N}(0, 1)$ whenever $\Sigma _ {jj} \gt 0$).

**Note.** Section 11.2 Multivariate Means. Source passage: Ch_11/Ch_11.md, lines 22-36; manuscript p. 225.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L321-L347). Also: [`result_11_2_multivariate_sample_mean_inference_part1`](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L277-L290)
