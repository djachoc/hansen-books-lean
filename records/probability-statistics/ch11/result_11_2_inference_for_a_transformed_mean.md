[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Result (11.2 inference for a transformed mean)

**Depends on:** Definition (11.2 transformed sample mean), Result (11.2 multivariate sample mean inference)

**Regime.** i.i.d. observations with finite covariance for the transformed vector, inherited: Result (11.2 multivariate sample mean inference).

**Delivers.** Normal limit with covariance Vθ and a consistent sample covariance estimator for standard errors.

**Statement.**
The asymptotic distribution of $\widehat{\theta}$ is

$$
    \sqrt{n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right)
$$

where $𝑽 _ {\theta}=\mathop{\mathrm{var}}\nolimits[g(X)]$. The asymptotic covariance matrix is estimated by

$$
    \widehat{𝑽} _ {\theta}=\frac{1}{n-1} \sum _ {i=1}^{n}\left(g\left(X _ {i}\right)-\widehat{\theta}\right)\left(g\left(X _ {i}\right)-\widehat{\theta}\right)^{\prime} . \qquad (11.1)
$$

It is consistent for $𝑽 _ {\theta}: \widehat{𝑽} _ {\theta} \xrightarrow[p]{ } 𝑽 _ {\theta}$. Standard errors for the elements of $\widehat{\theta}$ are square roots of the diagonal elements of $n^{-1} \widehat{𝑽} _ {\theta}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of transformed-mean inference): Assume $X _ {1}, \dots, X _ {n} \in ℝ^{m}$ are i.i.d., $g : ℝ^{m} \to ℝ^{\ell}$ is Borel measurable with $𝔼\Vert g(X)\Vert^{2} \lt \infty$, and $n \ge 2$. Set $Y _ {i} := g(X _ {i}) \in ℝ^{\ell}$ for $i = 1, \dots, n$. By `Result (6.2 transformations of an i.i.d. sample)`, $Y _ {1}, \dots, Y _ {n}$ are i.i.d. with finite mean $𝔼[Y _ {i}] = \theta$, finite second moment $𝔼\Vert Y _ {i}\Vert^{2} = 𝔼\Vert g(X)\Vert^{2} \lt \infty$, and symmetric positive semidefinite covariance $\mathop{\mathrm{var}}\nolimits[Y _ {i}] = 𝑽 _ {\theta}$. Observing that $\widehat{\theta} = \bar{Y} _ {n}$ and $\widehat{𝑽} _ {\theta} = \frac{1}{n-1}\sum _ {i=1}^{n}(Y _ {i} - \bar{Y} _ {n})(Y _ {i} - \bar{Y} _ {n})^{\prime} \ge 0$ (11.1), applying `Result (11.2 multivariate sample mean inference)` (via Theorem 8.5, Theorem 7.6, and Theorem 7.7; cf. `hansen_2022_econometrics :: Theorem 6.2` and `hansen_2022_econometrics :: Theorem 6.3`) to $\lbrace Y _ {i}\rbrace _ {i=1}^{n}$ directly establishes $𝔼[\widehat{\theta}] = \theta$, $𝔼[\widehat{𝑽} _ {\theta}] = 𝑽 _ {\theta}$, $\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\theta})$, and $\widehat{𝑽} _ {\theta} \xrightarrow{p} 𝑽 _ {\theta}$ (with $\sqrt{n}\thinspace s(\widehat{\theta} _ {j}) = \sqrt{\widehat{V} _ {\theta,jj}} \xrightarrow{p} \sqrt{V _ {\theta,jj}}$ for each $j = 1, \dots, \ell$).

**Note.** Section 11.2 Multivariate Means. Source passage: Ch_11/Ch_11.md, lines 44-56; manuscript p. 226.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L244-L275). Also: [`result_11_2_inference_transformed_mean_part1`](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L149-L176)
