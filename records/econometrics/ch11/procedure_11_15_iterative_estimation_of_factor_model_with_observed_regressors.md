[Econometrics: records](../README.md) / [`ch11`](README.md)

### Procedure (11.15 iterative estimation of factor model with observed regressors)

**Depends on:** Definition (11.3 matrix least squares estimator with common regressors), Definition (11.13 Gaussian maximum likelihood factor estimator), Theorem 11.9, Definition (11.15 factor model with observed regressors)

**Statement.**
The coefficients $\Lambda$ and $𝑩$ can be estimated by a combination of factor regression (either MLE or principal components) and least squares. The key is the following two observations:

1. Given $𝑩$, the coefficient $\Lambda$ can be estimated by factor regression applied to $X-𝑩 Z$.
2. Given the factors $F$, the coefficients $\Lambda$ and $𝑩$ can be estimated by multivariate least squares of $X$ on $F$ and $Z$.

Estimation iterates between these two steps. Start with a preliminary estimator of $𝑩$ obtained by multivariate least squares of $X$ on $Z$. Then apply the above two steps and iterate under convergence.

**Note (addendum).** Mathematical completion: Assume $\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime} \gt 0$. Notice a striking algebraic consequence when $𝑩 \in ℝ^{k \times \ell}$ is unrestricted across all $k$ rows: initializing with multivariate OLS $\widehat{𝑩}^{(0)} = (\sum _ {i=1}^{n}X _ {i}Z _ {i}^{\prime})(\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime})^{-1}$ produces residualized vectors $\widetilde{X} _ {i}^{(0)} := X _ {i} - \widehat{𝑩}^{(0)}Z _ {i}$ satisfying $\sum _ {i=1}^{n}\widetilde{X} _ {i}^{(0)}Z _ {i}^{\prime} = 0$. In Step 1, whether factors are extracted from $(\widetilde{X} _ {1}^{(0)}, \dots, \widetilde{X} _ {n}^{(0)})$ by principal components (`Theorem 11.9`), Bartlett scoring, or regression scoring, $\widehat{F} _ {i}^{(1)} = 𝑳\widetilde{X} _ {i}^{(0)}$ is a linear map of $\widetilde{X} _ {i}^{(0)}$, so $\sum _ {i=1}^{n}\widehat{F} _ {i}^{(1)}Z _ {i}^{\prime} = 𝑳\sum _ {i=1}^{n}\widetilde{X} _ {i}^{(0)}Z _ {i}^{\prime} = 0$! Because $\widehat{F}^{(1)}$ and $Z$ are exactly sample-orthogonal, Step 2's multivariate OLS of $X _ {i}$ on $(\widehat{F} _ {i}^{(1)}, Z _ {i})$ leaves $\widehat{𝑩}^{(1)} = \widehat{𝑩}^{(0)}$ unchanged (`Theorem 3.2`), terminating at an exact fixed point in **one iteration**! Non-trivial multi-step iteration arises when $𝑩Z _ {i}$ is replaced by equation-specific regressors $\bar{Z} _ {i}\beta$ with exclusion restrictions across rows $j = 1, \dots, k$, where in the least-squares / PCA case each alternating step minimizes $\sum _ {i=1}^{n}\Vert X _ {i} - \Lambda F _ {i} - \bar{Z} _ {i}\beta\Vert^{2} \ge 0$ over one block with the other held fixed, guaranteeing a monotonically non-increasing bounded-below objective sequence.

**Note.** Alternating concentration procedure combining multivariate OLS and factor estimation (MLE or principal components); convergence properties are not analyzed in the source. Section 11.15 Factor Models with Additional Regressors. Source passage: Ch_11/Ch_11.md, lines 1026-1031; manuscript p. 327.
