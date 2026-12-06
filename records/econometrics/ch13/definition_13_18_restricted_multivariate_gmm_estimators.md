[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.18 restricted multivariate GMM estimators)

**Depends on:** Definition (13.18 multivariate regression GMM formulation), Definition (13.15 linearly constrained GMM estimator), Definition (13.6 one-step GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators)

**Statement.**
A important advantage of the GMM framework is the ability to incorporate cross-equation constraints. Consider the class of restrictions $𝑹^{\prime} \beta=𝒄$. Minimization of the GMM criterion subject to this restriction has solutions as described in (13.15). The restricted GMM estimator is

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\widehat{\beta} _ {\mathrm{ols}}-\left(\overline{𝑿}^{\prime} \overline{𝑿} 𝑾 \overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} 𝑹\left(𝑹^{\prime}\left(\overline{𝑿}^{\prime} \overline{𝑿} 𝑾 \overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) .
$$

This estimator depends on the weight matrix because it is over-identified.

A simple choice for weight matrix is $𝑾=\overline{𝑿}^{\prime} \overline{𝑿}$. This leads to the one-step estimator

$$
    \widehat{\beta} _ {1}=\widehat{\beta} _ {\mathrm{ols}}-\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} 𝑹\left(𝑹^{\prime}\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) .
$$

The asymptotically efficient choice sets $𝑾=\widehat{\Omega}^{-1}$ where $\widehat{\Omega}=n^{-1} \sum _ {i=1}^{n} \bar{X} _ {i}^{\prime} \widehat{e} _ {i} \widehat{e} _ {i}^{\prime} \bar{X} _ {i}$ and $\widehat{e} _ {i}=Y _ {i}-\bar{X} _ {i} \widehat{\beta} _ {1}$. This leads to the two-step estimator

$$
    \widehat{\beta} _ {2}=\widehat{\beta} _ {\mathrm{ols}}-\left(\overline{𝑿}^{\prime} \overline{𝑿} \widehat{\Omega}^{-1} \overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} 𝑹\left(𝑹^{\prime}\left(\overline{𝑿}^{\prime} \overline{𝑿} \widehat{\Omega}^{-1} \overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) .
$$

When the regressors $X$ are common across all equations the multivariate regression model can be written conveniently as in (11.3): $Y=𝑩^{\prime} X+e$ with $𝔼\left[X e^{\prime}\right]=0$. The moment restrictions can be written as the matrix system $𝔼\left[X\left(Y^{\prime}-X^{\prime} 𝑩\right)\right]=0$. Written as a vector system this is (13.24) and leads to the same restricted GMM estimators.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\left(𝑿^{\prime} 𝒁 \widehat{𝑺}^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁 \widehat{𝑺}^{-1} 𝒁^{\prime} 𝒀 . \qquad (13.15)
$$

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

$$
    Y=𝑩^{\prime} X+e \qquad (11.3)
$$

$$
    𝔼\left[\bar{X}^{\prime}(Y-\bar{X} \beta)\right]=0 . \qquad (13.24)
$$

**Note (printed slip).** The text refers to constrained GMM solutions 'as described in (13.15)'; read (13.16) in Section 13.15.

**Note (printed slip).** For the one-step restricted estimator $\widehat{\beta} _ {1}$, the text sets the weight matrix to $𝑾 = \overline{𝑿}^{\prime}\overline{𝑿}$; obtaining the displayed formula for $\widehat{\beta} _ {1}$ requires the inverse weight matrix $𝑾 = (\overline{𝑿}^{\prime}\overline{𝑿})^{-1}$.

**Note (addendum).** Mathematical completion: Under full-rank cross-equation restrictions $𝑹^{\prime}\beta = 𝒄$ ($𝑹 \in ℝ^{\bar{k} \times q}$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$, $1 \le q \le \bar{k}$) and $\mathop{\mathrm{rank}}\nolimits(\overline{𝑿}) = \bar{k}$, the $\bar{k}$ moments estimate $\bar{k} - q$ free parameters ($q$ overidentifying restrictions), making $\widehat{\beta} _ {\mathrm{gmm}}$ depend nontrivially on $𝑾 \gt 0$ (correcting the two printed slips: $\widehat{\beta} _ {1}$ uses $𝑾 = (\overline{𝑿}^{\prime}\overline{𝑿})^{-1}$, and (13.16) supplies the general formula). In the two-step estimator $\widehat{\beta} _ {2}$, nonsingularity of $\widehat{\Omega} = n^{-1}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime}\bar{X} _ {i}$ requires $n \ge \bar{k}$ (since each outer product $\bar{X} _ {i}^{\prime}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime}\bar{X} _ {i}$ has rank at most ${1}$), and $(\overline{𝑿}^{\prime}\overline{𝑿}\widehat{\Omega}^{-1}\overline{𝑿}^{\prime}\overline{𝑿})^{-1} = n^{-2}\widehat{𝑸} _ {\bar{X}}^{-1}\widehat{\Omega}\widehat{𝑸} _ {\bar{X}}^{-1}$ ($\widehat{𝑸} _ {\bar{X}} := n^{-1}\overline{𝑿}^{\prime}\overline{𝑿}$) reduces $\widehat{\beta} _ {2}$ to minimum distance on $\widehat{\beta} _ {\mathrm{ols}}$ with one-step residual covariance $\widehat{\Omega}$. For common regressors $Y _ {i} = 𝑩^{\prime}X _ {i} + e _ {i}$ ($𝑩 = [\beta _ {1}, \dots, \beta _ {m}] \in ℝ^{k \times m}$), setting $\beta = \mathop{\mathrm{vec}}\nolimits(𝑩) \in ℝ^{mk}$ and $\bar{X} _ {i} = 𝑰 _ {m} \otimes X _ {i}^{\prime}$ gives $\mathop{\mathrm{vec}}\nolimits(X _ {i}(Y _ {i}^{\prime} - X _ {i}^{\prime}𝑩)) = (𝑰 _ {m} \otimes X _ {i})(Y _ {i} - \bar{X} _ {i}\beta) = \bar{X} _ {i}^{\prime}(Y _ {i} - \bar{X} _ {i}\beta)$ by `Theorem A.7`.

**Note.** Section 13.18 Multivariate Regression. Source passage: Ch_13/Ch_13.md, lines 551-571; manuscript p. 427.
