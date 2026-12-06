[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.2 absolute t-statistic)

**Depends on:** Definition 9.1

**Statement.**
The most commonly used test statistic is the absolute value of the t-statistic

$$
    T=\left\vert T\left(\theta _ {0}\right)\right\vert \qquad (9.2)
$$

where

$$
    T(\theta)=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} \qquad (9.3)
$$

is the t-statistic from (7.33), $\widehat{\theta}$ is a point estimator, and $s(\widehat{\theta})$ its standard error. $T$ is an appropriate statistic when testing hypotheses on individual coefficients or real-valued parameters $\theta=h(\beta)$ and $\theta _ {0}$ is the hypothesized value. Quite typically $\theta _ {0}=0$, as interest focuses on whether or not a coefficient equals zero, but this is not the only possibility. For example, interest may focus on whether an elasticity $\theta$ equals 1, in which case we may wish to test $ℍ _ {0}: \theta=1$.

**Referenced equations:**

$$
    T(\theta)=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} . \qquad (7.33)
$$

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of $T(\theta _ {0}) = (\widehat{\theta} - \theta _ {0})/s(\widehat{\theta})$ and $T = \vert T(\theta _ {0})\vert$ requires $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (so $\widehat{\beta}$ and $\widehat{\theta} = r(\widehat{\beta})$ exist; note the prose writes $h(\beta)$ for the scalar transformation $r(\beta)$ of (7.33)) and strictly positive standard error $s(\widehat{\theta}) = \sqrt{n^{-1}\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹}} \gt 0$, which holds with probability approaching ${1}$ under `Assumption 7.2`, `Assumption 7.3` (with $\nabla r$ continuous near $\beta$), `Assumption 7.4`, and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$.

**Note.** Section 9.2 Acceptance and Rejection. Source passage: Ch_09/Ch_09.md, lines 67-79; manuscript p. 223.
