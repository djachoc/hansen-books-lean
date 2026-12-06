[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.8 percentile interval)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
The second most common use of bootstrap methods is for confidence intervals. There are multiple bootstrap methods to form confidence intervals. A popular and simple method is called the **percentile interval**. It is based on the quantiles of the bootstrap distribution.

In Section 10.6 we described the bootstrap algorithm which creates an i.i.d. sample of bootstrap estimates $\left\lbrace\widehat{\theta} _ {1}^{\ast}, \widehat{\theta} _ {2}^{\ast}, \ldots, \widehat{\theta} _ {B}^{\ast}\right\rbrace$ corresponding to an estimator $\widehat{\theta}$ of a parameter $\theta$. We focus on the case of a scalar parameter $\theta$.

For any ${0\lt\alpha\lt1}$ we can calculate the empirical quantile $q _ {\alpha}^{\ast}$ of these bootstrap estimates. This is the number such that $n \alpha$ bootstrap estimates are smaller than $q _ {\alpha}^{\ast}$, and is typically calculated by taking the $n\alpha^{th}$ order statistic of the $\widehat{\theta} _ {b}^{\ast}$. See Section 11.13 of *Probability and Statistics for Economists* for a precise discussion of empirical quantiles and common quantile estimators.

The percentile bootstrap $100(1-\alpha) {\char"25}$ confidence interval is

$$
    C^{\mathrm{pc}}=\left[q _ {\alpha / 2}^{\ast}, q _ {1-\alpha / 2}^{\ast}\right] . \qquad (10.8)
$$

**Note (printed slip).** The description of the empirical quantile $q _ {\alpha}^{\ast}$ prints $\text{“}n \alpha$ bootstrap estimates are smaller than $q _ {\alpha}^{\ast}$” and “the $n \alpha^{th}$ order statistic”. The quantile is taken over the $B$ bootstrap estimates, so read $B \alpha$ in both places. The example after (10.8), with $B=1000$ and $\alpha=0.05$, accordingly uses the order statistics 25 and 975.

**Note (addendum).** Mathematical completion: Formally, for a probability measure $\mu$ on $(ℝ, ℬ(ℝ))$ with CDF $G(x) = \mu((-\infty, x])$, the left-continuous generalized inverse quantile is $G^{-1}(p) = \inf\lbrace x \in ℝ : G(x) \ge p\rbrace$ for $p \in (0, 1)$ (van der Vaart (1998, Section 21.1)), giving the ideal percentile interval $[G _ n^{\ast-1}(\alpha/2), G _ n^{\ast-1}(1 - \alpha/2)]$ where $G _ n^\ast(x) = ℙ^\ast(\widehat{\theta}^\ast \le x \mid 𝒳 _ n)$, approximated by order statistics of $B$ draws when $B\alpha/2 \ge 1$. One must carefully distinguish Efron's percentile interval $C^{\mathrm{pc}} = [q _ {\alpha/2}^\ast(\widehat{\theta}^\ast), q _ {1-\alpha/2}^\ast(\widehat{\theta}^\ast)]$ in (10.9) from Hall's *basic* (or *reverse*/*other*) percentile interval $C^{\mathrm{basic}} = [2\widehat{\theta} - q _ {1-\alpha/2}^\ast(\widehat{\theta}^\ast), 2\widehat{\theta} - q _ {\alpha/2}^\ast(\widehat{\theta}^\ast)]$ (Hall (1992, Section 3.2)): $C^{\mathrm{basic}}$ directly inverts the centered root $\widehat{\theta}^\ast - \widehat{\theta}$ via $ℙ(q _ {\alpha/2}^\ast(\widehat{\theta}^\ast - \widehat{\theta}) \le \widehat{\theta} - \theta \le q _ {1-\alpha/2}^\ast(\widehat{\theta}^\ast - \widehat{\theta}))$ and is therefore first-order valid even when the limiting distribution $\xi$ of $a _ n(\widehat{\theta} - \theta)$ is *asymmetric*, whereas Efron's $C^{\mathrm{pc}}$ reverses the tails unless $\xi$ is symmetric (`Theorem 10.13`) or a monotone symmetrizing transformation exists (`Result (10.16 finite-sample percentile coverage)`), but $C^{\mathrm{pc}}$ enjoys exact monotone transformation equivariance while $C^{\mathrm{basic}}$ does not.

**Note.** Section 10.8 Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 380-390; manuscript p. 267.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
