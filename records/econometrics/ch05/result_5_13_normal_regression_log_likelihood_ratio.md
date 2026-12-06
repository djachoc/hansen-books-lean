[Econometrics: records](../README.md) / [`ch05`](README.md)

### Result (5.13 normal regression log-likelihood ratio)

**Depends on:** Definition (5.13 likelihood ratio test), Definition (5.13 joint exclusion restriction), Result (5.5 maximized log-likelihood), Result (5.5 normal regression maximum likelihood estimates)

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). Nested restricted and unrestricted regressions.

**Delivers.** Twice the log-likelihood difference equals n times the log ratio of the two fitted variances.

**Statement.**
A classic testing procedure is to reject $ℍ _ {0}$ for large values of the ratio of the maximized likelihoods. Equivalently the test rejects $ℍ _ {0}$ for large values of twice the difference in the log-likelihood functions. (Multiplying the likelihood difference by two turns out to be a useful scaling.) This equals

$$
    \begin{aligned}
    \mathrm{LR} & =2\left(\ell _ {n}\left(\widehat{\beta}, \widehat{\sigma}^{2}\right)-\ell _ {n}\left(\widetilde{\beta} _ {1}, \widetilde{\sigma}^{2}\right)\right) \cr
    & =2\left(\left(-\frac{n}{2} \log \left(2 \pi \widehat{\sigma}^{2}\right)-\frac{n}{2}\right)-\left(-\frac{n}{2} \log \left(2 \pi \widetilde{\sigma}^{2}\right)-\frac{n}{2}\right)\right) \cr
    & =n \log \left(\frac{\widetilde{\sigma}^{2}}{\widehat{\sigma}^{2}}\right) . \qquad (5.18)
    \end{aligned}
$$

**Referenced equations:**

$$
    \ell _ {n}\left(\widehat{\beta} _ {\mathrm{mle}}, \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)=-\frac{n}{2} \log \left(2 \pi \widehat{\sigma} _ {\mathrm{mle}}^{2}\right)-\frac{n}{2} . \qquad (5.6)
$$

$$
    Y=X _ {1}^{\prime} \beta _ {1}+e . \qquad (5.17)
$$

**Proof.**
We now construct this statistic in the normal regression model. Recall from (5.6) that the maximized log-likelihood equals

$$
    \ell _ {n}\left(\widehat{\beta}, \widehat{\sigma}^{2}\right)=-\frac{n}{2} \log \left(2 \pi \widehat{\sigma}^{2}\right)-\frac{n}{2} .
$$

We similarly calculate the maximized log-likelihood for the constrained model (5.17). By the same steps for derivation of the unconstrained MLE we find that the MLE for (5.17) is OLS of $Y$ on $X _ {1}$. We can write this estimator as

$$
    \widetilde{\beta} _ {1}=\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1} 𝑿 _ {1}^{\prime} 𝒀
$$

with residual $\widetilde{e} _ {i}=Y _ {i}-X _ {1 i}^{\prime} \widetilde{\beta} _ {1}$ and error variance estimate $\widetilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2}$. We use tildes “~” rather than hats “^” above the constrained estimates to distinguish them from the unconstrained estimates.
You can calculate similar to (5.6) that the maximized constrained log-likelihood is

$$
    \ell _ {n}\left(\widetilde{\beta} _ {1}, \widetilde{\sigma}^{2}\right)=-\frac{n}{2} \log \left(2 \pi \widetilde{\sigma}^{2}\right)-\frac{n}{2} .
$$

**Note (addendum).** Mathematical completion: Assume $n \gt k = k _ {1} + q$ ($q \ge 1$, $k _ {1} \ge 1$; if $k _ {1} = 0$, $\widetilde{\sigma}^{2} = n^{-1}𝒀'𝒀$), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\widehat{\sigma}^{2} \gt 0$ (which holds almost surely when $\sigma^{2} \gt 0$ and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$). Note first that $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ automatically implies full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1}) = k _ {1}$ of the submatrix $𝑿 _ {1}$, so $𝑿 _ {1}'𝑿 _ {1} \gt 0$ is invertible. Second, because $\mathop{\mathrm{col}}\nolimits(𝑿 _ {1}) \subset \mathop{\mathrm{col}}\nolimits(𝑿)$, the orthogonal projections $𝑷 = 𝑿(𝑿'𝑿)^{-1}𝑿'$ and $𝑷 _ {1} = 𝑿 _ {1}(𝑿 _ {1}'𝑿 _ {1})^{-1}𝑿 _ {1}'$ satisfy $𝑷𝑷 _ {1} = 𝑷 _ {1}$, so $n(\widetilde{\sigma}^{2} - \widehat{\sigma}^{2}) = 𝒀'(𝑰 _ {n} - 𝑷 _ {1})𝒀 - 𝒀'(𝑰 _ {n} - 𝑷)𝒀 = 𝒀'(𝑷 - 𝑷 _ {1})𝒀 = \Vert(𝑷 - 𝑷 _ {1})𝒀\Vert^{2} \ge 0$; hence $\widetilde{\sigma}^{2} \ge \widehat{\sigma}^{2} \gt 0$, ensuring both maximized log-likelihoods are finite and $\mathrm{LR} = n\log(\widetilde{\sigma}^{2}/\widehat{\sigma}^{2}) \ge 0$.

**Note.** The text calculates both maximized likelihoods before substituting into the three-line LR display. Section 5.13 Likelihood Ratio Test. Source passage: Ch_05/Ch_05.md, lines 629-637; proof lines 610-627; manuscript p. 152.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L1938-L1991)
