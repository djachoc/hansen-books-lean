[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.4 homoskedastic CLS variance estimator)

**Depends on:** Definition (8.2 constrained least squares), Definition (8.2 CLS residuals)

**Statement.**
For inference we need an estimate of $𝑽 _ {\widetilde{\beta}}^{0}$. A natural estimator is

$$
    \widehat{𝑽} _ {\widetilde{\beta}}^{0}=\left(\left(𝑿^{\prime} 𝑿\right)^{-1}-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1}\right) s _ {\mathrm{cls}}^{2}
$$

where

$$
    s _ {\mathrm{cls}}^{2}=\frac{1}{n-k+q} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2} \qquad (8.16)
$$

is a biased-corrected estimator of $\sigma^{2}$. Standard errors for the components of $\beta$ are then found by taking the squares roots of the diagonal elements of $\widehat{𝑽} _ {\widetilde{\beta}}$, for example

$$
    s\left(\widehat{\beta} _ {j}\right)=\sqrt{\left[\widehat{𝑽} _ {\widetilde{\beta}}^{0}\right] _ {j j}} .
$$

**Note (printed slip).** In the prose the estimated covariance lacks the superscript 0 shown in the formulas. The standard-error display uses a hat on the coefficient in this discussion of CLS.

**Note (addendum).** Mathematical completion: Well-posedness of (8.16) and $\widehat{𝑽} _ {\widetilde{\beta}}^{0}$ requires $n - k + q \ge 1$ (automatic whenever $n \ge k$ and $q \ge 1$, and requiring $n \gt k$ at $q = 0$), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$. Because $s _ {\mathrm{cls}}^{2} \ge 0$ and $(𝑿^{\prime}𝑿)^{-1} - 𝑨 \ge 0$ (it equals $𝑵^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑵$ with $𝑵 = 𝑰 _ {k} - 𝑹[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}$, so `Theorem A.4` applies; `Result (8.4 finite-sample Hausman Equality)` gives only $𝑨 \ge 0$), $\widehat{𝑽} _ {\widetilde{\beta}}^{0} \ge 0$ has nonnegative diagonal entries so $s(\widetilde{\beta} _ {\mathrm{cls},j}) = \sqrt{[\widehat{𝑽} _ {\widetilde{\beta}}^{0}] _ {jj}}$ is always real; however, $[\widehat{𝑽} _ {\widetilde{\beta}}^{0}] _ {jj} = 0$ identically whenever the $j$-th coordinate unit vector satisfies $e _ {j} \in \mathop{\mathrm{col}}\nolimits(𝑹)$ (for example, when constraint (8.1) fixes $\beta _ {j}$ to a constant, as for $\beta _ {2} = 0$ in Section 8.3), where $\widetilde{\beta} _ {\mathrm{cls},j}$ has zero sampling variance and studentization divides by zero.

**Note.** The population covariance appearing here is given in Theorem 8.3. Section 8.4 Finite Sample Properties. Source passage: Ch_08/Ch_08.md, lines 233-249; manuscript p. 200-201.
