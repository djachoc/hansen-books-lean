[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.20 sample mean squared prediction error)

**Depends on:** Definition (3.20 leave-one-out prediction and residual), Definition (3.19 leverage value), Definition (3.8 fitted value and residual)

**Statement.**
One use of the prediction errors is to estimate the out-of-sample mean squared error:

$$
    \widetilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} \widehat{e} _ {i}^{2} . \qquad (3.46)
$$

This is known as the **sample mean squared prediction error**. Its square root $\widetilde{\sigma}=\sqrt{\widetilde{\sigma}^{2}}$ is the **prediction standard error**.

**Note (addendum).** Mathematical completion: Well-posedness of $\widetilde{\sigma}^{2}$ and $\widetilde{\sigma} = \sqrt{\widetilde{\sigma}^{2}} \ge 0$ in (3.46) requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$. Note the notation reuse within Chapter 3: $\widetilde{\sigma}^{2}$ in (3.46) is the feasible leave-one-out cross-validation mean squared prediction error $n^{-1}\sum _ {i=1}^{n}(1 - h _ {ii})^{-2}\widehat{e} _ {i}^{2}$ (used in `Theorem 4.6` and `Definition (4.18 leave-one-out cross validation)`), not the infeasible true-error second moment $n^{-1}\sum _ {i=1}^{n} e _ {i}^{2}$ denoted $\widetilde{\sigma}^{2}$ in (3.25).

**Note.** The symbol used here for the prediction-error statistic also denotes a different, infeasible variance estimator in Section 3.13. Section 3.20 Leave-One-Out Regression. Source passage: Ch_03/Ch_03.md, lines 1140-1146; manuscript p. 84.
