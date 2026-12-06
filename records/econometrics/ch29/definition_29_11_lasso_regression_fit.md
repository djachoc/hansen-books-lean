[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.11 Lasso regression fit)

**Depends on:** Definition (29.8 Lasso estimator)

**Statement.**
For some $\lambda$ let $\widehat{\beta} _ {\text {Lasso }}$ be the Lasso estimator which minimizes $\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$. Define the scaled design matrix $𝑸 _ {n}=n^{-1} 𝑿^{\prime} 𝑿$ and the **regression fit**

$$
    \left(\widehat{\beta} _ {\text {Lasso }}-\beta\right)^{\prime} 𝑸 _ {n}\left(\widehat{\beta} _ {\text {Lasso }}-\beta\right)=\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}^{\prime}\left(\widehat{\beta} _ {\text {Lasso }}-\beta\right)\right)^{2} . \qquad (29.12)
$$

**Note (addendum).** Mathematical completion: Because $𝑸 _ {n} = n^{-1}𝑿^{\prime}𝑿 \ge 0$ is symmetric positive semidefinite, $b \mapsto (b^{\prime}𝑸 _ {n}b)^{1/2} = n^{-1/2}\Vert 𝑿b\Vert _ {2}$ defines the empirical $L^{2}(ℙ _ {n})$ design seminorm on $ℝ^{p}$ (a norm iff $\mathop{\mathrm{rank}}\nolimits(𝑿) = p$). Crucially, since $𝑿\widehat{\beta} _ {\mathrm{Lasso}}$ is uniquely determined for every ${\lambda \gt 0}$ even when $\widehat{\beta} _ {\mathrm{Lasso}}$ is non-unique (`Definition (29.8 Lasso estimator)`), the in-sample prediction error (29.12) takes the exact same value across all minimizers $\widehat{\beta} _ {\mathrm{Lasso}} \in \mathop{\mathrm{argmin}}\nolimits _ {\beta}\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$.

**Note.** Section 29.11 Asymptotic Theory for the Lasso. Source passage: Ch_29/Ch_29.md, lines 439-443; manuscript p. 935.
