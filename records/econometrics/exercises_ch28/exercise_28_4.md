[Econometrics: records](../README.md) / [`exercises_ch28`](README.md)

### Exercise 28.4

**Depends on:** Definition (28.2 linear regression BIC AIC and CV), Procedure (28.15 forward stepwise regression)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.4** Forward Stepwise Regression. Verify the claim that for the case of AIC selection, step (b) of the algorithm can be implemented by identifying the regressor in the inactive set with the greatest absolute correlation with the residual from step (a).

**Referenced equations:**

$$
    \mathrm{AIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+2 K . \qquad (28.4)
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: This is challenging. First show that the goal is to find the regressor which will most decrease SSE $=\widehat{𝒆}^{\prime} \widehat{𝒆}=\Vert\widehat{𝒆}\Vert^{2}$. Use a geometric argument to show that the regressor most parallel to $\widehat{𝒆}$ will most decreases $\Vert\widehat{𝒆}\Vert$. Show that this regressor has the greatest absolute correlation with $\widehat{𝒆}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the current active design $𝑿 _ {𝒜} \in ℝ^{n \times p}$ ($0 \le p \le n - 2$) has full column rank $p$ with residual $\widehat{𝒆} = 𝑴 _ {𝒜}𝒀 \ne 0$, an intercept is included in $𝒜$ when $p \ge 1$ (so $\widehat{𝒆}$ has sample mean zero, matching the sample correlation denominator), and—crucially for $p \ge 1$—each candidate inactive regressor $Z _ {j}$ is first residualized against the active set ($\widetilde{Z} _ {j} := 𝑴 _ {𝒜}Z _ {j} \ne 0$, i.e. partial correlation given $𝑿 _ {𝒜}$, or equivalently all $\widetilde{Z} _ {j}$ are standardized to common norm; without residualizing $Z _ {j}$ on $𝑿 _ {𝒜}$, differing multiple correlations $R _ {Z _ {j} \mid 𝒜}^{2}$ alter $\Vert 𝑴 _ {𝒜}Z _ {j}\Vert$ and the claim holds literally only at the initial step when $𝒜$ contains at most an intercept; cf. Hastie, Tibshirani, and Friedman (2009, Section 3.3.2)).

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1940-1940; manuscript p. 920.

**Note (references).** (1) Hastie, Trevor, Robert Tibshirani, and Jerome Friedman (2009): *The Elements of Statistical Learning: Data Mining, Inference, and Prediction*, Second Edition, Springer. · [DOI 10.1007/978-0-387-84858-7](https://doi.org/10.1007/978-0-387-84858-7) · [ISBN 978-0-387-84857-0](https://openlibrary.org/isbn/0387848576)
