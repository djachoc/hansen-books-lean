[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.12 mean-squared forecast error)

**Depends on:** Assumption 4.2

**Statement.**
One use of an estimated regression is to predict out-of-sample. Consider an out-of-sample realization $\left(Y _ {n+1}, X _ {n+1}\right)$ where $X _ {n+1}$ is observed but not $Y _ {n+1}$. Given the coefficient estimator $\widehat{\beta}$ the standard point estimator of $𝔼\left[Y _ {n+1} \mid X _ {n+1}\right]=X _ {n+1}^{\prime} \beta$ is $\widetilde{Y} _ {n+1}=X _ {n+1}^{\prime} \widehat{\beta}$. The forecast error is the difference between the actual value $Y _ {n+1}$ and the point forecast $\widetilde{Y} _ {n+1}$. This is the forecast error $\widetilde{e} _ {n+1}=Y _ {n+1}-\widetilde{Y} _ {n+1}$. The mean-squared forecast error (MSFE) is its expected squared value $\mathop{\mathrm{MSFE}}\nolimits _ {n}=𝔼\left[\widetilde{e} _ {n+1}^{2}\right]$.

**Note (addendum).** Mathematical completion: Well-posedness of $\widetilde{Y} _ {n+1} = X _ {n+1}'\widehat{\beta}$ and $\widetilde{e} _ {n+1} = Y _ {n+1} - X _ {n+1}'\widehat{\beta}$ requires $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$ ($n \ge k \ge 1$) so $\widehat{\beta}$ exists almost surely; because $\widetilde{e} _ {n+1}^{2} \ge 0$ is Borel-measurable and nonnegative, $\mathop{\mathrm{MSFE}}\nolimits _ {n} = 𝔼[\widetilde{e} _ {n+1}^{2}] \in [0, +\infty]$ is always defined in the extended reals, and is finite whenever $𝔼[e _ {n+1}^{2}] \lt \infty$, $(Y _ {n+1}, X _ {n+1}) \perp (𝒀, 𝑿)$, $𝔼\Vert X _ {n+1}\Vert^{2} \lt \infty$, and $𝔼\Vert\widehat{\beta} - \beta\Vert^{2} \lt \infty$.

**Note.** Section 4.12 Mean-Square Forecast Error. Source passage: Ch_04/Ch_04.md, lines 726-726; manuscript p. 111.
