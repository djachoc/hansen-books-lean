[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.20 leave-one-out prediction and residual)

**Depends on:** Definition (3.20 leave-one-out regression estimator), Definition (3.8 fitted value and residual)

**Statement.**
The leave-one-out predicted value for $Y _ {i}$ is $\widetilde{Y} _ {i}=X _ {i}^{\prime} \widehat{\beta} _ {(-i)}$. This is the predicted value obtained by estimating $\beta$ on the sample without observation $i$ and then using the covariate vector $X _ {i}$ to predict $Y _ {i}$. Notice that $\widetilde{Y} _ {i}$ is an authentic prediction as $Y _ {i}$ is not used to construct $\widetilde{Y} _ {i}$. This is in contrast to the fitted values $\widehat{Y} _ {i}$ which are functions of $Y _ {i}$.

The **leave-one-out residual**, **prediction error**, or **prediction residual** is $\widetilde{e} _ {i}=Y _ {i}-\widetilde{Y} _ {i}$. The prediction errors may be used as estimators of the errors instead of the residuals. The prediction errors are better estimators than the residuals because the former are based on authentic predictions.

**Note (addendum).** Mathematical completion: Well-posedness of $\widetilde{Y} _ {i} = X _ {i}^{\prime}\widehat{\beta} _ {(-i)}$ and $\widetilde{e} _ {i} = Y _ {i} - \widetilde{Y} _ {i}$ for a given $i \in \lbrace1, \dots, n\rbrace$ requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $h _ {ii} \lt 1$ (or more generally $X _ {i} \in \mathop{\mathrm{row}}\nolimits(𝑿 _ {(-i)})$ so $X _ {i}^{\prime}\widehat{\beta} _ {(-i)}$ is invariant across deleted-sample normal-equation solutions). Statistically, under mutually independent observations $(Y _ {j}, X _ {j}) _ {j=1}^{n}$ with $𝔼[e _ {j} \mid X _ {j}] = 0$, $\widehat{\beta} _ {(-i)}$ is measurable with respect to $\lbrace(Y _ {j}, X _ {j}) : j \ne i\rbrace$ and hence conditionally independent of $e _ {i}$ given $𝑿$, yielding $𝔼[\widetilde{e} _ {i} \mid 𝑿] = 0$ and $𝔼[\widetilde{e} _ {i}^{2} \mid 𝑿] = \sigma _ {i}^{2} + X _ {i}^{\prime}\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {(-i)} \mid 𝑿]X _ {i} \ge \sigma _ {i}^{2}$, whereas $\widehat{e} _ {i}$ depends on $Y _ {i}$ and shrinks $𝔼[\widehat{e} _ {i}^{2} \mid 𝑿]$ to $(1 - h _ {ii})\sigma^{2}$ under homoskedasticity (`Result (4.10 conditional moments of residuals)` and `Theorem 4.6`).

**Note.** Section 3.20 Leave-One-Out Regression. Source passage: Ch_03/Ch_03.md, lines 1101-1103; manuscript p. 83.
