[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.16 fitted residuals and leave-one-out prediction errors)

**Depends on:** Definition (20.1 series least squares estimator)

**Statement.**
The fitted regression at $x=X _ {i}$ is $\widehat{m} _ {K}\left(X _ {i}\right)=X _ {K i}^{\prime} \widehat{\beta} _ {K}$ and the fitted residual is $\widehat{e} _ {K i}=Y _ {i}-\widehat{m} _ {K}\left(X _ {i}\right)$. The leave-one-out prediction errors are

$$
    \widetilde{e} _ {K i}=Y _ {i}-\widehat{m} _ {K,-i}\left(X _ {i}\right)=Y _ {i}-X _ {K i}^{\prime} \widehat{\beta} _ {K,-i}
$$

where $\widehat{\beta} _ {K,-i}$ is the least squares coefficient with the $i^{\text {th }}$ observation omitted. Using (3.44) we have the simple computational formula

$$
    \tilde{e} _ {K i}=\widehat{e} _ {K i}\left(1-X _ {K i}^{\prime}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} X _ {K i}\right)^{-1} . \qquad (20.29)
$$

**Referenced equations:**

$$
    \widetilde{e} _ {i}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i} \qquad (3.44)
$$

**Note (addendum).** Mathematical completion: The leave-one-out shortcut $\tilde{e} _ {Ki} = (1 - h _ {Kii})^{-1}\widehat{e} _ {Ki}$ in (20.30) (`Theorem 3.7`, proved via the Sherman-Morrison rank-one update $(𝑿 _ {K}^{\prime}𝑿 _ {K} - X _ {Ki}X _ {Ki}^{\prime})^{-1} = (𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1} + (1 - h _ {Kii})^{-1}(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}X _ {Ki}X _ {Ki}^{\prime}(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}$) requires both $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}) = K$ and $h _ {Kii} \lt 1$ for every $i = 1, \dots, n$ (equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K,(-i)}) = K$ for every leave-one-out subsample; note $0 \le h _ {Kii} \le 1$ always holds by idempotence of $𝑷 _ {K} = 𝑿 _ {K}(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}𝑿 _ {K}^{\prime}$ in `Result (A.11 quadratic form bounds for idempotent matrices)`, while $h _ {K i i} = 1$ occurs if observation $i$ alone identifies a basis function, such as a solitary observation beyond the rightmost spline knot). Under `Assumption 20.1`, on $E _ {n} = \lbrace\lambda _ {\min}(\widetilde{𝑸} _ {K}) \ge 1/2\rbrace$ (`Theorem 20.5`), uniform leverage vanishing holds automatically: $\max _ {1 \le i \le n} h _ {Kii} = n^{-1}\max _ {1 \le i \le n}\widetilde{X} _ {Ki}^{\prime}\widetilde{𝑸} _ {K}^{-1}\widetilde{X} _ {Ki} \le \frac{2\zeta _ {K}^{2}}{n} \to 0$, so $1 - h _ {Kii} \ge 1/2$ uniformly across all $i = 1, \dots, n$ w.p.a. 1.

**Note.** Defines the fitted values $\widehat{m} _ K(X _ i)$, fitted residuals $\widehat{e} _ {K i}$, leave-one-out estimator $\widehat{\beta} _ {K,-i}$, and leave-one-out prediction errors $\widetilde{e} _ {K i}$ with leverage shortcut formula (20.29). Section 20.16 Residuals and Regression Fit. Source passage: Ch_20/Ch_20.md, lines 599-609; manuscript p. 725.
