[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.3 asymptotic covariance matrix and sandwich form)

**Depends on:** Definition (7.2 OLS sample moments), Definition (7.3 covariance of the regression score)

**Statement.**
The matrix $𝑽 _ {\beta}=𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1}$ is the variance of the asymptotic distribution of $\sqrt{n}(\widehat{\beta}-\beta)$. Consequently, $𝑽 _ {\beta}$ is often referred to as the **asymptotic covariance matrix** of $\widehat{\beta}$. The expression $𝑽 _ {\beta}=𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1}$ is called a **sandwich** form as the matrix $\Omega$ is sandwiched between two copies of $𝑸 _ {X X}^{-1}$.

**Note (addendum).** Mathematical completion: Because $𝑸 _ {XX} \gt 0$ is symmetric (so $(𝑸 _ {X X}^{-1})' = 𝑸 _ {X X}^{-1}$) and $\Omega = 𝔼[XX'e^{2}] \ge 0$ is symmetric positive semidefinite, the sandwich congruence $𝑽 _ {\beta} = 𝑸 _ {XX}^{-1}\Omega(𝑸 _ {XX}^{-1})'$ is symmetric positive semidefinite with $\mathop{\mathrm{rank}}\nolimits(𝑽 _ {\beta}) = \mathop{\mathrm{rank}}\nolimits(\Omega)$ (`Theorem A.4`; Horn and Johnson (2012, Theorem 4.5.8)). Crucially, $𝑽 _ {\beta}$ is the covariance matrix of the limiting Gaussian law of $\sqrt{n}(\widehat{\beta} - \beta)$, *not* necessarily $\lim _ {n \to \infty}\mathop{\mathrm{var}}\nolimits[\sqrt{n}(\widehat{\beta} - \beta)]$: unconditional finite-sample second moments of $\widehat{\beta}$ can be infinite (e.g., for $k = 1$, $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, and $n \in \lbrace1, 2\rbrace$, $𝔼[(\sum _ {i=1}^{n} X _ {i}^{2})^{-2}] = \infty$), and convergence of finite-sample moments to $𝑽 _ {\beta}$ requires uniform integrability of $\Vert\sqrt{n}(\widehat{\beta} - \beta)\Vert^{2}$ (`Theorem 6.14`).

**Note.** Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 207-207; manuscript p. 166.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
