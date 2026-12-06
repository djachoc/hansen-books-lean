[Econometrics: records](../README.md) / [`examples_ch03`](README.md)

### Example (3.24 powers of work experience)

**Depends on:** Definition (3.24 reciprocal condition number), Example (Section 3.7 Illustration), Procedure (3.24 regressor orthogonalization)

**Statement.**
To illustrate, consider a wage regression using the sample from (3.13) on powers of experience $X$ from 1 through $k$ (e.g. $X, X^{2}, X^{3}, \ldots, X^{k}$ ). We calculated the reciprocal condition number $C$ for each $k$, and found that $C$ is decreasing as $k$ increases, indicating increasing ill-conditioning. Indeed, for $k=5$, we find $C=\text{6e-17}$, which is lower than double precision accuracy. This means that a regression on $\left(X, X^{2}, X^{3}, X^{4}, X^{5}\right)$ is ill-conditioned. The regressor matrix, however, is not singular. The low value of $C$ is not due to algebraic singularity but rather is due to a lack of balance and high collinearity.

Ill-conditioned regressors have the potential problem that the numerical results (the reported coefficient estimates) will be inaccurate. It may not be a concern in most applications as this only occurs in extreme cases. Nevertheless, we should try and avoid ill-conditioned regressions whenever possible.

There are strategies which can reduce or even eliminate ill-conditioning. Often it is sufficient to rescale the regressors. A simple rescaling which often works for non-negative regressors is to divide each by its sample mean, thus replace $X _ {j i}$ with $X _ {j i} / \bar{X} _ {j}$. In the above example with the powers of experience, this means replacing $X _ {i}^{2}$ with $X _ {i}^{2} /\left(n^{-1} \sum _ {i=1}^{n} \mkern0mu X _ {i}^{2}\right)$, etc. Doing so dramatically reduces the ill-conditioning. With this scaling, regressions for $k \leq 11$ satisfy $C \geq \text{1e-15}$. Another rescaling specific to a regression with powers is to first rescale the regressor to lie in [-1,1] before taking powers. With this scaling, regressions for $k \leq 16$ satisfy $C \geq \text{1e-15}$. A simpler scaling option is to rescale the regressor to lie in [0,1] before taking powers. With this scaling, regressions for $k \leq 9$ satisfy $C \geq \text{1e-15}$. This is often sufficient for applications.

If we apply this method to the above example, we obtain a condition number close to 1 for $k \leq 20$.

**Referenced equations:**

$$
    \widehat{\log (\textit{wage})}=0.143 \textit{education}+0.036 \textit{experience}-0.071 \textit{experience}^{2} / 100+0.575 \text {. } \qquad (3.13)
$$

**Note (addendum).** Mathematical completion: Algebraic non-singularity of $𝑿 = [X _ {i}, X _ {i}^{2}, \dots, X _ {i}^{k}] _ {i=1}^{n} \in ℝ^{n \times k}$ follows from the Vandermonde determinant (Horn and Johnson (2012, Section 0.9.11)): if the sample contains at least $k$ distinct nonzero values $x _ {i _ {1}}, \dots, x _ {i _ {k}}$ of experience (which holds in the $n = 268$ CPS subsample for $k = 5$), the corresponding $k \times k$ submatrix has determinant $(\prod _ {m=1}^{k} x _ {i _ {m}})\prod _ {1 \le r \lt s \le k}(x _ {i _ {s}} - x _ {i _ {r}}) \ne 0$, so $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ and $𝑿^{\prime}𝑿 \gt 0$ in exact real arithmetic (and with an intercept $[1, X _ {i}, \dots, X _ {i}^{k}]$, nonsingularity holds iff at least $k + 1$ distinct values occur). In IEEE-754 double precision, unscaled raw powers up to $X _ {i}^{5}$ produce diagonal entries in $𝑿^{\prime}𝑿$ spanning $\sim 51^{10} \approx 1.2 \times 10^{17}$ so $C = \lambda _ {\min}/\lambda _ {\max} \approx 6 \times 10^{-17} \lt 2^{-52}$; rescaling onto $[-1, 1]$ removes scale imbalance (extending $C \ge 10^{-15}$ to $k \le 16$, before monomial collinearity akin to the Hilbert matrix $\int _ {-1}^{1} x^{r+s}\thinspace dx$ dominates), while sequential orthogonalization constructs discrete orthogonal polynomials and yields $C$ "close to 1" (rather than exact ${1}$) due to accumulated floating-point roundoff in classical sequential residualization up to $k = 20$.

**Note.** The final calculation applies the sequential orthogonalization procedure in the same section. Section 3.24 Collinearity Errors. Source passage: Ch_03/Ch_03.md, lines 1288-1292, 1295-1295; manuscript p. 89.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
