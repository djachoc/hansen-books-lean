[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.10 sample and standardized design matrices)

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.7 series weight functions and kernel representation)

**Statement.**
One of the challenges which arise when developing a theory for the least squares estimator is how to describe the large-sample behavior of the sample design matrix

$$
    \widehat{𝑸} _ {K}=\frac{1}{n} \sum _ {i=1}^{n} X _ {K i} X _ {K i}^{\prime}
$$

as $K \rightarrow \infty$. The difficulty is that its dimension changes with $K$ so we cannot apply a standard WLLN.

It turns out to be convenient if we first rotate the regressor vector so that the elements are orthogonal in expectation. Thus we define the standardized regressors and design matrix as

$$
    \begin{aligned}
    \widetilde{X} _ {K i} & =𝑸 _ {K}^{-1 / 2} X _ {K i} \cr
    \widetilde{𝑸} _ {K} & =\frac{1}{n} \sum _ {i=1}^{n} \widetilde{X} _ {K i} \widetilde{X} _ {K i}^{\prime} .
    \end{aligned}
    \qquad (20.18)
$$

Note that $𝔼\left[\widetilde{X} _ {K} \widetilde{X} _ {K}^{\prime}\right]=𝑰 _ {K}$. The standardized regressors are not used in practice; they are introduced only to simplify the theoretical derivations.

**Note (addendum).** Mathematical completion: Assuming $𝟎 \lt 𝑸 _ {K} \lt \infty$, the symmetric positive definite matrix square root $𝑸 _ {K}^{1/2}$ (`Definition (A.13 matrix square root)`) yields standardized regressors $\widetilde{X} _ {Ki} = 𝑸 _ {K}^{-1/2}X _ {Ki}$ satisfying $𝔼[\widetilde{X} _ {Ki}\widetilde{X} _ {Ki}^{\prime}] = 𝑰 _ {K}$, $\Vert\widetilde{X} _ {Ki}\Vert _ {2} = \zeta _ {K}(X _ {i}) \le \zeta _ {K}$ almost surely when $ℙ[X _ {i} \in S] = 1$, and $\widehat{𝑸} _ {K} = 𝑸 _ {K}^{1/2}\widetilde{𝑸} _ {K}𝑸 _ {K}^{1/2}$. By Sylvester's law of inertia (Horn and Johnson (2012, Theorem 4.5.8)), $\widehat{𝑸} _ {K}$ is invertible if and only if $\widetilde{𝑸} _ {K}$ is invertible, in which case $\widehat{𝑸} _ {K}^{-1} = 𝑸 _ {K}^{-1/2}\widetilde{𝑸} _ {K}^{-1}𝑸 _ {K}^{-1/2}$; moreover, $\widetilde{𝑸} _ {K}$ is invariant up to orthogonal conjugation $\widetilde{𝑸} _ {K} \mapsto 𝑼\widetilde{𝑸} _ {K}𝑼^{\prime}$ ($𝑼^{\prime}𝑼 = 𝑰 _ {K}$) under invertible basis changes $Z _ {K} = 𝑨X _ {K}$, so its eigenvalues—and hence $\Vert\widetilde{𝑸} _ {K} - 𝑰 _ {K}\Vert$—depend only on $\mathop{\mathrm{span}}\nolimits(X _ {K})$ and not on the chosen basis.

**Note.** Defines the sample design matrix $\widehat{𝑸} _ K = n^{-1} \sum _ {i=1}^n X _ {K i} X _ {K i}^{\prime}$ and the theoretically standardized regressors $\widetilde{X} _ {K i} = 𝑸 _ K^{-1/2} X _ {K i}$ and standardized sample design matrix $\widetilde{𝑸} _ K = n^{-1} \sum _ {i=1}^n \widetilde{X} _ {K i} \widetilde{X} _ {K i}^{\prime}$ in (20.18) satisfying $𝔼[\widetilde{X} _ K \widetilde{X} _ K^{\prime}] = 𝑰 _ K$. Section 20.10 Matrix Convergence. Source passage: Ch_20/Ch_20.md, lines 405-423; manuscript p. 719.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
