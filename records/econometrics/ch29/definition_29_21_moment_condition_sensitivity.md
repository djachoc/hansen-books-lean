[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.21 moment condition sensitivity)

**Depends on:** Definition (29.20 high-dimensional treatment model and auxiliary reduced forms)

**Statement.**
Chernozhukov, Hansen, and Spindler (2015) introduce the following insight to understand why $\widehat{\theta} _ {\mathrm{PR}}$ may be relatively insensitive to post-model-selection. The reason why model selection invalidates inference is because when the variables $D$ and $X$ are correlated the moment condition for $\theta$ is sensitive to $\beta$. Specifically, the moment condition for $\theta$ based on (29.22) is

$$
    m(\theta, \beta)=𝔼\left[D\left(Y-D \theta-X^{\prime} \beta\right)\right]=0 .
$$

Its **sensitivity** with respect to $\beta$ is its derivative evaluated at the true coefficients

$$
    \frac{\partial}{\partial \beta} m(\theta, \beta)=-𝔼\left[D X^{\prime}\right]
$$

which is non-zero when $D$ and $X$ are correlated. This means that inclusion/exclusion of the variable $X$ has an impact on the moment condition for $\theta$ and hence its solution.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =D \theta+X^{\prime} \beta+e  \qquad (29.22)\cr
    𝔼[e \mid D, X] & =0
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assuming $𝔼[D^{2} + Y^{2} + \max _ {1 \le j \le p}X _ {j}^{2}] \lt \infty$, Cauchy–Schwarz ensures $𝔼\vert D(Y - D\theta - X^{\prime}\beta)\vert \lt \infty$ for all $(\theta, \beta) \in ℝ \times ℝ^{p}$ and makes $m(\theta, \beta) = 𝔼[DY] - \theta 𝔼[D^{2}] - 𝔼[DX^{\prime}]\beta$ an exact affine map in $(\theta, \beta)$, so interchanging $\frac{\partial}{\partial\beta}$ with $𝔼[\cdot]$ requires no additional local domination and yields the $1 \times p$ row Jacobian $\frac{\partial}{\partial\beta^{\prime}}m(\theta, \beta) = -𝔼[DX^{\prime}]$ (written as a column or row according to matrix-derivative convention). In general infinite-dimensional nuisance spaces $T$, this derivative generalizes to the pathwise Gateaux derivative $\partial _ {\eta}𝔼[\psi(W; \theta _ {0}, \eta _ {0})][\eta - \eta _ {0}] := \frac{d}{dr}𝔼[\psi(W; \theta _ {0}, \eta _ {0} + r(\eta - \eta _ {0}))]\big\vert _ {r=0}$ (Chernozhukov et al. (2018, Definition 2.1)).

**Note.** Section 29.21 Post-Regularization Lasso. Source passage: Ch_29/Ch_29.md, lines 847-859; manuscript p. 947-948.

**Note (references).** (1) Chernozhukov, Victor, Christian B. Hansen, and Martin Spindler (2015): “Post-selection and post-regularization inference in linear models with many controls and instruments,” *American Economic Review Papers and Proceedings*, 105, 486-490. · [DOI 10.1257/aer.p20151022](https://doi.org/10.1257/aer.p20151022) (2) Chernozhukov, Victor, Denis Chetverikov, Mert Demirer, Esther Duflo, Christian B. Hansen, Whitney Newey, and James Robins (2018): “Double/debiased machine learning for treatment and structural parameters,” *The Econometrics Journal*, 21, C1-C68. · [DOI 10.1111/ectj.12097](https://doi.org/10.1111/ectj.12097)
