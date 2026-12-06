[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition 13.1

**Depends on:** Definition (13.4 GMM criterion function)

**Statement.**
**Definition 13.1** The **Generalized Method of Moments (GMM)** estimator is

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) .
$$

**Note (addendum).** Mathematical completion: Minimizing $J(\beta)$ over a parameter space $B \subseteq ℝ^{k}$ requires explicit existence and measurable-selection hypotheses: (1) For nonlinear moments on a nonempty compact set $B \subset ℝ^{k}$, if $w \mapsto g(w, \beta)$ is Borel measurable for each $\beta \in B$, $\beta \mapsto g(w, \beta)$ is continuous on $B$ a.s., and $𝑾$ (or a random weight matrix $\widehat{𝑾}$) is symmetric positive semidefinite, then $\beta \mapsto J(\beta)$ is a Carathéodory integrand, so $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in B}J(\beta)$ is nonempty and compact by Weierstrass's theorem and admits a Borel-measurable selector $\widehat{\beta} _ {\mathrm{gmm}}$ by the Measurable Maximum Theorem (Jennrich (1969, Lemma 2)). (2) On non-compact $B = ℝ^{k}$, nonlinear criteria need not attain their infimum (for $g _ {i}(\beta) = e^{\beta}$ and $W = 1$, $J(\beta) = ne^{2\beta} \gt 0$ has $\inf _ {\beta \in ℝ}J(\beta) = 0$ unattained), whereas for linear IV moments on $B = ℝ^{k}$ with $𝑾 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$, $J(\beta)$ is strictly convex and coercive, ensuring a unique global minimizer (`Theorem 13.1`). (3) In the just-identified case $k = \ell$, equality $\widehat{\beta} _ {\mathrm{gmm}} = \widehat{\beta} _ {\mathrm{mm}}$ holds uniquely whenever $\bar{g} _ {n}(\beta) = 0$ has a unique solution $\widehat{\beta} _ {\mathrm{mm}} \in B$ and $𝑾 \gt 0$ is strictly positive definite (if $𝑾 \ge 0$ is singular, spurious minimizers can arise with $\bar{g} _ {n}(\beta) \in \ker(𝑾) \setminus \lbrace0\rbrace$).

**Note.** In the just-identified case $k = \ell$, the method of moments estimator satisfies $J(\widehat{\beta} _ {\mathrm{mm}}) = 0$ and therefore $\widehat{\beta} _ {\mathrm{gmm}} = \widehat{\beta} _ {\mathrm{mm}}$ independently of the positive definite weight matrix $𝑾$. Section 13.4 Overidentified Moment Equations. Source passage: Ch_13/Ch_13.md, lines 121-125; manuscript p. 416.

**Note (references).** (1) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731)
