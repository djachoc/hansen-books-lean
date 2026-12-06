[Econometrics: records](../README.md) / [`ch27`](README.md)

### Definition (27.11 nonparametric selection model and propensity score)

**Depends on:** none

**Statement.**
A nonparametric selection model is

$$
    \begin{aligned}
    Y^{\ast} & =m(X)+e \cr
    S^{\ast} & =g(Z)+u \cr
    S & =\mathbb{1}\left\lbrace S^{\ast}\gt0\right\rbrace \cr
    Y & =\left\lbrace\begin{array}{cl}
    Y^{\ast} & \text { if } S=1 \cr
    \text { missing } & \text { if } S=0
    \end{array}\right.
    \end{aligned}
$$

where the distribution of $(e, u)$ is unknown. For simplicity we assume that $(e, u)$ are independent of $(X, Z)$.

Selection occurs if $u\gt-g(Z)$. This is unaffected by monotonically increasing transformations. Therefore the distribution of $u$ is not separately identified from the function $g(Z)$. Consequently we can normalize the distribution of $u$ to a convenient form. Here we use the normal distribution: $u \sim \Phi(x)$.

Since the functions $m(X)$ and $g(Z)$ are nonparametric we can use series methods to approximate them by linear models of the form $m(X)=X^{\prime} \beta$ and $g(Z)=Z^{\prime} \gamma$ after suitable variable transformation. We will use this latter notation to link the models to estimation methods.

The conditional probability of selection is

$$
    p(Z)=ℙ[S=1 \mid Z]=ℙ\left[u\gt-Z^{\prime} \gamma \mid Z\right]=\Phi\left(Z^{\prime} \gamma\right) .
$$

The probability $p(Z)$ is known as the **propensity score**; it is nonparametrically identified from the joint distribution of $(S, Z)$, so the function $g(Z)=Z^{\prime} \gamma$ is identified. The coefficient $\gamma$ and propensity score can be estimated by binary choice methods, for example by a series probit regression.

**Note (addendum).** Mathematical completion: Normalizing $u \sim \mathrm{N}(0, 1)$ in $S = \mathbb{1}\lbrace\tilde{g}(Z) + \tilde{u} \gt 0\rbrace$ with $(\tilde{e}, \tilde{u}) \perp (X, Z)$ is without loss of generality if the raw selection error $\tilde{u}$ has a continuous, strictly increasing CDF $F _ {\tilde{u}} : ℝ \to (0, 1)$ and $0 \lt p(z) = ℙ[S = 1 \mid Z = z] \lt 1$ for all $z$: then $F _ {-\tilde{u}}(t) = 1 - F _ {\tilde{u}}(-t) \in (0, 1)$ is continuous and strictly increasing, and the monotone transformation $u := -\Phi^{-1}(F _ {-\tilde{u}}(-\tilde{u})) \sim \mathrm{N}(0, 1)$ satisfies $(e, u) \perp (X, Z)$ and $\lbrace\tilde{u} \gt -\tilde{g}(Z)\rbrace = \lbrace u \gt -g(Z)\rbrace$ a.s. with finite $g(z) := \Phi^{-1}(p(z)) \in ℝ$ (`hansen_2022_probabilitystatistics :: Definition (5.2 standard normal distribution function)`), whereas boundary probabilities $p(z) \in \lbrace0, 1\rbrace$ would send $\Phi^{-1}(p(z))$ to $\pm\infty$. Independence $(e, u) \perp (X, Z)$ also implies the index-sufficiency identity $ℙ[S = 1 \mid X, Z] = ℙ[u \gt -g(Z) \mid X, Z] = \Phi(g(Z)) = ℙ[S = 1 \mid Z] = p(Z)$ (so $Z$ must include every outcome covariate in $X$ that influences selection), and replacing $(m(X), g(Z))$ by $(X'\beta, Z'\gamma)$ represents $\text{finite-}K _ {n}$ series approximations whose approximation bias vanishes asymptotically as $K _ {n} \to \infty$ (Das, Newey, and Vella (2003)).

**Note.** Section 27.11 Nonparametric Selection. Source passage: Ch_27/Ch_27.md, lines 471-497; manuscript p. 865.

**Note (references).** (1) Das, Mitali, Whitney K. Newey, and Francis Vella (2003): “Nonparametric estimation of sample selection models,” *The Review of Economic Studies*, 70, 33-58. · [DOI 10.1111/1467-937x.00236](https://doi.org/10.1111/1467-937x.00236) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
