[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.4 latent variable binary choice model)

**Depends on:** Definition (25.2 response probability), Definition (25.3 binary choice index model)

**Statement.**
An index model can be interpreted as a latent variable model. Consider

$$
    \begin{aligned}
    Y^{\ast} & =X^{\prime} \beta+e \cr
    e & \sim G(e) \cr
    Y & =\mathbb{1}\left\lbrace Y^{\ast}\gt0\right\rbrace=\left\lbrace\begin{array}{cc}
    1 & \text { if } Y^{\ast}\gt0 \cr
    0 & \text { otherwise. }
    \end{array}\right.
    \end{aligned}
$$

In this model the observables are $(Y, X)$. The variable $Y^{\ast}$ is latent, linear in $X$ and an error $e$, with the latter drawn from a symmetric distribution $G$. The observed binary variable $Y$ equals 1 if the latent variable $Y^{\ast}$ exceeds zero and equals 0 otherwise.

**Note (addendum).** Mathematical completion: Writing $e \sim G(e)$ for the marginal distribution of $e$ omits an essential structural premise: to induce the index response probability $P(x) = G(x^{\prime}\beta)$ in `Result (25.4 equivalence of latent variable and index models)`, the latent error $e$ must satisfy conditional distribution invariance $ℙ[e \le u \mid X = x] = G(u)$ for $ℙ _ {X}$-a.e. $x \in ℝ^{k}$ and all $u \in ℝ$ (equivalently, full independence $e \perp X$ with marginal CDF $G$), rather than merely marginal $e \sim G$ or mean independence $𝔼[e \mid X] = 0$. Furthermore, under symmetry $G(-u) = 1 - G(u)$ for all $u \in ℝ$, $G$ has no point masses, so $ℙ[Y^{\ast} = 0 \mid X] = ℙ[e = -X^{\prime}\beta \mid X] = 0$ a.s. and the strict threshold $Y = \mathbb{1}\lbrace Y^{\ast} \gt 0\rbrace$ agrees $ℙ$-a.s. with $Y = \mathbb{1}\lbrace Y^{\ast} \ge 0\rbrace$.

**Note.** Section 25.4 Latent Variable Interpretation. Source passage: Ch_25/Ch_25.md, lines 107-120; manuscript p. 814.
