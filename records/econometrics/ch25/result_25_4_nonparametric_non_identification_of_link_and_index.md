[Econometrics: records](../README.md) / [`ch25`](README.md)

### Result (25.4 nonparametric non-identification of link and index)

**Depends on:** Definition (25.2 response probability), Definition (25.4 latent variable binary choice model)

**Regime.** nonparametric latent variable binary choice model Y* = m(X) + e, Y = 1{Y* > 0}, with e ~ G independent of X

**Delivers.** separate non-identification of nonparametric (G, m) and identification only of the composite response probability P(x) = 1 - G(-m(x))

**Statement.**
Concerning identification, if we take a broader nonparametric view the error distribution $G(u)$ is not identified.

The joint distribution identifies $P(x)$. If $G(e)$ and $m(x)$ are nonparametric they cannot be separately identified from the response probability. Only the composite (25.4) is identified.

An important implication is that there is no loss of generality in setting $G(u)$ equal to a specific parametric distribution such as the normal so long as the function $m(x)$ is treated nonparametrically.

**Proof.**
To see this, write the structural equation nonparametrically as $Y^{\ast}=m(X)+e$. The response probability is

$$
    P(x)=1-G(-m(x)) . \qquad (25.4)
$$

**Note (addendum).** Mathematical completion: Assuming $e \perp X$ has CDF $G$, separate non-identification of $(G, m)$ is proved by explicit observational equivalence: for any strictly increasing continuous bijection $T : ℝ \to ℝ$ (choosing odd $T(-u) = -T(u)$ such as $T(u) = u^{3}$ or $T(u) = \sinh(u)$ preserves zero-symmetry), define $\widetilde{m}(x) := -T(-m(x))$ and $\widetilde{e} := T(e)$ with CDF $\widetilde{G}(t) := ℙ[T(e) \le t] = G(T^{-1}(t))$; then $1 - \widetilde{G}(-\widetilde{m}(x)) = 1 - G(T^{-1}(T(-m(x)))) = 1 - G(-m(x)) = P(x)$ for every $x \in ℝ^{k}$, so, whenever $T(u _ {0}) \ne u _ {0}$ at some $u _ {0}$ with $G(v) \ne G(u _ {0})$ for all $v \ne u _ {0}$ (then $\widetilde{G}(T(u _ {0})) = G(u _ {0}) \ne G(T(u _ {0}))$, so $\widetilde{G} \ne G$; by contrast $T = \mathrm{id}$, or $e \sim \mathrm{Uniform}(-1, 1)$, $\vert m\vert \le 1$ and $T$ equal to the identity on $[-1, 1]$, returns the same pair), $(\widetilde{G}, \widetilde{m}) \ne (G, m)$ induces the identical joint distribution of $(Y, X)$ (`Definition (25.2 response probability)`). Note a boundary qualification on the concluding remark: setting $G = \Phi$ with a finite-valued function $\widetilde{m}(x) := \Phi^{-1}(P(x))$ incurs no loss of generality if and only if $0 \lt P(x) \lt 1$ on the support of $X$ (since $\Phi(ℝ) = (0, 1)$, whereas if $P(x) \in \lbrace0, 1\rbrace$ on a set of positive $ℙ _ {X}$-measure—for instance when $e \sim \mathrm{Uniform}(-1, 1)$ and $\vert m(X)\vert \gt 1$ with positive probability—then $\Phi^{-1}(P(x)) \in \lbrace-\infty, +\infty\rbrace$ cannot be represented by a finite real-valued $\widetilde{m}$).

**Note.** The derivation of the composite response probability formula (25.4) sits between the opening claim and the concluding identification summary. Section 25.4 Latent Variable Interpretation. Source passage: Ch_25/Ch_25.md, lines 158-158, 165-167; proof lines 159-163; manuscript p. 815.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L854-L885)
