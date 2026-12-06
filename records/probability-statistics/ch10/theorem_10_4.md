[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.4

**Depends on:** Definition 10.2, Definition (10.7 efficient score), Theorem 10.2, Theorem A.22

**Regime.** Correctly specified differentiable model with parameter-independent support and an interior true parameter.

**Delivers.** The efficient score has expectation zero.

**Statement.**
**Theorem 10.4** Assume that the model is correctly specified, the support of $X$ does not depend on $\theta$, and $\theta _ {0}$ lies in the interior of $\Theta$. Then the efficient score $S$ satisfies $𝔼[S]=0$.

**Proof.**
By the Leibniz Rule (Theorem A.22) for interchange of integration and differentiation

$$
    \begin{aligned}
    𝔼[S] & =𝔼\left[\frac{\partial}{\partial \theta} \log f\left(X \mid \theta _ {0}\right)\right] \cr
    & =\frac{\partial}{\partial \theta} 𝔼\left[\log f\left(X \mid \theta _ {0}\right)\right] \cr
    & =\frac{\partial}{\partial \theta} \ell\left(\theta _ {0}\right) \cr
    & =0 .
    \end{aligned}
$$

The final equality holds because $\theta _ {0}$ maximizes $\ell(\theta)$ at an interior point. $\ell(\theta)$ is differentiable because $f(x \mid \theta)$ is differentiable.

**Note (addendum).** Mathematical completion: Pointwise differentiability of $f(x \mid \theta)$ and parameter-independent support do not by themselves justify interchanging $\frac{\partial}{\partial \theta}$ and $𝔼[\cdot]$ (nor does Appendix A's finite-interval 1D Riemann `Theorem A.22` cover unbounded domains, discrete/mixed measures, or $\theta \in ℝ^{m}$); dominated integrability (`Theorem A.26`; Bass (2024, Theorem 7.9); Newey and McFadden (1994, Lemma 3.6)) or quadratic-mean differentiability (van der Vaart (1998, Theorem 7.2)) is required. Let $\mu$ be a $\sigma$-finite dominating measure and $U = B(\theta _ {0}, r) \subseteq \mathop{\mathrm{int}}\nolimits(\Theta)$ an open ball on which $𝒮 = \lbrace x \in 𝒳 : f(x \mid \theta) \gt 0\rbrace$ does not depend on $\theta$. (1) *Direct normalization proof*: Assume $\theta \mapsto f(x \mid \theta)$ is differentiable on $U$ for $\mu$-a.e. $x \in 𝒮$ with $\sup _ {\theta \in U} \Vert\nabla _ {\theta} f(x \mid \theta)\Vert \le g _ {1}(x) \in L^{1}(\mu)$. Then $𝔼 _ {\theta _ {0}}\Vert S\Vert = \int _ {𝒮} \Vert\nabla _ {\theta} f(x \mid \theta _ {0})\Vert\thinspace d\mu(x) \le \int _ {𝒳} g _ {1}\thinspace d\mu \lt \infty$, and for each coordinate $j$ and $0 \lt \vert h\vert \lt r$, `Theorem A.14` gives $\vert h^{-1}(f(x \mid \theta _ {0} + h e _ {j}) - f(x \mid \theta _ {0}))\vert \le g _ {1}(x) \in L^{1}(\mu)$, so `Theorem A.26` yields $𝔼 _ {\theta _ {0}}[S] = \int _ {𝒳} \nabla _ {\theta} f(x \mid \theta _ {0})\thinspace d\mu(x) = \left.\nabla _ {\theta}\int _ {𝒳} f(x \mid \theta)\thinspace d\mu(x)\right\vert _ {\theta=\theta _ {0}} = \nabla _ {\theta}(1) = 0$ without needing finite $\ell(\theta)$. (2) *Population-optimality proof (printed route, also valid under mis-specification at an interior pseudo-true maximizer* $\theta _ {0}$): Assume $𝔼\vert\log f(X \mid \theta _ {0})\vert \lt \infty$ and $\sup _ {\theta \in U} \Vert\nabla _ {\theta}\log f(X \mid \theta)\Vert \le G _ {1}(X) \in L^{1}(P _ {0})$; then `Theorem A.14` and `Theorem A.26` imply $\ell$ is differentiable on $U$ with $\nabla _ {\theta}\ell(\theta _ {0}) = 𝔼[S] = 0$ because $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ maximizes $\ell$ (`Theorem 10.2`). (3) *DQM proof without* $L^{1}(\mu)$ *envelopes*: Under differentiability in quadratic mean $\int(\sqrt{f(x \mid \theta _ {0}+h)} - \sqrt{f(x \mid \theta _ {0})} - \frac{1}{2}h'S(x)\sqrt{f(x \mid \theta _ {0})})^{2}\thinspace d\mu(x) = o(\Vert h\Vert^{2})$, expanding $0 = \int(f(x \mid \theta _ {0}+h) - f(x \mid \theta _ {0}))\thinspace d\mu(x)$ directly yields $𝔼 _ {\theta _ {0}}[S] = 0$ and $𝔼 _ {\theta _ {0}}\Vert S\Vert^{2} \lt \infty$ (van der Vaart (1998, Theorem 7.2)). Omitting parameter-independent support makes the theorem false: for $X \sim \mathrm{Uniform}(0, \theta)$ ($\theta _ {0} \gt 0$), $S = -1/\theta _ {0}$ on $(0, \theta _ {0})$ has $𝔼 _ {\theta _ {0}}[S] = -1/\theta _ {0} \ne 0$ due to the boundary term $f(\theta _ {0} \mid \theta _ {0}) = 1/\theta _ {0}$ in `Theorem A.22` (van der Vaart (1998, Counterexample 7.9)).

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 461-461; proof lines 463-474; manuscript p. 203.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L420-L490). Also: [`theorem_10_4`](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L365-L382)
