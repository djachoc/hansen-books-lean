[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Result (10.7 expected single-observation Hessian)

**Depends on:** Definition (10.7 likelihood Hessian), Definition 10.7

**Regime.** Twice differentiable model density and parameter-independent support, no separate moment condition stated.

**Delivers.** The negative Hessian of the expected log density equals the expectation of the negative single-observation log-density Hessian.

**Statement.**
When $f(x \mid \theta)$ is twice differentiable in $\theta$ and the support of $X$ does not depend on $\theta$ the expected Hessian equals the expectation of the likelihood Hessian for a single observation:

$$
    ℋ _ {\theta}=-𝔼\left[\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \log f\left(X \mid \theta _ {0}\right)\right] .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $ℋ _ {\theta} = -𝔼[\nabla _ {\theta}^{2}\log f(X \mid \theta _ {0})]$): Assume $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, an open convex ball $U = B(\theta _ {0}, r) \subseteq \Theta$ such that $P _ {0}(\lbrace x : \forall \theta \in U,\thinspace f(x \mid \theta) \gt 0\rbrace) = 1$, $𝔼\vert\log f(X \mid \theta _ {0})\vert \lt \infty$, twice differentiability of $\theta \mapsto \log f(X \mid \theta)$ on $U$ $P _ {0}$-almost surely, and $P _ {0}$-integrable envelopes $G _ {1}, G _ {2} \in L^{1}(P _ {0})$ satisfying $\sup _ {\theta \in U} \Vert\nabla _ {\theta}\log f(X \mid \theta)\Vert \le G _ {1}(X)$ and $\sup _ {\theta \in U} \Vert\nabla _ {\theta}^{2}\log f(X \mid \theta)\Vert \le G _ {2}(X)$ $P _ {0}$-a.s. (Newey and McFadden (1994, Lemma 3.6)). First, for all $\theta \in U$, `Theorem A.14` gives $\vert\log f(X \mid \theta)\vert \le \vert\log f(X \mid \theta _ {0})\vert + r G _ {1}(X) \in L^{1}(P _ {0})$, and for each coordinate $k \in \lbrace1, \dots, m\rbrace$ and small $h \ne 0$, $\vert h^{-1}(\log f(X \mid \theta + h e _ {k}) - \log f(X \mid \theta))\vert \le G _ {1}(X) \in L^{1}(P _ {0})$, so `Theorem A.26` (Bass (2024, Theorem 7.9)) yields $\partial _ {\theta _ {k}}\ell(\theta) = 𝔼[\partial _ {\theta _ {k}}\log f(X \mid \theta)]$ on $U$. Second, for each $j \in \lbrace1, \dots, m\rbrace$ and small $h \ne 0$, `Theorem A.14` gives $\vert h^{-1}(\partial _ {\theta _ {k}}\log f(X \mid \theta _ {0} + h e _ {j}) - \partial _ {\theta _ {k}}\log f(X \mid \theta _ {0}))\vert \le G _ {2}(X) \in L^{1}(P _ {0})$, so a second application of `Theorem A.26` yields $\frac{\partial^{2}}{\partial \theta _ {j}\partial \theta _ {k}}\ell(\theta _ {0}) = 𝔼[\frac{\partial^{2}}{\partial \theta _ {j}\partial \theta _ {k}}\log f(X \mid \theta _ {0})]$, and negating gives the stated matrix identity (under either correct specification or mis-specification). Note that $P _ {0}$-almost sure twice differentiability at $\theta _ {0}$ *without* differentiability across $U$ is false: in `Example (10.8 double exponential information)`, $\frac{d^{2}}{d\theta^{2}}\log f(X \mid \theta _ {0}) = 0$ $P _ {\theta _ {0}}$-a.s., giving $-𝔼[\frac{d^{2}}{d\theta^{2}}\log f(X \mid \theta _ {0})] = 0 \ne 1 = ℋ _ {\theta}$.

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 493-497; manuscript p. 204.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/HessianAndCramerRao.lean#L403-L482)
