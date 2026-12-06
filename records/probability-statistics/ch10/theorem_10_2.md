[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.2

**Depends on:** Definition 10.2, Definition (10.4 expected log density), Theorem 2.9

**Regime.** Correctly specified parametric model with a unique true parameter, no separate moment condition stated.

**Delivers.** The true parameter maximizes the expected log density.

**Statement.**
**Theorem 10.2** When the model is correctly specified the true parameter $\theta _ {0}$ maximizes the expected log density $\ell(\theta)$.

$$
    \theta _ {0}=\underset{\boldsymbol{\theta} \in \Theta}{\mathop{\mathrm{argmax}}\nolimits} \ell(\theta) .
$$

**Proof.**
Take any $\theta \neq \theta _ {0}$. Since the difference of logs is the log of the ratio

$$
    \ell(\theta)-\ell\left(\theta _ {0}\right)=𝔼\left[\log (f(X \mid \theta))-\log(f(X \mid \theta _ {0})\right]=𝔼\left[\log \left(\frac{f(X \mid \theta)}{f\left(X \mid \theta _ {0}\right)}\right)\right]\lt\log \left(𝔼\left[\frac{f(X \mid \theta)}{f\left(X \mid \theta _ {0}\right)}\right]\right) .
$$

The inequality is Jensen's inequality (Theorem 2.9) since the logarithm is a concave function. The inequality is strict since $f(X \mid \theta) \neq f\left(X \mid \theta _ {0}\right)$ with positive probability. Let $f(x)=f\left(x \mid \theta _ {0}\right)$ be the true density. The right-hand-side equals

$$
    \begin{aligned}
    \log \left(\int \frac{f(x \mid \theta)}{f\left(x \mid \theta _ {0}\right)} f(x) d x\right) & =\log \left(\int \frac{f(x \mid \theta)}{f\left(x \mid \theta _ {0}\right)} f\left(x \mid \theta _ {0}\right) d x\right) \cr
    & =\log \left(\int f(x \mid \theta) d x\right) \cr
    & =\log (1) \cr
    & =0 .
    \end{aligned}
$$

The third equality is the fact that any valid density integrates to one. We have shown that for any $\theta \neq \theta _ {0}$

$$
    \ell(\theta)=𝔼\left[\log(f(X \mid \theta)\right]\lt\log\big(f(X \mid \theta _ {0}) .
$$

This proves that $\theta _ {0}$ maximizes $\ell(\theta)$ as claimed.

**Note (printed slip).** In the final displayed inequality of the proof, the right-hand side prints log(f(X ∣ θ₀) without the expectation operator (and both sides omit a closing parenthesis); read E[log(f(X ∣ θ))] < E[log(f(X ∣ θ₀))] = ℓ(θ₀).

**Note (addendum).** Mathematical completion (valid proof of $\lbrace\theta _ {0}\rbrace = \mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta}\ell(\theta){}$): Assume a common $\sigma$-finite dominating measure $\mu$ on $(𝒳, ℬ)$, correct specification with point identification (`Definition 10.2`: $f(x \mid \theta) = f(x \mid \theta _ {0})$ $\mu$-a.e. implies $\theta = \theta _ {0}$), and finite true log-likelihood $𝔼 _ {\theta _ {0}}\vert\log f(X \mid \theta _ {0})\vert \lt \infty$ (without finite $\ell(\theta _ {0})$, for the heavy-tailed location family $f(x \mid \theta) = [2(\vert x - \theta\vert + e)(\log(\vert x - \theta\vert + e))^{2}]^{-1}$ on $ℝ$, $\ell(\theta) = -\infty$ for *every* $\theta \in ℝ$, so uniqueness of the maximizer of $\ell$ fails even though $𝔼 _ {\theta _ {0}}[\log(f(X \mid \theta)/f(X \mid \theta _ {0}))] \lt 0$ for $\theta \ne \theta _ {0}$!). Moreover, two intermediate steps in the printed proof fail literally when the support varies with $\theta$: for $X \sim \mathrm{Uniform}(0, \theta _ {0})$ with $\theta _ {0} = 1$ and $\theta = 2$, on $S _ {0} = \lbrace x : f(x \mid \theta _ {0}) \gt 0\rbrace = (0, 1)$ the ratio $W = f(X \mid 2)/f(X \mid 1) \equiv 1/2$ is constant $P _ {\theta _ {0}}$-a.s., so Jensen's inequality is an *equality* ($𝔼 _ {\theta _ {0}}[\log W] = \log(1/2) = \log 𝔼 _ {\theta _ {0}}[W]$, not $\lt$) and $𝔼 _ {\theta _ {0}}[W] = \int _ {S _ {0}} f(x \mid \theta)\thinspace d\mu(x) = P _ {\theta}(S _ {0}) = 1/2 \lt 1$ (so $\log 𝔼 _ {\theta _ {0}}[W] = -\log 2 \ne 0$). A complete proof valid simultaneously for discrete, continuous, and moving-support models (van der Vaart (1998, Lemma 5.35); Newey and McFadden (1994, Lemma 2.2) only when $𝔼 _ {\theta _ {0}}\vert\log f(X \mid \theta)\vert \lt \infty$ for every $\theta$) fixes any $\theta \ne \theta _ {0}$: if $P _ {\theta _ {0}}(\lbrace x : f(x \mid \theta) = 0\rbrace) \gt 0$, then $(\log(f(X \mid \theta)/f(X \mid \theta _ {0}))) _ {+} \le f(X \mid \theta)/f(X \mid \theta _ {0}) \in L^{1}(P _ {\theta _ {0}})$ gives $\ell(\theta) - \ell(\theta _ {0}) = -\infty \lt 0$; otherwise $f(X \mid \theta) \gt 0$ $P _ {\theta _ {0}}$-a.s., and applying $\log u \le u - 1$ ($u \gt 0$, with equality iff $u = 1$) on $S _ {0}$ yields $\ell(\theta) - \ell(\theta _ {0}) = \int _ {S _ {0}} \log\negthinspace\left(\frac{f(x \mid \theta)}{f(x \mid \theta _ {0})}\right) f(x \mid \theta _ {0})\thinspace d\mu(x) \le \int _ {S _ {0}} (f(x \mid \theta) - f(x \mid \theta _ {0}))\thinspace d\mu(x) = P _ {\theta}(S _ {0}) - 1 \le 0$ (or via $2\log u \le 2(u - 1)$ applied to $u = \sqrt{f(x \mid \theta)/f(x \mid \theta _ {0})}$, $\ell(\theta) - \ell(\theta _ {0}) \le -\int _ {𝒳}(\sqrt{f(x \mid \theta)} - \sqrt{f(x \mid \theta _ {0})})^{2}\thinspace d\mu(x){}$). Equality $\ell(\theta) = \ell(\theta _ {0})$ holds iff both $P _ {\theta}(S _ {0}) = 1$ (forcing $f(x \mid \theta) = 0$ $\mu$-a.e. on $S _ {0}^{c}$) and $f(x \mid \theta)/f(x \mid \theta _ {0}) = 1$ $\mu$-a.e. on $S _ {0}$, i.e., $f(x \mid \theta) = f(x \mid \theta _ {0})$ $\mu$-a.e. (Bass (2024, Theorem 13.4)), which is ruled out for $\theta \ne \theta _ {0}$ by point identification.

**Note.** Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 166-170; proof lines 1116-1139; manuscript p. 196.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L221-L280). Also: [`theorem_10_2_gibbs_diff`](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L201-L219)
