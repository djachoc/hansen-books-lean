[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.5

**Depends on:** Definition 10.2, Definition (10.7 efficient score), Definition 10.6, Definition 10.7, Theorem A.22

**Regime.** Correctly specified model with parameter-independent support, no separate moment condition stated.

**Delivers.** The efficient score variance equals the expected Hessian.

**Statement.**
**Theorem 10.5** **Information Matrix Equality**. Assume that the model is correctly specified and the support of $X$ does not depend on $\theta$. Then the Fisher information equals the expected Hessian: $ℐ _ {\theta}=ℋ _ {\theta}$.

**Proof.**
The expected Hessian equals

$$
    \begin{aligned}
    ℋ _ {\theta} & =-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} 𝔼\left[\log f\left(X \mid \theta _ {0}\right)\right] \cr
    & =-\left.\frac{\partial}{\partial \theta} 𝔼\left[\frac{\frac{\partial}{\partial \theta^{\prime}} f(X \mid \theta)}{f(X \mid \theta)}\right]\right\vert _ {\theta=\theta _ {0}} \cr
    & =-\left.\frac{\partial}{\partial \theta} 𝔼\left[\frac{\frac{\partial}{\partial \theta^{\prime}} f(X \mid \theta)}{f\left(X \mid \theta _ {0}\right)}\right]\right\vert _ {\theta=\theta _ {0}}  \qquad (10.3)
    \end{aligned}
$$

$$
    \begin{aligned}
    & +𝔼\left[\frac{\frac{\partial}{\partial \theta} f\left(X \mid \theta _ {0}\right) \frac{\partial}{\partial \theta^{\prime}} f\left(X \mid \theta _ {0}\right)}{f\left(X \mid \theta _ {0}\right)^{2}}\right] . \qquad (10.4)
    \end{aligned}
$$

The second equality uses the Leibniz Rule to bring one of the derivatives inside the expectation. The third applies the product rule of differentiation. The outer derivative is applied first to the numerator of the second line (this is (10.3)) and applied second to the denominator of the second line (this is (10.4)).

Using the Leibniz Rule (Theorem A.22) to bring the derivative outside the expectation, (10.3) equals

$$
    \begin{aligned}
    -\left.\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} 𝔼\left[\frac{f(X \mid \theta)}{f\left(X \mid \theta _ {0}\right)}\right]\right\vert _ {\theta=\theta _ {0}} & =-\left.\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \int \frac{f(x \mid \theta)}{f\left(x \mid \theta _ {0}\right)} f\left(x \mid \theta _ {0}\right) d x\right\vert _ {\theta=\theta _ {0}} \cr
    & =-\left.\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \int f(x \mid \theta) d x\right\vert _ {\theta=\theta _ {0}}  \qquad (10.5)\cr
    & =-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} 1 \cr
    & =0 .
    \end{aligned}
$$

The first equality writes the expectation as an integral with respect to the true density $f\left(x \mid \theta _ {0}\right)$ under correct specification. The densities cancel in the second line due to the assumption of correct specification. The third equality uses the fact that $f(x \mid \theta)$ is a valid model so integrates to one.

Using the definition of the efficient score $S$, (10.4) equals $𝔼\left[S S^{\prime}\right]=ℐ _ {\theta}$. Together we have shown that $ℋ _ {\theta}=ℐ _ {\theta}$ as claimed.

**Note (addendum).** Mathematical completion: Both the statement and proof omit interiority $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, smoothness, and dominated-differentiation envelopes (and in the first line of the proof, read $-\left.\frac{\partial^{2}}{\partial \theta \partial \theta'}𝔼 _ {\theta _ {0}}[\log f(X \mid \theta)]\right\vert _ {\theta=\theta _ {0}}$, where $X \sim P _ {\theta _ {0}}$ is held fixed while $\theta$ varies). (1) *Classical* $C^{2}$ *dominated proof* (Newey and McFadden (1994, Theorem 3.3), Newey and McFadden (1994, Lemma 3.6)): Let $\mu$ be a $\sigma$-finite dominating measure, $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, and $U = B(\theta _ {0}, r) \subseteq \Theta$ an open ball on which $𝒮 = \lbrace x \in 𝒳 : f(x \mid \theta) \gt 0\rbrace$ is independent of $\theta$ and $\theta \mapsto f(x \mid \theta)$ is $C^{2}$ for $\mu$-a.e. $x \in 𝒮$, with $𝔼 _ {\theta _ {0}}\vert\log f(X \mid \theta _ {0})\vert \lt \infty$, $\sup _ {\theta \in U}(\Vert\nabla _ {\theta} f(x \mid \theta)\Vert + \Vert\nabla _ {\theta}^{2} f(x \mid \theta)\Vert) \le g(x) \in L^{1}(\mu)$, and $\sup _ {\theta \in U}(\Vert\nabla _ {\theta}\log f(X \mid \theta)\Vert + \Vert\nabla _ {\theta}^{2}\log f(X \mid \theta)\Vert) \le G(X) \in L^{1}(P _ {\theta _ {0}})$. By `Result (10.7 expected single-observation Hessian)`, $ℋ _ {\theta} = -𝔼 _ {\theta _ {0}}[\nabla _ {\theta}^{2}\log f(X \mid \theta _ {0})]$. On $𝒮$, the matrix quotient rule applied to $\nabla _ {\theta}\log f(x \mid \theta) = f(x \mid \theta)^{-1}\nabla _ {\theta} f(x \mid \theta)$ at $\theta _ {0}$ gives $-\nabla _ {\theta}^{2}\log f(x \mid \theta _ {0}) = -f(x \mid \theta _ {0})^{-1}\nabla _ {\theta}^{2} f(x \mid \theta _ {0}) + S(x)S(x)'$. Because $\Vert\nabla _ {\theta}^{2}\log f(X \mid \theta _ {0})\Vert \le G(X) \in L^{1}(P _ {\theta _ {0}})$ and $𝔼 _ {\theta _ {0}}[f(X \mid \theta _ {0})^{-1}\Vert\nabla _ {\theta}^{2} f(X \mid \theta _ {0})\Vert] = \int _ {𝒮} \Vert\nabla _ {\theta}^{2} f(x \mid \theta _ {0})\Vert\thinspace d\mu(x) \le \int _ {𝒳} g\thinspace d\mu \lt \infty$, we obtain $𝔼 _ {\theta _ {0}}\Vert S\Vert^{2} = \mathop{\mathrm{tr}}\nolimits 𝔼 _ {\theta _ {0}}[SS'] \lt \infty$; two applications of `Theorem A.14` and `Theorem A.26` (Bass (2024, Theorem 7.9)) under $g \in L^{1}(\mu)$ yield $𝔼 _ {\theta _ {0}}[f(X \mid \theta _ {0})^{-1}\nabla _ {\theta}^{2} f(X \mid \theta _ {0})] = \int _ {𝒳} \nabla _ {\theta}^{2} f(x \mid \theta _ {0})\thinspace d\mu(x) = \left.\nabla _ {\theta}^{2}\int _ {𝒳} f(x \mid \theta)\thinspace d\mu(x)\right\vert _ {\theta=\theta _ {0}} = \nabla _ {\theta}^{2}(1) = 0$, leaving $ℋ _ {\theta} = 𝔼 _ {\theta _ {0}}[SS'] = ℐ _ {\theta}$. (2) *Smoothness-free DQM curvature*: Even when $\log f(x \mid \theta)$ is not twice differentiable in $\theta$ (as in `Example (10.8 double exponential information)`), van der Vaart (1998, Theorem 5.39) shows that DQM at $\theta _ {0}$ together with local domination of $\vert\log f(X \mid \theta) - \log f(X \mid \theta _ {0})\vert$ implies $\ell(\theta) - \ell(\theta _ {0}) = -\frac{1}{2}(\theta - \theta _ {0})'ℐ _ {\theta}(\theta - \theta _ {0}) + o(\Vert\theta - \theta _ {0}\Vert^{2})$, so $ℋ _ {\theta} = ℐ _ {\theta}$ still holds; see also Newey and McFadden (1994, Result (the generalized information matrix equality)) and `hansen_2022_econometrics :: Theorem 28.4` (where $ℐ _ {\theta} = ℋ _ {\theta}$ collapses Takeuchi's TIC penalty $2\mathop{\mathrm{tr}}\nolimits(ℋ _ {\theta}^{-1}ℐ _ {\theta})$ to Akaike's ${2}K$). For $X \sim \mathrm{Uniform}(0, \theta)$ ($\theta _ {0} \gt 0$), moving support breaks the theorem: $ℐ _ {\theta} = 1/\theta _ {0}^{2}$ while $-𝔼 _ {\theta _ {0}}[\frac{\partial^{2}}{\partial \theta^{2}}\log f(X \mid \theta _ {0})] = -1/\theta _ {0}^{2}$ and $\ell(\theta)$ has a kink at $\theta _ {0}$.

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 499-499; proof lines 1155-1186; manuscript p. 204.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/HessianAndCramerRao.lean#L791-L866). Also: [`theorem_10_5`](../../../lean/Hansen_PSE/Ch10/HessianAndCramerRao.lean#L629-L684)
