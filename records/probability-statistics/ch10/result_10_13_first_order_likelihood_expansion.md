[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Result (10.13 first-order likelihood expansion)

**Depends on:** Theorem 10.8, Definition (10.4 average log likelihood), Definition (10.7 likelihood score), Definition (10.7 likelihood Hessian)

**Regime.** Consistent MLE with a first-order condition and differentiable score in the classical Taylor argument, inherited: Theorem 10.8.

**Delivers.** First-order approximation to the centered, root-n scaled MLE in equation (10.1).

**Statement.**

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right) \simeq\left(-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \bar{\ell} _ {n}\left(\theta _ {0}\right)\right)^{-1}\left(\sqrt{n} \frac{\partial}{\partial \theta} \bar{\ell} _ {n}\left(\theta _ {0}\right)\right) . \qquad (10.1)
$$

**Proof.**
The MLE $\widehat{\theta}$ maximizes the average log-likelihood $\bar{\ell} _ {n}(\theta)$ so satisfies the first order condition

$$
    0=\frac{\partial}{\partial \theta} \bar{\ell} _ {n}(\widehat{\theta}) .
$$

Since $\widehat{\theta}$ is consistent for $\theta _ {0}$ (Theorem 10.8) $\widehat{\theta}$ is close to $\theta _ {0}$ for $n$ sufficiently large. This permits us to make a first-order Taylor approximation of the above first-order condition about $\theta=\theta _ {0}$. For simplicity we will ignore the remainder terms. This Taylor expansion leads to the expression

$$
    0=\frac{\partial}{\partial \theta} \bar{\ell} _ {n}(\widehat{\theta}) \simeq \frac{\partial}{\partial \theta} \bar{\ell} _ {n}\left(\theta _ {0}\right)+\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \bar{\ell} _ {n}\left(\theta _ {0}\right)\left(\widehat{\theta}-\theta _ {0}\right)
$$

**Note (addendum).** Mathematical completion: To make the expansion exact on a high-probability event for $\theta \in \Theta \subseteq ℝ^{m}$, assume $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, an open convex ball $U = B(\theta _ {0}, r) \subseteq \Theta$ on which $f(X _ {i} \mid \theta) \gt 0$ and $\theta \mapsto \log f(X _ {i} \mid \theta)$ is $C^{2}$ a.s., and $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ so $ℙ(\widehat{\theta} \in U) \to 1$ (Newey and McFadden (1994, Theorem 3.1), van der Vaart (1998, Theorem 5.41)). On $\lbrace\widehat{\theta} \in U\rbrace$, `Result (10.7 score at an interior maximum)` gives $0 = \nabla _ {\theta}\bar{\ell} _ {n}(\widehat{\theta})$. When $m \gt 1$, the vector-valued map $\nabla _ {\theta}\bar{\ell} _ {n} : U \to ℝ^{m}$ does not in general admit a single mean-value point $\widetilde{\theta} _ {n}$ on the segment between $\theta _ {0}$ and $\widehat{\theta}$; instead, either apply `Theorem A.14` separately to each row $j \in \lbrace1, \dots, m\rbrace$ of $t \mapsto [\nabla _ {\theta}\bar{\ell} _ {n}(\theta _ {0} + t(\widehat{\theta} - \theta _ {0}))] _ {j}$ on $[0, 1]$ to obtain $m$ row-specific segment points $\widetilde{\theta} _ {n,1}, \dots, \widetilde{\theta} _ {n,m}$ forming $\widetilde{ℋ} _ {n}$ with $j$-th row $-\frac{\partial}{\partial \theta'}[\nabla _ {\theta}\bar{\ell} _ {n}] _ {j}(\widetilde{\theta} _ {n,j})$, or apply `Theorem A.20` coordinatewise to obtain the symmetric integral-remainder Hessian $\widetilde{ℋ} _ {n} := \int _ {0}^{1}(-\nabla _ {\theta}^{2}\bar{\ell} _ {n}(\theta _ {0} + t(\widehat{\theta} - \theta _ {0})))\thinspace dt$. On $\lbrace\widehat{\theta} \in U\rbrace \cap \lbrace\det \widetilde{ℋ} _ {n} \ne 0\rbrace$, $0 = \sqrt{n}\nabla _ {\theta}\bar{\ell} _ {n}(\theta _ {0}) - \widetilde{ℋ} _ {n}\sqrt{n}(\widehat{\theta} - \theta _ {0})$ rearranges exactly to $\sqrt{n}(\widehat{\theta} - \theta _ {0}) = \widetilde{ℋ} _ {n}^{-1}(\sqrt{n}\nabla _ {\theta}\bar{\ell} _ {n}(\theta _ {0}))$.

**Note.** The first-order condition and Taylor expansion immediately precede the rearrangement. The source explicitly sets remainder terms aside. Section 10.13 Asymptotic Normality. Source passage: Ch_10/Ch_10.md, lines 811-813; proof lines 797-807; manuscript p. 210.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/ConsistencyAndClassical.lean#L740-L1297)
