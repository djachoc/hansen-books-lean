[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition (13.12 one-sided likelihood ratio test)

**Depends on:** Definition (13.12 two-sided likelihood ratio test)

**Statement.**
The test against one-sided alternatives is a bit less intuitive, combining a comparison of the log-likelihoods with an inequality check on the coefficient estimates. Let $\widehat{\theta} _ {+}$ be the maximizer of $\ell _ {n}(\theta)$ over $\theta \geq \theta _ {0}$. In general

$$
    \widehat{\theta} _ {+}= \begin{cases}\widehat{\theta} & \text { if } \widehat{\theta}\gt\theta _ {0} \cr \theta _ {0} & \text { if } \widehat{\theta} \leq \theta _ {0} .\end{cases}
$$

The maximized log likelihood is defined similarly, so the likelihood ratio statistic is

$$
    \begin{aligned}
    \mathrm{LR} _ {n}^{+} & =2\left(\ell _ {n}\left(\widehat{\theta} _ {+}\right)-\ell _ {n}\left(\theta _ {0}\right)\right) \cr
    & =\left\lbrace\begin{array}{cc}
    2\left(\ell _ {n}(\widehat{\theta})-\ell _ {n}\left(\theta _ {0}\right)\right) & \text { if } \widehat{\theta}\gt\theta _ {0} \cr
    0 & \text { if } \widehat{\theta} \leq \theta _ {0}
    \end{array}\right. \cr
    & =\mathrm{LR} _ {n} \mathbb{1}\left\lbrace\widehat{\theta}\gt\theta _ {0}\right\rbrace .
    \end{aligned}
$$

The test rejects if $\mathrm{LR} _ {n}^{\ast}\gt c$, thus if $\mathrm{LR} _ {n}\gt c$ and $\widehat{\theta}\gt\theta _ {0}$.

**Note (printed slip).** The decision rule prints LRₙ* after defining LRₙ⁺. The rule uses the one-sided statistic LRₙ⁺.

**Note (addendum).** Mathematical completion: Three mathematical conditions are omitted here: (1) *Quasiconcavity / unimodality for* $\widehat{\theta} _ {+}$: For a scalar parameter $\theta \in \Theta \subseteq ℝ$, the piecewise identity $\widehat{\theta} _ {+} := \mathop{\mathrm{argmax}}\nolimits _ {\theta \ge \theta _ {0}} \ell _ {n}(\theta) = \max\lbrace\widehat{\theta}, \theta _ {0}\rbrace$ (and hence $\mathrm{LR} _ {n}^{+} = \mathrm{LR} _ {n}\mathbb{1}\lbrace\widehat{\theta} \gt \theta _ {0}\rbrace$) requires $\ell _ {n}$ to be **quasiconcave** (unimodal) on $\Theta$, so $\widehat{\theta} \le \theta _ {0}$ implies $\ell _ {n}$ is nonincreasing on $[\theta _ {0}, \infty) \cap \Theta$. Without unimodality it fails: if $\theta _ {0} = 0$ and a bimodal log-likelihood satisfies $\ell _ {n}(-2) = 10$ (so $\widehat{\theta} = -2 \le 0$), $\ell _ {n}(0) = 0$, and $\ell _ {n}(2) = 9$, then $\sup _ {\theta \ge 0} \ell _ {n}(\theta) \ge 9 \gt \ell _ {n}(0)$, so $2(\sup _ {\theta \ge 0} \ell _ {n}(\theta) - \ell _ {n}(0)) \ge 18 \ne 0 = \mathrm{LR} _ {n}\mathbb{1}\lbrace\widehat{\theta} \gt 0\rbrace$. (2) *Nonnegative threshold* $c \ge 0$: Equivalence of $\lbrace\mathrm{LR} _ {n}^{+} \gt c\rbrace$ with $\lbrace\mathrm{LR} _ {n} \gt c \text{ and } \widehat{\theta} \gt \theta _ {0}\rbrace$ requires $c \ge 0$ (if $c \lt 0$, $\mathrm{LR} _ {n}^{+} = 0 \gt c$ would reject when $\widehat{\theta} \le \theta _ {0}$). (3) *Chi-bar-squared asymptotic null distribution* (Chernoff (1954, Theorem 1); van der Vaart (1998, Example 16.9)): Under regular scalar MLE conditions (`Theorem 13.6` with $m = 1$) at $\theta = \theta _ {0}$, $\mathrm{LR} _ {n}^{+} = (\max\lbrace T, 0\rbrace)^{2} + o _ {p}(1) \xrightarrow{d} (\max\lbrace Z, 0\rbrace)^{2} \sim \frac{1}{2}\delta _ {0} + \frac{1}{2}\chi _ {1}^{2}$ ($Z \sim \mathrm{N}(0, 1){}$), so for $\alpha \in (0, 1/2)$ solving $ℙ[(\max\lbrace Z, 0\rbrace)^{2} \gt c] = 1 - \Phi(\sqrt{c}) = \alpha$ gives the asymptotic $\text{size-}\alpha$ critical value $c = Z _ {1-\alpha}^{2} = q _ {1-2\alpha}(\chi _ {1}^{2})$ rather than $q _ {1-\alpha}(\chi _ {1}^{2})$.

**Note.** Section 13.12 Likelihood Ratio Test Against Composite Alternatives. Source passage: Ch_13/Ch_13.md, lines 508-527; manuscript p. 288.

**Note (references).** (1) Chernoff, Herman (1954): “On the distribution of the likelihood ratio,” *The Annals of Mathematical Statistics*, 25, 573-578. · [DOI 10.1214/aoms/1177728725](https://doi.org/10.1214/aoms/1177728725) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
