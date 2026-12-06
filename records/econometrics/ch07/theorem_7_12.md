[Econometrics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.12

**Depends on:** Assumption 7.2, Assumption 7.3, Assumption 7.4, Definition (7.13 conventional asymptotic confidence interval), Theorem 7.11, Result (7.12 distribution of the absolute standard normal)

**Regime.** i.i.d., finite fourth moments, positive definite regressor moment matrix, smooth full-rank transformation and positive definite transformed variance. Inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** Pointwise limiting coverage of 1−α for the normal-quantile confidence interval.

**Statement.**
**Theorem 7.12** Under Assumptions 7.2, 7.3 and 7.4, for $\widehat{C}$ defined in (7.35) with $c=\Phi^{-1}(1-\alpha / 2), ℙ[\theta \in \widehat{C}] \rightarrow 1-\alpha$. For $c=1.96, ℙ[\theta \in \widehat{C}] \rightarrow 0.95$.

**Referenced equations:**

$$
    \widehat{C}=[\widehat{\theta}-c \times s(\widehat{\theta}), \quad \widehat{\theta}+c \times s(\widehat{\theta})] \qquad (7.35)
$$

**Proof.**
The coverage probability of this confidence interval is

$$
    ℙ[\theta \in \widehat{C}]=ℙ[\vert T(\theta)\vert \leq c] \rightarrow ℙ[\vert Z\vert \leq c]=1-\alpha
$$

where the limit is taken as $n \rightarrow \infty$, and holds because $T(\theta)$ is asymptotically $\vert Z\vert$ by Theorem 7.11.

**Note (printed slip).** The sentence justifying the coverage limit says that it holds 'because T(θ) is asymptotically &#124;Z&#124; by Theorem 7.11'. Read '&#124;T(θ)&#124; is asymptotically &#124;Z&#124;': Theorem 7.11 states that T(θ) converges in distribution to Z ~ N(0,1) and &#124;T(θ)&#124; to &#124;Z&#124;.

**Note (addendum).** Mathematical completion: Assume $q = 1$, $\alpha \in (0, 1)$ (so $c = \Phi^{-1}(1 - \alpha/2) \gt 0$), and `Assumptions 7.2`, `7.3`, and `7.4`. By `Theorem 7.10` and `Assumption 7.4`, $\widehat{V} _ {\theta} \xrightarrow{p} V _ {\theta} \gt 0$, so $A _ {n} := \lbrace s(\widehat{\theta}) \gt 0\rbrace = \lbrace\widehat{V} _ {\theta} \gt 0\rbrace$ satisfies $ℙ(A _ {n}^{c}) \to 0$. On $A _ {n}$, $\lbrace\theta \in \widehat{C}\rbrace = \lbrace\vert T(\theta)\vert \le c\rbrace$, giving $\vert ℙ[\theta \in \widehat{C}] - ℙ[\vert T(\theta)\vert \le c]\vert \le ℙ(A _ {n}^{c}) \to 0$. By `Theorem 7.11`, $\vert T(\theta)\vert \xrightarrow{d} \vert Z\vert$ ($Z \sim \mathrm{N}(0, 1){}$), and because the CDF $F _ {\vert Z\vert}(u) = (2\Phi(u) - 1)\mathbb{1}\lbrace u \ge 0\rbrace$ (`Result (7.12 distribution of the absolute standard normal)`) is continuous at $u = c \gt 0$, `Definition 6.2` yields $ℙ[\vert T(\theta)\vert \le c] \to F _ {\vert Z\vert}(c) = 2\Phi(\Phi^{-1}(1 - \alpha/2)) - 1 = 1 - \alpha$. At the rounded constant $c = 1.96$, $ℙ[\theta \in \widehat{C}] \to 2\Phi(1.96) - 1 \approx 0.950004$ (the exact ${0.95}$ critical value being $\Phi^{-1}(0.975) \approx 1.959964$).

**Note.** Section 7.13 rewrites coverage as the probability of an absolute t-ratio event and passes to its limiting distribution. Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 980-980; proof lines 959-965; manuscript p. 181.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L797-L906)
