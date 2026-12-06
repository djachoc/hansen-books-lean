[Econometrics: records](../README.md) / [`ch07`](README.md)

### Result (7.19 one-sided and two-sided coverage errors)

**Depends on:** Theorem 7.15, Definition (7.13 conventional asymptotic confidence interval)

**Regime.** i.i.d. with the common Edgeworth expansion and polynomial parity stated in Theorem 7.15. Inherited: Theorem 7.15.

**Delivers.** Coverage error of order n⁻¹ᐟ² for a one-sided interval and n⁻¹ for the symmetric two-sided interval.

**Statement.**
Consider a one-sided confidence interval $\widehat{C}=\left[\widehat{\theta}-z _ {1-\alpha} s(\widehat{\theta}), \infty\right)$ where $z _ {1-\alpha}$ is the $1-\alpha^{th}$ quantile of $Z \sim \mathrm{\nobreakspace N}(0,1)$, thus $\Phi\left(z _ {1-\alpha}\right)-1-\alpha$.

This means that the actual coverage is within $O\left(n^{-1 / 2}\right)$ of the desired $1-\alpha$ level.

Now consider a two-sided interval $\widehat{C}=\left[\widehat{\theta}-z _ {1-\alpha / 2} s(\widehat{\theta}), \widehat{\theta}+z _ {1-\alpha / 2} s(\widehat{\theta})\right]$.

This means that the actual coverage is within $O\left(n^{-1}\right)$ of the desired $1-\alpha$ level. The accuracy is better than the one-sided interval because the $O\left(n^{-1 / 2}\right)$ term in the Edgeworth expansion has offsetting effects in the two tails of the distribution.

**Proof.**
Then

$$
    \begin{aligned}
    ℙ[\theta \in \widehat{C}] & =ℙ\left[T(\theta) \leq z _ {1-\alpha}\right] \cr
    & =\Phi\left(z _ {1-\alpha}\right)+n^{-1 / 2} p _ {1}\left(z _ {1-\alpha}\right) \phi\left(z _ {1-\alpha}\right)+O\left(n^{-1}\right) \cr
    & =1-\alpha+O\left(n^{-1 / 2}\right) .
    \end{aligned}
$$

It has coverage

$$
    \begin{aligned}
    ℙ[\theta \in \widehat{C}] & =ℙ\left[\vert T(\theta)\vert \leq z _ {1-\alpha / 2}\right] \cr
    & =2 \Phi\left(z _ {1-\alpha / 2}\right)-1+n^{-1} 2 p _ {2}\left(z _ {1-\alpha / 2}\right) \phi\left(z _ {1-\alpha / 2}\right)+o\left(n^{-1}\right) \cr
    & =1-\alpha+O\left(n^{-1}\right) .
    \end{aligned}
$$

**Note (printed slip).** The text prints 'thus Φ(z₁₋α) − 1 − α'. The first minus sign should be an equals sign: Φ(z₁₋α) = 1 − α, by the definition of the 1 − α quantile of the standard normal distribution.

**Note (addendum).** Mathematical completion: Assume $\alpha \in (0, 1)$ and the hypotheses of `Theorem 7.15`. On $G _ {n} := \lbrace s(\widehat{\theta}) \gt 0\rbrace$ (where $ℙ(G _ {n}^{c}) = O(n^{-2}) = o(n^{-1}){}$), one-sided membership $\theta \in [\widehat{\theta} - z _ {1-\alpha}s(\widehat{\theta}), \infty)$ is equivalent to $T(\theta) \le z _ {1-\alpha}$, giving $1 - \alpha + n^{-1/2}p _ {1}(z _ {1-\alpha})\phi(z _ {1-\alpha}) + O(n^{-1}) = 1 - \alpha + O(n^{-1/2})$. For the symmetric two-sided interval with $z := z _ {1-\alpha/2} \gt 0$, on $G _ {n}$ we have $\lbrace\theta \in \widehat{C}\rbrace = \lbrace-z \le T(\theta) \le z\rbrace$, so $ℙ[\theta \in \widehat{C}] = G _ {n}(z) - G _ {n}(-z) + ℙ[T(\theta) = -z] + o(n^{-1})$ where $G _ {n}(x) := ℙ[T(\theta) \le x]$. Crucially, *uniformity* in $x$ of `Theorem 7.15`'s expansion $F _ {\mathrm{Edge},n}(x) := \Phi(x) + n^{-1/2}p _ {1}(x)\phi(x) + n^{-1}p _ {2}(x)\phi(x)$ justifies dropping the atom $ℙ[T(\theta) = -z]$: for every ${\eta \gt 0}$, $0 \le ℙ[T(\theta) = -z] \le G _ {n}(-z) - G _ {n}(-z - \eta) \le \vert F _ {\mathrm{Edge},n}(-z) - F _ {\mathrm{Edge},n}(-z - \eta)\vert + o(n^{-1})$, and sending ${\eta \downarrow 0}$ by continuity of $F _ {\mathrm{Edge},n}$ proves $ℙ[T(\theta) = -z] = o(n^{-1})$. Using $\Phi(z) - \Phi(-z) = 1 - \alpha$, evenness $p _ {1}(-z)\phi(-z) = p _ {1}(z)\phi(z)$ (exact $O(n^{-1/2})$ cancellation), and oddness $-p _ {2}(-z)\phi(-z) = p _ {2}(z)\phi(z)$ yields $1 - \alpha + 2n^{-1}p _ {2}(z _ {1-\alpha/2})\phi(z _ {1-\alpha/2}) + o(n^{-1}) = 1 - \alpha + O(n^{-1})$.

**Note.** Section 7.19 evaluates the expansion at one normal quantile and then subtracts the tails at symmetric quantiles. Section 7.19 Edgeworth Expansion. Source passage: Ch_07/Ch_07.md, lines 1227-1227, 1238-1238, 1240-1240, 1251-1251; proof lines 1228-1236, 1241-1249; manuscript p. 187.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L2523-L2941)
