[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.12 moments of the rescaled error)

**Depends on:** Definition (2.12 rescaled error), Definition 2.2, Theorem 2.4, Theorem 2.3

**Regime.** Population regression with a conditional second moment and rescaling by its conditional standard deviation.

**Delivers.** The rescaled error has conditional mean zero and conditional variance one.

**Statement.**
Thus $u$ has a conditional expectation of zero and a conditional variance of 1.

**Proof.**
We calculate that since $\sigma(X)$ is a function of $X$

$$
    𝔼[u \mid X]=𝔼\left[\left.\frac{e}{\sigma(X)} \right\rvert\thinspace X\right]=\frac{1}{\sigma(X)} 𝔼[e \mid X]=0
$$

and

$$
    \mathop{\mathrm{var}}\nolimits[u \mid X]=𝔼\left[u^{2} \mid X\right]=𝔼\left[\left.\frac{e^{2}}{\sigma^{2}(X)} \right\rvert\thinspace X\right]=\frac{1}{\sigma^{2}(X)} 𝔼\left[e^{2} \mid X\right]=\frac{\sigma^{2}(X)}{\sigma^{2}(X)}=1 .
$$

**Note (addendum).** Mathematical completion (positivity hypothesis and $L^{2}$-integrability proof before invoking `Theorem 2.3`): Both conditional moment identities hold $ℙ$-almost surely and require $𝔼\vert Y\vert \lt \infty$, $𝔼[e^{2}] \lt \infty$, *and* strict conditional variance positivity $\sigma(X) \gt 0$ $ℙ$-almost surely (counterexample: if $Y = X$ so $e \equiv 0$ and $\sigma(X) \equiv 0$, $u = e/\sigma(X)$ is ${0}/0$, and even setting $u := 0$ gives $\mathop{\mathrm{var}}\nolimits[u \mid X] = 0 \ne 1$). Moreover, pulling $\sigma(X)^{-1}$ and $\sigma^{2}(X)^{-1}$ outside $𝔼[\cdot \mid X]$ via the Conditioning Theorem (`Theorem 2.3`) requires *first* proving $u \in L^{1}(ℙ)$ and $u^{2} \in L^{1}(ℙ)$, since $\sigma(X)^{-1}$ can be unbounded near ${0}$! To prove $u \in L^{2}(ℙ) \subset L^{1}(ℙ)$ rigorously: for each integer $n \ge 1$, define the bounded $\sigma(X)$-measurable weight $w _ {n}(X) := (\sigma^{2}(X) + n^{-1})^{-1} \in (0, n]$. Because $w _ {n}(X)e^{2} \le ne^{2} \in L^{1}(ℙ)$, `Theorem 2.3` applies legitimately to $(e^{2}, w _ {n}(X))$ and gives $𝔼[w _ {n}(X)e^{2}] = 𝔼[w _ {n}(X)𝔼[e^{2} \mid X]] = 𝔼[\sigma^{2}(X)/(\sigma^{2}(X) + n^{-1})] \le 1$. Since $\sigma^{2}(X) \gt 0$ $ℙ$-a.s., $0 \le w _ {n}(X)e^{2} \uparrow e^{2}/\sigma^{2}(X) = u^{2}$ and $\sigma^{2}(X)/(\sigma^{2}(X) + n^{-1}) \uparrow 1$ $ℙ$-a.s. as $n \to \infty$, so the Monotone Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.25`) yields $𝔼[u^{2}] = 1 \lt \infty$ and (`Result (Lyapunov's Inequality B.35)`) $𝔼\vert u\vert \le (𝔼[u^{2}])^{1/2} = 1 \lt \infty$. With $u \in L^{1}(ℙ)$ and $u^{2} \in L^{1}(ℙ)$ established, `Theorem 2.3` and `Theorem 2.4` part 1 legitimately give $𝔼[u \mid X] = \sigma(X)^{-1}𝔼[e \mid X] = 0$ $ℙ$-a.s. and $\mathop{\mathrm{var}}\nolimits[u \mid X] = 𝔼[u^{2} \mid X] = \sigma^{2}(X)^{-1}𝔼[e^{2} \mid X] = 1$ $ℙ$-a.s.

**Note.** Section 2.12 calculates both conditional moments just before summarizing them. Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 617-617; proof lines 605-615; manuscript p. 27.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L444-L586). Also: [`result_2_12_moments_rescaled_error_of_memLp_error`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L901-L953), [`result_2_12_moments_rescaled_error_memLp`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L955-L993)
