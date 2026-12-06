[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.29

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Definition (14.16 deterministic component and non-deterministic process), Definition (14.29 AR(p) linear projection form), Definition (14.30 least squares estimator of AR(p) model), Theorem 14.5, Theorem 14.9, Theorem 14.28

**Regime.** strictly stationary, ergodic, non-deterministic scalar Y_t with E[Y_t^2] < infty; arbitrary lag order p

**Delivers.** consistency alpha_hat ->\_p alpha and sigma_hat^2 ->\_p sigma^2 as n -> infty

**Statement.**
**Theorem 14.29** If $Y _ {t}$ is strictly stationary, ergodic, not purely deterministic, and $𝔼\left[Y _ {t}^{2}\right]\lt\infty$, then for any $p, \widehat{\alpha} \xrightarrow[p]{ } \alpha$ and $\widehat{\sigma}^{2} \xrightarrow[p]{ } \sigma^{2}$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    Y _ {t}=X _ {t}^{\prime} \alpha+e _ {t} \qquad (14.45)
$$

$$
    \alpha=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1}\left(𝔼\left[X _ {t} Y _ {t}\right]\right) . \qquad (14.46)
$$

**Proof.**
If $Y _ {t}$ is strictly stationary and ergodic then so are $X _ {t} X _ {t}^{\prime}$ and $X _ {t} Y _ {t}$. They have finite means if $𝔼\left[Y _ {t}^{2}\right]\lt\infty$. Under these assumptions the Ergodic Theorem implies that

$$
    \frac{1}{n} \sum _ {t=1}^{n} X _ {t} Y _ {t} \underset{p}{\longrightarrow} 𝔼\left[X _ {t} Y _ {t}\right] \qquad (14.47)
$$

and

$$
    \frac{1}{n} \sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X _ {t} X _ {t}^{\prime}\right]=𝑸 .
$$

Theorem 14.28 shows that $𝑸\gt0$. Combined with the continuous mapping theorem we see that

$$
    \widehat{\alpha}=\left(\frac{1}{n} \sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {t=1}^{n} X _ {t} Y _ {t}\right) \xrightarrow[p]{ }\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {t} Y _ {t}\right]=\alpha .
$$

It is straightforward to show that $\widehat{\sigma}^{2}$ is consistent as well.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.29): Note first that $\sigma _ {\mathrm{Wold}}^2 \gt 0$ ("not purely deterministic") is guaranteed by `Theorem 14.27` to make $𝑸 = 𝔼[X _ t X _ t'] \gt 0$ invertible. Complete the two steps omitted at the end of the printed proof on p. 505: (1) *Boundary index adjustment* $t = p, \dots, n$ *vs* $t = 1, \dots, n$: By `Theorem 14.5`, $W _ t := X _ t X _ t'$ and $U _ t := X _ t Y _ t$ are strictly stationary and ergodic with $𝔼\Vert W _ t\Vert _ F \le 1 + 2p(𝔼[Y _ 0^2])^{1/2} + p^2𝔼[Y _ 0^2] \lt \infty$ and $𝔼\Vert U _ t\Vert \lt \infty$. Applying the Ergodic Theorem (`Theorem 14.9`) to $\frac{1}{n - p + 1}\sum _ {t=p}^n W _ t$ (shifted by $p - 1$ steps, which has the identical law as $\frac{1}{N}\sum _ {s=1}^N W _ s$ for $N = n - p + 1 \to \infty$) and multiplying by $\frac{n - p + 1}{n} \to 1$ yields $\widehat{𝑸} := \frac{1}{n}\sum _ {t=p}^n X _ t X _ t' \xrightarrow{p} 𝑸 \gt 0$ and $\frac{1}{n}\sum _ {t=p}^n X _ t Y _ t \xrightarrow{p} 𝔼[X _ t Y _ t] = 𝑸\alpha$. Since $\det : ℝ^{(p+1)\times(p+1)} \to ℝ$ is continuous and $\det(𝑸) \gt 0$, $ℙ(\widehat{𝑸} \text{ is invertible}) \ge ℙ(\det(\widehat{𝑸}) \gt \frac{1}{2}\det(𝑸)) \to 1$, and the Continuous Mapping Theorem (`Theorem 6.6`) on $\mathop{\mathrm{GL}}\nolimits _ {p+1}(ℝ)$ gives $\widehat{\alpha} = \widehat{𝑸}^{-1}\big(\frac{1}{n}\sum _ {t=p}^n X _ t Y _ t\big) \xrightarrow{p} 𝑸^{-1}𝑸\alpha = \alpha$. (2) *Complete proof of* $\widehat{\sigma}^2 \xrightarrow{p} \sigma^2$: Write $\widehat{e} _ t = Y _ t - X _ t'\widehat{\alpha} = e _ t - X _ t'(\widehat{\alpha} - \alpha)$. Squaring and averaging over $t = p, \dots, n$ gives the exact algebraic expansion $\widehat{\sigma}^2 = \frac{1}{n}\sum _ {t=p}^n \widehat{e} _ t^2 = \frac{1}{n}\sum _ {t=p}^n e _ t^2 - 2(\widehat{\alpha} - \alpha)'\big(\frac{1}{n}\sum _ {t=p}^n X _ t e _ t\big) + (\widehat{\alpha} - \alpha)'\widehat{𝑸}(\widehat{\alpha} - \alpha)$. By `Theorem 14.28` and `Theorem 14.5`, $(e _ t^2) _ {t \in ℤ}$ and $(X _ t e _ t) _ {t \in ℤ}$ are strictly stationary and ergodic with $𝔼[e _ t^2] = \sigma^2 \lt \infty$ and $𝔼\Vert X _ t e _ t\Vert \le (𝔼\Vert X _ t\Vert^2)^{1/2}(𝔼[e _ t^2])^{1/2} \lt \infty$ ($𝔼[X _ t e _ t] = 0$), so `Theorem 14.9` gives $\frac{1}{n}\sum _ {t=p}^n e _ t^2 \xrightarrow{p} \sigma^2$ and $\frac{1}{n}\sum _ {t=p}^n X _ t e _ t \xrightarrow{p} 0$. Since $\widehat{\alpha} - \alpha \xrightarrow{p} 0$ and $\widehat{𝑸} \xrightarrow{p} 𝑸$, Slutsky's theorem / `Theorem 6.6` yields $\widehat{\sigma}^2 \xrightarrow{p} \sigma^2 - 0 + 0 = \sigma^2$.

**Note.** Derived immediately preceding the theorem box via Theorem 14.5, the Ergodic Theorem (Theorem 14.9), Theorem 14.28, and the continuous mapping theorem. Section 14.30 Estimation of Autoregressive Models. Source passage: Ch_14/Ch_14.md, lines 1408-1408; proof lines 1388-1406; manuscript p. 480.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/ARConsistency.lean#L42-L181)
