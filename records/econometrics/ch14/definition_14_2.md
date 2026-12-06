[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition 14.2

**Depends on:** Definition (14.1 time series and frequency)

**Statement.**
**Definition 14.2** $\left\lbrace Y _ {t}\right\rbrace$ is **strictly stationary** if the joint distribution of $\left(Y _ {t}, \ldots, Y _ {t+\ell}\right)$ is independent of $t$ for all $\ell$.

**Note (addendum).** Mathematical completion: On $(\Omega, ℱ, ℙ)$, a process $(Y _ t) _ {t \in ℤ}$ taking values in $(ℝ^m, ℬ(ℝ^m))$ is strictly stationary iff for every $\ell \in ℕ _ 0$, every $t \in ℤ$, and every Borel set $B \in ℬ(ℝ^{m(\ell+1)})$, $ℙ((Y _ t, \dots, Y _ {t+\ell}) \in B) = ℙ((Y _ 0, \dots, Y _ \ell) \in B)$; by Monotone Class / $\pi\text{-}\lambda$ extension from finite cylinder sets (Bass (2024, Theorem 2.10), Davidson (1994, Section 13.2)), this is equivalent to shift-invariance $ℙ _ Y \circ T^{-1} = ℙ _ Y$ of the law $ℙ _ Y$ of $(Y _ t) _ {t \in ℤ}$ on the canonical sequence space $((ℝ^m)^{ℤ}, ℬ(ℝ^m)^{\otimes ℤ})$ under the left shift $(T y) _ t := y _ {t+1}$. Strict stationarity and covariance stationarity (`Definition 14.1`) neither imply each other without additional hypotheses: (i) if $Y _ t \stackrel{\text{i.i.d.}}{\sim} \mathrm{Cauchy}(0, 1)$, then $(Y _ t) _ {t \in ℤ}$ is strictly stationary (`Theorem 14.1`) yet fails covariance stationarity because $𝔼\vert Y _ t\vert = \infty$ and $𝔼[Y _ t^2] = \infty$ (whereas any strictly stationary process with $𝔼\Vert Y _ 0\Vert^2 \lt \infty$ IS covariance stationary, since $(Y _ t, Y _ {t-k}) \stackrel{d}{=} (Y _ k, Y _ 0)$ forces $𝔼[Y _ t] = 𝔼[Y _ 0]$ and $\mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ {t-k}) = \mathop{\mathrm{cov}}\nolimits(Y _ k, Y _ 0){}$); (ii) conversely, if $(Y _ t) _ {t \in ℤ}$ are mutually independent with $Y _ {2k} \sim \mathrm{N}(0, 1)$ at even times and $Y _ {2k+1} \sim (\chi _ 1^2 - 1)/\sqrt{2}$ at odd times, then $𝔼[Y _ t] = 0$, $\mathop{\mathrm{var}}\nolimits[Y _ t] = 1$, and $\mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ {t-k}) = 0$ for all $k \ne 0$, so $Y _ t$ is covariance stationary, yet $Y _ t$ is NOT strictly stationary because $𝔼[Y _ {2k}^3] = 0 \ne \sqrt{8} = 𝔼[Y _ {2k+1}^3]$.

**Note.** Under bounded variance a strictly stationary process is covariance stationary; throughout the chapter, unmodified 'stationary' refers to strict stationarity. Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 121-121; manuscript p. 448.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
