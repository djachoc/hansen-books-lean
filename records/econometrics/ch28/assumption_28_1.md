[Econometrics: records](../README.md) / [`ch28`](README.md)

### Assumption 28.1

**Depends on:** Definition (28.13 prediction risk optimal model and asymptotic optimality)

**Statement.**
**Assumption 28.1**

1. The observations $\left(Y _ {i}, X _ {𝒊}\right), i=1, \ldots, n$, are independent and identically distributed.
2. $𝔼[e \mid X]=0$.
3. $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$.
4. $𝔼\left[\vert e\vert^{4 r} \mid X\right] \leq B\lt\infty$ for some $r\gt1$.
5. $R _ {n}^{\text {opt }} \rightarrow \infty$ as $n \rightarrow \infty$.
6. The estimated models are nested.

**Referenced equations:**

$$
    R _ {n}(K)=𝔼\left[(\widehat{𝒎}-𝒎)^{\prime}(\widehat{𝒎}-𝒎) \mid 𝑿\right] \qquad (28.17)
$$

**Note (addendum).** Mathematical completion: Under random i.i.d. regressors (part 1 of `Assumption 28.1`), $R _ {n}^{\mathrm{opt}} = \min _ {K \in 𝒦 _ {n}}(𝒎^{\prime}𝑴 _ {K}𝒎 + \sigma^{2}K)$ is a $\sigma(𝑿)$-measurable *random variable*, so part 5 must be read as $R _ {n}^{\mathrm{opt}} \xrightarrow{p} \infty$ (or $R _ {n}^{\mathrm{opt}} \to \infty$ $ℙ$-a.s.), alongside $\sigma^{2} \gt 0$, $𝔼[m(X _ {i})^{2}] \lt \infty$, and $ℙ[\mathop{\mathrm{rank}}\nolimits(𝑿 _ {\overline{K} _ {n}}) = \overline{K} _ {n}] = 1$ on $𝒦 _ {n} = \lbrace1, \dots, \overline{K} _ {n}\rbrace$ ($\overline{K} _ {n} \le n$). Note a minor slip in the text's commentary after `Assumption 28.1`: if $m _ {i} = \sum _ {j=1}^{K _ {0}}X _ {ji}\beta _ {j}$ holds for a finite $K _ {0}$, then for $K \ge K _ {0}$ we have $𝑴 _ {K}𝒎 = 0$ so $R _ {n}(K) = \sigma^{2}K$ (increasing linearly in $K$, not equal to $R _ {n}(K _ {0}) = \sigma^{2}K _ {0}$), and part 5 fails because $R _ {n}^{\mathrm{opt}} \le R _ {n}(K _ {0}) = \sigma^{2}K _ {0} \lt \infty$ remains bounded in $n$. For arbitrary non-nested model collections $ℳ _ {n}$, Li (1987, Theorem 2.1) replaces parts 5 and 6 with the single summability condition $\sum _ {m \in ℳ _ {n}}R _ {n}(m)^{-r} \xrightarrow{p} 0$ (which itself forces $\min _ {m \in ℳ _ {n}}R _ {n}(m) \xrightarrow{p} \infty$).

**Note.** Regularity conditions of Li (1987) for asymptotic optimality of Mallows model selection, including conditional homoskedasticity, bounded ${4}r$-th conditional error moments ($r\gt1$), diverging optimal risk $R _ n^{\mathrm{opt}}\to\infty$ (ruling out any finite-dimensional exact specification), and nested candidate models. Section 28.13 Asymptotic Selection Optimality. Source passage: Ch_28/Ch_28.md, lines 673-680; manuscript p. 886.

**Note (references).** (1) Li, Ker-Chau (1987): “Asymptotic optimality for $C _ p$, $C _ L$, cross-validation and generalized cross-validation: Discrete Index Set,” *Annals of Statistics*, 15, 958-975. · [DOI 10.1214/aos/1176350486](https://doi.org/10.1214/aos/1176350486)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/Criteria.lean#L46-L68)
