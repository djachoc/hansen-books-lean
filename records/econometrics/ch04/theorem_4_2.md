[Econometrics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.2

**Depends on:** Assumption 4.1, Assumption 4.2, Assumption 4.3, Result (4.6 conditional error covariance matrix), Result (4.6 covariance under a linear transformation)

**Regime.** i.i.d. linear regression with an invertible sample Gram matrix; inherited: Assumption 4.1 and Assumption 4.2, plus Assumption 4.3 for the homoskedastic case.

**Delivers.** Conditional covariance matrix of OLS under heteroskedasticity and its homoskedastic simplification.

**Statement.**
**Theorem 4.2 Variance of Least Squares Estimator**
In the linear regression model (Assumption 4.2) with i.i.d. sampling (Assumption 4.1)

$$
    𝑽 _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.10)
$$

where $𝑫$ is defined in (4.8). If in addition the error is homoskedastic (Assumption 4.3) then (4.10) simplifies to $𝑽 _ {\widehat{\beta}}=\sigma^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}$.

**Referenced equations:**

$$
    𝑫=\mathop{\mathrm{diag}}\nolimits\left(\sigma _ {1}^{2}, \ldots, \sigma _ {n}^{2}\right)=\left(\begin{array}{cccc}
    \sigma _ {1}^{2} & 0 & \cdots & 0 \cr
    0 & \sigma _ {2}^{2} & \cdots & 0 \cr
    \vdots & \vdots & \ddots & \vdots \cr
    0 & 0 & \cdots & \sigma _ {n}^{2}
    \end{array}\right) . \qquad (4.8)
$$

$$
    𝔼\left[e^{2} \mid X\right]=\sigma^{2}(X)=\sigma^{2} \qquad (4.3)
$$

**Proof.**
In the special case of the linear homoskedastic regression model (4.3), then $𝔼\left[e _ {i}^{2} \mid X _ {i}\right]=\sigma _ {i}^{2}=\sigma^{2}$ and we have the simplification $𝑫=𝑰 _ {n} \sigma^{2}$. In general, however, $𝑫$ need not necessarily take this simplified form.

For any $n \times r$ matrix $𝑨=𝑨(𝑿)$,

$$
    \mathop{\mathrm{var}}\nolimits\left[𝑨^{\prime} 𝒀 \mid 𝑿\right]=\mathop{\mathrm{var}}\nolimits\left[𝑨^{\prime} 𝒆 \mid 𝑿\right]=𝑨^{\prime} 𝑫 𝑨 . \qquad (4.9)
$$

In particular, we can write $\widehat{\beta}=𝑨^{\prime} 𝒀$ where $𝑨=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}$ and thus

$$
    𝑽 _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=𝑨^{\prime} 𝑫 𝑨=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑫 𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} .
$$

It is useful to note that

$$
    𝑿^{\prime} 𝑫 𝑿=\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \sigma _ {i}^{2},
$$

a weighted version of $𝑿^{\prime} 𝑿$.

In the special case of the linear homoskedastic regression model, $𝑫=𝑰 _ {n} \sigma^{2}$, so $𝑿^{\prime} 𝑫 𝑿=𝑿^{\prime} 𝑿 \sigma^{2}$, and the covariance matrix simplifies to $𝑽 _ {\widehat{\beta}}=\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2}$.

**Note (addendum).** Mathematical completion: Exact hypotheses require $n \ge k \ge 1$, `Assumption 4.1`, and `Assumption 4.2` (giving $𝔼[\Vert 𝒆\Vert^{2} \mid 𝑿] = \sum _ {i=1}^{n}\sigma _ {i}^{2} \lt \infty$ a.s.), evaluated on the $\sigma(𝑿)$-measurable full-rank event $ℰ _ {n} = \lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ (implicitly $ℙ(ℰ _ {n}) = 1$; if $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$, $(𝑿'𝑿)^{-1}$ is undefined). On $ℰ _ {n}$, $𝑨(𝑿) = 𝑿(𝑿'𝑿)^{-1}$ is $\sigma(𝑿)$-measurable and finite, so `Result (4.6 covariance under a linear transformation)` yields (4.10); by item 1 of `Theorem A.4`, $𝑽 _ {\widehat{\beta}} \ge 𝟎$ a.s., and $𝑽 _ {\widehat{\beta}} \gt 𝟎$ whenever $\mathop{\mathrm{rank}}\nolimits(𝑫^{1/2}𝑿) = k$ (in particular whenever $\min _ {1 \le i \le n}\sigma _ {i}^{2} \gt 0$ on $ℰ _ {n}$). Note that in a mere population linear projection ($𝔼[X e] = 𝟎$ without $𝔼[e \mid X] = 0$), $\sigma _ {i}^{2} = 𝔼[e _ {i}^{2} \mid X _ {i}]$ must be replaced in $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]$ by $\mathop{\mathrm{var}}\nolimits[e _ {i} \mid X _ {i}] = \sigma _ {i}^{2} - (𝔼[e _ {i} \mid X _ {i}])^{2}$, while the conditional MSE matrix $𝔼[(\widehat{\beta} - \beta)(\widehat{\beta} - \beta)' \mid 𝑿]$ acquires the extra conditional bias outer product $(𝑿'𝑿)^{-1}𝑿'𝔼[𝒆 \mid 𝑿]𝔼[𝒆 \mid 𝑿]'𝑿(𝑿'𝑿)^{-1}$.

**Note.** Section 4.6 evaluates the covariance of a linear transformation at the OLS coefficient matrix. The displayed transformation rule is also recorded individually. Section 4.6 Variance of Least Squares Estimator. Source passage: Ch_04/Ch_04.md, lines 286-293; proof lines 262-284; manuscript p. 103.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L879-L995). Also: [`theorem_4_2`](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L840-L877)
