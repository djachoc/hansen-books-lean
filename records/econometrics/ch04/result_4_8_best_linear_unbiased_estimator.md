[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.8 best linear unbiased estimator)

**Depends on:** Definition (4.8 linear estimator), Definition (4.8 homoskedastic vector regression), Result (4.6 covariance under a linear transformation)

**Regime.** Homoskedastic linear regression, a full-rank regressor matrix, and estimators linear in the response and unbiased for all coefficient values.

**Delivers.** OLS attains the smallest conditional covariance among linear unbiased estimators.

**Statement.**
This restriction simplifies variance calculations, but greatly limits the class of estimators.This classical version of the Theorem gave rise to the description of OLS as the **best linear unbiased estimator (BLUE)**. However, Theorem 4.4 as stated above shows that OLS is the **best unbiased estimator (BUE)**.

**Referenced equations:**

$$
    \mathop{\mathrm{var}}\nolimits\left[𝑨^{\prime} 𝒀 \mid 𝑿\right]=\mathop{\mathrm{var}}\nolimits\left[𝑨^{\prime} 𝒆 \mid 𝑿\right]=𝑨^{\prime} 𝑫 𝑨 . \qquad (4.9)
$$

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] & =𝑰 _ {n} \sigma^{2} . \qquad (4.13)
    \end{aligned}
$$

**Proof.**
The derivation of the Gauss-Markov Theorem under the restriction to linear estimators is straightforward, so we now provide this demonstration. For $\widetilde{\beta}=𝑨^{\prime} 𝒀$ we have

$$
    𝔼[\widetilde{\beta} \mid 𝑿]=𝑨^{\prime} 𝔼[𝒀 \mid 𝑿]=𝑨^{\prime} 𝑿 \beta,
$$

the second equality because $𝔼[𝒀 \mid 𝑿]=𝑿 \beta$. Then $\widetilde{\beta}$ is unbiased for all $\beta$ if (and only if) $𝑨^{\prime} 𝑿=𝑰 _ {k}$. Furthermore, we saw in (4.9) that

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿]=\mathop{\mathrm{var}}\nolimits\left[𝑨^{\prime} 𝒀 \mid 𝑿\right]=𝑨^{\prime} 𝑫 𝑨=𝑨^{\prime} 𝑨 \sigma^{2}
$$

the last equality using the homoskedasticity assumption (4.13).
To establish the Theorem we need to show that for any such matrix $𝑨$,

$$
    𝑨^{\prime} 𝑨 \geq\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.14)
$$

Set $𝑪=𝑨-𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}$. Note that $𝑿^{\prime} 𝑪=0$. We calculate that

$$
    \begin{aligned}
    𝑨^{\prime} 𝑨-\left(𝑿^{\prime} 𝑿\right)^{-1} & =\left(𝑪+𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}\right)^{\prime}\left(𝑪+𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}\right)-\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =𝑪^{\prime} 𝑪+𝑪^{\prime} 𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}+\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑪 \cr
    & +\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿\left(𝑿^{\prime} 𝑿\right)^{-1}-\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =𝑪^{\prime} 𝑪 \geq 0 .
    \end{aligned}
$$

The final inequality states that the matrix $𝑪^{\prime} 𝑪$ is positive semi-definite which is a property of quadratic forms (see Appendix A.10).
We have shown (4.14) as required.

**Note (addendum).** Mathematical completion: Exact hypotheses require $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, $𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s., and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ a.s. with $0 \le \sigma^{2} \lt \infty$ (compare the scalar $k = 1, 𝑿 = 𝟏 _ {n}$ case in `hansen_2022_probabilitystatistics :: Theorem 6.6`). Unlike `Theorem 4.4`, within the **linear** class $\widetilde{\beta} = 𝑨(𝑿)'𝒀$, unbiasedness $𝑨'𝑿\beta = \beta$ for all $\beta \in ℝ^{k}$ depends solely on $\beta \in ℝ^{k}$ varying over a spanning set of $ℝ^{k}$ (even at a single fixed error distribution!), yielding $𝑨'𝑿 = 𝑰 _ {k}$ and $𝑿'𝑪 = (𝑨'𝑿)' - 𝑰 _ {k} = 𝟎$ for $𝑪 = 𝑨 - 𝑿(𝑿'𝑿)^{-1}$. Moreover, for any $v \in ℝ^{k}$, $v'(\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] - \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿])v = \sigma^{2}\Vert 𝑪v\Vert^{2} \ge 0$, so when $\sigma^{2} \gt 0$, OLS is the **strictly unique** BLUE ($\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] = \sigma^{2}(𝑿'𝑿)^{-1} \iff 𝑪 = 𝟎 \iff 𝑨 = 𝑿(𝑿'𝑿)^{-1}$). Note again that if only population linear projection $𝔼[X e] = 𝟎$ holds rather than linear CEF $𝔼[𝒆 \mid 𝑿] = 𝟎$, neither OLS nor $𝑨'𝒀$ is conditionally unbiased given $𝑿$.

**Note.** Section 4.8 proves the linear-estimator case by expressing the covariance difference as a positive semidefinite quadratic form. Its BUE statement refers to the general Theorem 4.4. Section 4.8 Gauss-Markov Theorem. Source passage: Ch_04/Ch_04.md, lines 378-378; proof lines 380-411; manuscript p. 105.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L6013-L6096). Also: [`result_4_8_best_linear_unbiased_estimator_unbiased_iff`](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L6098-L6131)
