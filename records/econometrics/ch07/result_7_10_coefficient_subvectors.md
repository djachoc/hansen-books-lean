[Econometrics: records](../README.md) / [`ch07`](README.md)

### Result (7.10 coefficient subvectors)

**Depends on:** Theorem 7.9

**Regime.** i.i.d., finite fourth moments and linear selection of coefficient coordinates. Inherited: Assumptions 7.2 and 7.3.

**Delivers.** A Gaussian limit with covariance equal to the corresponding diagonal block.

**Statement.**

$$
    \sqrt{n}\left(\widehat{\beta} _ {1}-\beta _ {1}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {11}\right) .
$$

That is, subsets of $\widehat{\beta}$ are approximately normal with variances given by the conformable subcomponents of $𝑽$.

**Referenced equations:**

$$
    \begin{aligned}
    & 𝑽 _ {11}=𝑸 _ {11 \cdot 2}^{-1}\left(\Omega _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {21}-\Omega _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}+𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {22} 𝑸 _ {22}^{-1} 𝑸 _ {21}\right) 𝑸 _ {11 \cdot 2}^{-1}  \qquad (7.14)
    \end{aligned}
$$

$$
    \sqrt{n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right) \qquad (7.25)
$$

**Proof.**
In many cases the function $r(\beta)$ is linear:

$$
    r(\beta)=𝑹^{\prime} \beta
$$

for some $k \times q$ matrix $𝑹$. In particular if $𝑹$ is a "selector matrix"

$$
    𝑹=\binom{𝑰}{0}
$$

then we can partition $\beta=\left(\beta _ {1}^{\prime}, \beta _ {2}^{\prime}\right)^{\prime}$ so that $𝑹^{\prime} \beta=\beta _ {1}$. Then

$$
    𝑽 _ {\boldsymbol{\theta}}=\left(\begin{array}{ll}
    𝑰 & 0
    \end{array}\right) 𝑽 _ {\beta}\binom{𝑰}{0}=𝑽 _ {11},
$$

the upper-left sub-matrix of $𝑽 _ {11}$ given in (7.14). In this case (7.25) states that

$$
    \sqrt{n}\left(\widehat{\beta} _ {1}-\beta _ {1}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {11}\right) .
$$

**Note (printed slip).** After the display V_θ = V₁₁ the text describes it as 'the upper-left sub-matrix of V₁₁ given in (7.14)'. Read 'the upper-left sub-matrix of V_β': V₁₁, given in (7.14), is the upper-left block of V_β in (7.13).

**Note (addendum).** Mathematical completion: Partition $\beta = (\beta _ {1}', \beta _ {2}')' \in ℝ^{k _ {1}+k _ {2}}$ ($1 \le k _ {1} \le k$, $k _ {2} = k - k _ {1} \ge 0$). The linear projection $r(b) = 𝑹'b = b _ {1}$ with $𝑹 = \bigl[\substack{𝑰 _ {k _ {1}}\cr 0 _ {k _ {2} \times k _ {1}}}\bigr] \in ℝ^{k \times k _ {1}}$ is $C^{\infty}$ on $ℝ^{k}$ with constant derivative $\frac{\partial}{\partial\beta}r(\beta)' = 𝑹$ satisfying $𝑹'𝑹 = 𝑰 _ {k _ {1}}$, so $\mathop{\mathrm{rank}}\nolimits(𝑹) = k _ {1}$ and `Assumption 7.3` holds globally; `Theorem 7.9` (or `Theorem 6.7` and `Theorem 5.2` applied directly to `Theorem 7.3`) yields $\sqrt{n}(\widehat{\beta} _ {1} - \beta _ {1}) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {11})$ with $𝑽 _ {11}$ given by (7.14) (and similarly for any subset $S \subseteq \lbrace1, \dots, k\rbrace$ of $\vert S\vert = q$ distinct coordinates via its $k \times q$ coordinate-selector matrix $𝑹 _ {S}$ satisfying $𝑹 _ {S}'𝑹 _ {S} = 𝑰 _ {q}$).

**Note.** The preceding selector-matrix calculation evaluates the covariance from the delta method. Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 675-679; proof lines 653-677; manuscript p. 176.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L296-L334)
