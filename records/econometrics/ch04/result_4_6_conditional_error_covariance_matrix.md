[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.6 conditional error covariance matrix)

**Depends on:** Assumption 4.1, Assumption 4.2, Definition (4.6 conditional covariance matrix)

**Regime.** i.i.d. observations with zero conditional error mean and finite second moments; inherited: Assumption 4.1 and Assumption 4.2.

**Delivers.** Diagonal conditional covariance matrix for the stacked errors.

**Statement.**
Thus $𝑫$ is a diagonal matrix with $i^{t h}$ diagonal element $\sigma _ {i}^{2}$ :

$$
    𝑫=\mathop{\mathrm{diag}}\nolimits\left(\sigma _ {1}^{2}, \ldots, \sigma _ {n}^{2}\right)=\left(\begin{array}{cccc}
    \sigma _ {1}^{2} & 0 & \cdots & 0 \cr
    0 & \sigma _ {2}^{2} & \cdots & 0 \cr
    \vdots & \vdots & \ddots & \vdots \cr
    0 & 0 & \cdots & \sigma _ {n}^{2}
    \end{array}\right) . \qquad (4.8)
$$

**Referenced equations:**

$$
    \begin{aligned}
    𝔼[e \mid X] & =0 . \qquad (4.2)
    \end{aligned}
$$

**Proof.**
The conditional covariance matrix of the $n \times 1$ regression error $𝒆$ is the $n \times n$ matrix

$$
    \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿]=𝔼\left[𝒆 𝒆^{\prime} \mid 𝑿\right] \stackrel{\text { def }}{=} 𝑫 .
$$

The $i^{t h}$ diagonal element of $𝑫$ is

$$
    𝔼\left[e _ {i}^{2} \mid 𝑿\right]=𝔼\left[e _ {i}^{2} \mid X _ {i}\right]=\sigma _ {i}^{2}
$$

while the $i j^{t h}$ off-diagonal element of $𝑫$ is

$$
    𝔼\left[e _ {i} e _ {j} \mid 𝑿\right]=𝔼\left(e _ {i} \mid X _ {i}\right) 𝔼\left[e _ {j} \mid X _ {j}\right]=0
$$

where the first equality uses independence of the observations (Assumption 4.1) and the second is (4.2).

**Note (addendum).** Mathematical completion: Requires $n \ge 1$, `Assumption 4.1`, and `Assumption 4.2` ($𝔼[e _ {i} \mid X _ {i}] = 0$ a.s. and $𝔼[e _ {i}^{2}] \lt \infty$, so $\sigma _ {i}^{2} := \sigma^{2}(X _ {i}) = 𝔼[e _ {i}^{2} \mid X _ {i}] \in [0, \infty)$ a.s.). Formally, for every measurable rectangle $R = \prod _ {m=1}^{n} B _ {m}$ ($B _ {m} \in ℬ(ℝ^{k}){}$), mutual independence of $(e _ {m}, X _ {m}) _ {m=1}^{n}$ gives $𝔼[e _ {i}^{2}\mathbb{1} _ {R}(𝑿)] = 𝔼[e _ {i}^{2}\mathbb{1} _ {B _ {i}}(X _ {i})]\prod _ {m \ne i}ℙ(X _ {m} \in B _ {m}) = 𝔼[\sigma^{2}(X _ {i})\mathbb{1} _ {R}(𝑿)]$ and, for $i \ne j$ (with $𝔼\vert e _ {i}e _ {j}\vert = (𝔼\vert e _ {i}\vert)^{2} \lt \infty$), $𝔼[e _ {i}e _ {j}\mathbb{1} _ {R}(𝑿)] = 𝔼[e _ {i}\mathbb{1} _ {B _ {i}}(X _ {i})]𝔼[e _ {j}\mathbb{1} _ {B _ {j}}(X _ {j})]\prod _ {m \notin \lbrace i,j\rbrace}ℙ(X _ {m} \in B _ {m}) = 0$, so Dynkin's $\pi\text{-}\lambda$ theorem yields $𝔼[e _ {i}^{2} \mid 𝑿] = \sigma _ {i}^{2}$ a.s. and $𝔼[e _ {i}e _ {j} \mid 𝑿] = 0$ a.s. Dropping `Assumption 4.1` allows non-diagonal $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿]$ even when $𝔼[𝒆 \mid 𝑿] = 𝟎$ (`Result (4.21 conditional variance of clustered OLS)`).

**Note.** Immediately before the matrix display the book calculates the diagonal and off-diagonal elements. Section 4.6 Variance of Least Squares Estimator. Source passage: Ch_04/Ch_04.md, lines 251-260; proof lines 232-250; manuscript p. 102.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L742-L809)
