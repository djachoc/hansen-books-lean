[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition 2.5

**Depends on:** Definition (2.18 linear predictor and prediction error)

**Statement.**
**Definition 2.5** The **Best Linear Predictor** of $Y$ given $X$ is

$$
    𝒫[Y \mid X]=X^{\prime} \beta
$$

where $\beta$ minimizes the mean squared prediction error

$$
    S(\beta)=𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right] .
$$

The minimizer

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} S(b) \qquad (2.18)
$$

is called the **Linear Projection Coefficient**.

**Note (addendum).** Mathematical completion: Under `Assumption 2.1` parts 1–2 ($𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X\Vert^{2} \lt \infty$), the linear span $ℳ _ {X} := \lbrace X^{\prime}b : b \in ℝ^{k}\rbrace$ is a finite-dimensional—hence closed—linear subspace of the Hilbert space $L^{2}(\Omega, ℱ, ℙ)$, so by the Hilbert-space projection theorem (Bass (2024, Proposition 19.9 and Remark 19.11)) the best linear predictor $𝒫[Y \mid X] = \mathop{\mathrm{argmin}}\nolimits _ {Z \in ℳ _ {X}} 𝔼[(Y - Z)^{2}]$ *always* exists and is unique up to $ℙ$-null sets even when $𝑸 _ {X X}$ is singular; adding `Assumption 2.1` part 3 ($𝑸 _ {XX} \gt 0$) makes the coordinate map $b \mapsto X^{\prime}b$ injective from $ℝ^{k}$ into $L^{2}(ℙ)$ so that the linear projection coefficient $\beta \in ℝ^{k}$ in (2.18) is also unique.

**Note.** Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 965-983; manuscript p. 34.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
