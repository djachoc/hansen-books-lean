[Econometrics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.9

**Depends on:** Assumption 7.2, Assumption 7.3, Definition (7.10 plug-in parameter transformation), Theorem 7.3, Theorem 6.8

**Regime.** i.i.d., finite fourth moments, positive definite regressor moment matrix and continuously differentiable transformation with full-rank derivative. Inherited: Assumptions 7.2 and 7.3.

**Delivers.** Asymptotic multivariate normality of the transformed estimator with covariance R′VβR.

**Statement.**
**Theorem 7.9 Asymptotic Distribution of Functions of Parameters**

Under Assumptions 7.2 and 7.3, as $n \rightarrow \infty$,

$$
    \sqrt{n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right) \qquad (7.25)
$$

where $𝑽 _ {\theta}=𝑹^{\prime} 𝑽 _ {\beta} 𝑹$.

**Proof.**
Furthermore, if the transformation is sufficiently smooth, by the Delta Method (Theorem 6.8) we can show that $\widehat{\theta}$ is asymptotically normal.

**Note (addendum).** Mathematical completion: Complete Delta-Method derivation (`Theorem 6.8`; `hansen_2022_probabilitystatistics :: Theorem 8.8`; van der Vaart (1998, Theorem 3.1)): Under `Assumption 7.2`, `Theorem 7.3` gives $W _ {n} := \sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} W \sim \mathrm{N}(0, 𝑽 _ {\beta})$, whence $\widehat{\beta} - \beta = n^{-1/2}W _ {n} \xrightarrow{p} 0$ and $ℙ(\widehat{\beta} \in U) \to 1$ on the open neighborhood $U \ni \beta$ where $r$ is differentiable with $D r$ continuous at $\beta$ (`Assumption 7.3`). By the coordinatewise Mean Value Theorem, $r$ is Fréchet differentiable at $\beta$: defining $h : ℝ^{k} \to ℝ^{q}$ by $h(0) = 0$, $h(u) = \Vert u\Vert^{-1}(r(\beta + u) - r(\beta) - 𝑹'u)$ for $u \in (U - \beta) \setminus \lbrace0\rbrace$, and $h(u) = 0$ otherwise, $h$ is Borel measurable and continuous at ${0}$, so `Theorem 6.6` gives $h(\widehat{\beta} - \beta) \xrightarrow{p} 0$. On $\lbrace\widehat{\beta} \in U\rbrace$ (probability ${1} - o(1){}$), $\sqrt{n}(\widehat{\theta} - \theta) = 𝑹'W _ {n} + \Vert W _ {n}\Vert\thinspace h(\widehat{\beta} - \beta)$; since $\Vert W _ {n}\Vert = O _ {p}(1)$ and $h(\widehat{\beta} - \beta) = o _ {p}(1)$, Slutsky's theorem, `Theorem 6.7`, and `Theorem 5.2` yield $\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} 𝑹'W \sim \mathrm{N}(0, 𝑹'𝑽 _ {\beta}𝑹)$. Differentiability at $\beta$ is essential: for $r(b) = \vert b _ {1}\vert$ at $\beta _ {1} = 0$ ($V _ {11} \gt 0$), $\sqrt{n}(\widehat{\theta} - \theta) = \vert\sqrt{n}\widehat{\beta} _ {1}\vert \xrightarrow{d} \vert\mathrm{N}(0, V _ {11})\vert$ is folded normal rather than Gaussian.

**Note.** Section 7.10 invokes the delta method immediately before the smoothness assumption and the theorem. Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 643-651; proof lines 639-639; manuscript p. 175.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L269-L294)
