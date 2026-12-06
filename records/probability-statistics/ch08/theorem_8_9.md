[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.9

**Depends on:** Theorem 8.5, Theorem 8.8, Definition (6.7 plug-in estimator)

**Regime.** i.i.d. random vectors, finite second norm moment of g(X) and a continuous derivative of h near the mean of g(X).

**Delivers.** Asymptotic normality of the plug-in estimator with covariance H′VH.

**Statement.**
**Theorem 8.9** If $X _ {i} \in ℝ^{m}$ are i.i.d., $\theta=𝔼[g(X)] \in ℝ^{\ell}, \beta=h(\theta) \in ℝ^{k}, 𝔼\left[\Vert g(X)\Vert^{2}\right]\lt\infty$, and $𝑯(u)=\frac{\partial}{\partial u} h(u)^{\prime}$ is continuous in a neighborhood of $\theta$, for $\widehat{\beta}=h(\widehat{\theta})$ with $\widehat{\theta}=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}\right)$, then as $n \rightarrow \infty$

$$
    \sqrt{n}(\widehat{\beta}-\beta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}\right)
$$

where $𝑽 _ {\beta}=𝑯^{\prime} 𝑽 𝑯, 𝑽=𝔼\left[(g(X)-\theta)(g(X)-\theta)^{\prime}\right]$, and $𝑯=𝑯(\theta)$.

**Proof.** Not proved in source. The book says: "The proof is presented in Section 8.15." Section 8.15 (Technical Proofs) prints no proof of Theorem 8.9; the only related argument printed there is the proof of Theorem 8.8 (Delta Method), which Section 8.11 names as the basis of this result.

**Note (printed slip).** The sentence after the statement, "The proof is presented in Section 8.15", points to a proof that is not printed: Section 8.15 gives proofs of Theorems 8.2, 8.4, 8.5 and 8.8 only.

**Note (addendum).** Mathematical completion (regularity conditions and omitted proof): Assume $m, \ell, k \ge 1$, $g : ℝ^m \to ℝ^\ell$ is $(ℬ(ℝ^m), ℬ(ℝ^\ell))$-measurable, and $h : U \to ℝ^k$ is continuously differentiable on an open neighborhood $U \subseteq ℝ^\ell$ of $\theta = 𝔼[g(X)]$ (Fréchet differentiability of $h$ at $\theta \in U$ alone suffices by van der Vaart (1998, Theorem 3.1); if $U \subsetneq ℝ^\ell$, extend $h$ Borel-measurably outside $U$ so $\widehat{\beta} = h(\widehat{\theta})$ is defined on the vanishing finite-sample event $\lbrace\widehat{\theta} \notin U\rbrace$; cf. `hansen_2022_econometrics :: Definition (6.6 plug-in estimator)` and `hansen_2022_econometrics :: Theorem 6.10`). *Proof* (omitted from Section 8.15): Define $Y _ i := g(X _ i) \in ℝ^\ell$ for $i = 1, \dots, n$. Because $X _ 1, \dots, X _ n$ are i.i.d. and $g$ is Borel measurable, $Y _ 1, \dots, Y _ n$ are i.i.d. random vectors in $ℝ^\ell$ (`Result (6.2 transformations of an i.i.d. sample)`) with $𝔼[\Vert Y _ 1\Vert^2] = 𝔼[\Vert g(X)\Vert^2] \lt \infty$, finite mean $𝔼[Y _ 1] = \theta$, finite covariance matrix $𝑽 = 𝔼[(Y _ 1 - \theta)(Y _ 1 - \theta)^{\prime}] \ge 0$, and sample mean $\widehat{\theta} = \bar{Y} _ n = \frac{1}{n}\sum _ {i=1}^n Y _ i$ (`Theorem 7.8` and `hansen_2022_econometrics :: Theorem 6.9` give consistency $\widehat{\beta} \xrightarrow{p} \beta$). By the Multivariate Lindeberg–Lévy CLT (`Theorem 8.5`; van der Vaart (1998, Example 2.18)), $\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} \xi \sim \mathrm{N}(0, 𝑽)$ as $n \to \infty$. Since $𝑯(u) = \frac{\partial}{\partial u}h(u)^{\prime}$ is continuous on $U \ni \theta$, applying the Delta Method (`Theorem 8.8`, equation (8.6)) yields $\sqrt{n}(\widehat{\beta} - \beta) = \sqrt{n}(h(\widehat{\theta}) - h(\theta)) \xrightarrow{d} \mathrm{N}(0, 𝑯^{\prime}𝑽𝑯) = \mathrm{N}(0, 𝑽 _ \beta)$. Here $𝑽 _ \beta \in ℝ^{k \times k}$ is symmetric positive semidefinite, and is strictly positive definite ($𝑽 _ \beta \gt 0$) if and only if $\mathop{\mathrm{rank}}\nolimits(𝑽^{1/2}𝑯) = k$, i.e., $\ker(𝑯) = \lbrace0\rbrace$ (requiring $k \le \ell$) and $\mathop{\mathrm{col}}\nolimits(𝑯) \cap \ker(𝑽) = \lbrace0\rbrace$ (cf. `hansen_2022_econometrics :: Assumption 7.3` and `hansen_2022_econometrics :: Assumption 7.4`).

**Note.** Section 8.11 introduces this result as an application of the delta method to a vector of sample averages. Section 8.11 Asymptotic Distribution for Plug-In Estimator. Source passage: Ch_08/Ch_08.md, lines 270-276; manuscript p. 172.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/DeltaMethodAndPlugin.lean#L263-L310)
