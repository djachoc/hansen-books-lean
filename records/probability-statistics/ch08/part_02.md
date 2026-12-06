[Probability and Statistics: records](../README.md) / [`ch08`](../ch08.md) / part 2 of 2

### Theorem 8.7

**Depends on:** Theorem 8.6

**Regime.** One sequence converges in distribution and the other converges in probability to a constant, nonzero for division. No moment condition.

**Delivers.** Distributional limits for sums, products and ratios.

**Statement.**
**Theorem 8.7 Slutsky's Theorem** If $Z _ {n} \xrightarrow[d]{ } Z$ and $c _ {n} \xrightarrow[p]{ } c$ as $n \rightarrow \infty$, then

1. $Z _ {n}+c _ {n} \xrightarrow[d]{ } Z+c$
2. $Z _ {n} c _ {n} \xrightarrow[d]{ } Z c$
3. $\frac{Z _ {n}}{c _ {n}} \xrightarrow[d]{ } \frac{Z}{c}$ if $c \neq 0$.

**Proof.**
A special case of the Continuous Mapping Theorem is known as Slutsky's Theorem.

**Note (addendum).** Mathematical completion (common-space hypothesis, joint-convergence lift, and omitted proof): `Theorem 8.6` cannot be applied to $(Z _ n, c _ n)$ until two implicit requirements are met: first, for each $n \ge 1$, $Z _ n$ and $c _ n$ must be defined on a *common* probability space $(\Omega _ n, ℱ _ n, ℙ _ n)$ so the pair $(Z _ n, c _ n)$ is a well-defined random vector; second, marginal limits must lift to joint convergence $(Z _ n, c _ n) \xrightarrow{d} (Z, c)$. When $c$ is replaced by a non-degenerate random variable $Y$, marginal convergence $Z _ n \xrightarrow{d} Z$ and $Y _ n \xrightarrow{d} Y$ fails to imply joint convergence or Slutsky's conclusions (for independent $Z, Y \sim \mathrm{N}(0, 1)$, $Z _ n = Z$, and $Y _ n = -Z$, $Z _ n \xrightarrow{d} Z$ and $Y _ n \xrightarrow{d} Y$, yet $Z _ n + Y _ n = 0 \overset{d\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} Z + Y \sim \mathrm{N}(0, 2){}$). When $c \in ℝ^\ell$ is a *deterministic* constant and $Z _ n \in ℝ^m$ satisfies $Z _ n \xrightarrow{d} Z$ while $c _ n \xrightarrow{p} c$, joint convergence $(Z _ n, c _ n) \xrightarrow{d} (Z, c)$ holds by van der Vaart (1998, Theorem 2.7) and Billingsley (1999, Theorem 3.1): since $z \mapsto (z, c)$ is continuous, `Theorem 8.6` gives $(Z _ n, c) \xrightarrow{d} (Z, c)$; for any bounded ${1}$-Lipschitz $f : ℝ^{m+\ell} \to [-1, 1]$ and ${\epsilon \gt 0}$, $\Vert(Z _ n, c _ n) - (Z _ n, c)\Vert = \Vert c _ n - c\Vert$ gives $\vert 𝔼[f(Z _ n, c _ n)] - 𝔼[f(Z _ n, c)]\vert \le \epsilon + 2ℙ(\Vert c _ n - c\Vert \gt \epsilon) \to \epsilon$, hence ${\to 0}$, so $𝔼[f(Z _ n, c _ n)] \to 𝔼[f(Z, c)]$ and van der Vaart (1998, Lemma 2.2) yields $(Z _ n, c _ n) \xrightarrow{d} (Z, c)$ (equivalently via characteristic functions in van der Vaart (1998, Theorem 2.13), $\vert 𝔼[e^{is^{\prime}Z _ n + it^{\prime}c _ n}] - \varphi _ Z(s)e^{it^{\prime}c}\vert \le 𝔼\vert e^{it^{\prime}(c _ n - c)} - 1\vert + \vert\varphi _ {Z _ n}(s) - \varphi _ Z(s)\vert \to 0$). Following van der Vaart (1998, Lemma 2.8) (cf. Bass (2024, Proposition 21.32), Davidson (1994, Theorem 22.14), and `hansen_2022_econometrics :: Theorem 6.7`), applying `Theorem 8.6` to $(Z _ n, c _ n) \xrightarrow{d} (Z, c)$ with the continuous maps $(z, y) \mapsto z + y$ and $(z, y) \mapsto zy$ proves parts 1 and 2 (including vector addition and conformable matrix-vector products $𝑪 _ n Z _ n \xrightarrow{d} 𝑪Z$), and applying `Theorem 8.6` with $h _ 3(z, y) = z/y$ for $y \ne 0$ and $h _ 3(z, 0) = 0$ (matching `Mathlib`'s total division, where $D _ {h _ 3} = ℝ^m \times \lbrace0\rbrace$ satisfies $ℙ((Z, c) \in D _ {h _ 3}) = ℙ(c = 0) = 0$ for $c \ne 0$ and $ℙ(c _ n = 0) \le ℙ(\vert c _ n - c\vert \ge \vert c\vert/2) \to 0$, or $𝑪 _ n^{-1}Z _ n \xrightarrow{d} 𝑪^{-1}Z$ when $\det 𝑪 \ne 0$) proves part 3.

**Note.** The preceding sentence identifies the result as a special case of the continuous mapping theorem. The chapter gives no further proof. Section 8.9 Delta Method. Source passage: Ch_08/Ch_08.md, lines 218-222; proof lines 216-216; manuscript p. 171.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (5) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/CLTAndContinuousMapping.lean#L229-L243). Also: [`theorem_8_7_clm_apply`](../../../lean/Hansen_PSE/Ch08/CLTAndContinuousMapping.lean#L245-L263), [`theorem_8_7_clm_inverse`](../../../lean/Hansen_PSE/Ch08/CLTAndContinuousMapping.lean#L265-L321), [`theorem_8_7_part1`](../../../lean/Hansen_PSE/Ch08/CLTAndContinuousMapping.lean#L166-L177), [`theorem_8_7_part2`](../../../lean/Hansen_PSE/Ch08/CLTAndContinuousMapping.lean#L179-L191), [`theorem_8_7_part3`](../../../lean/Hansen_PSE/Ch08/CLTAndContinuousMapping.lean#L193-L206), [`theorem_8_7_vec_smul`](../../../lean/Hansen_PSE/Ch08/CLTAndContinuousMapping.lean#L129-L144), [`theorem_8_7_vec_div`](../../../lean/Hansen_PSE/Ch08/CLTAndContinuousMapping.lean#L146-L164), [`theorem_8_7`](../../../lean/Hansen_PSE/Ch08/CLTAndContinuousMapping.lean#L208-L227)

---

### Theorem 8.8

**Depends on:** Theorem 8.6

**Regime.** Root-n convergence in distribution of the centered estimator and continuous differentiability of the transformation near the parameter. No moment condition.

**Delivers.** Linear transformation of the limit law, with covariance H′VH for a normal limit.

**Statement.**
**Theorem 8.8 Delta Method** If $\sqrt{n}(\widehat{\theta}-\theta) \xrightarrow[d]{ } \xi$ and $h(u)$ is continuously differentiable in a neighborhood of $\theta$ then as $n \rightarrow \infty$

$$
    \sqrt{n}(h(\widehat{\theta})-h(\theta)) \underset{d}{\longrightarrow} 𝑯^{\prime} \xi \qquad (8.5)
$$

where $𝑯(u)=\frac{\partial}{\partial u} h(u)^{\prime}$ and $𝑯=𝑯(\theta)$. In particular, if $\xi \sim \mathrm{N}(0, 𝑽)$ then as $n \rightarrow \infty$

$$
    \sqrt{n}(h(\widehat{\theta})-h(\theta)) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑯^{\prime} 𝑽 𝑯\right) . \qquad (8.6)
$$

**Proof.**
By a vector Taylor series expansion, for each element of $h$,

$$
    h _ {j}\left(\theta _ {n}\right)=h _ {j}(\theta)+h _ {j \theta}\left(\theta _ {j n}^{\ast}\right)\left(\theta _ {n}-\theta\right)
$$

where $\theta _ {n j}^{\ast}$ lies on the line segment between $\theta _ {n}$ and $\theta$ and therefore converges in probability to $\theta$. It follows that $a _ {j n}=h _ {j \theta}\left(\theta _ {j n}^{\ast}\right)-h _ {j \theta} \xrightarrow[p]{ } 0$. Stacking across elements of $h$, we find

$$
    \sqrt{n}\left(h\left(\theta _ {n}\right)-h(\theta)\right)=\left(𝑯+a _ {n}\right)^{\prime} \sqrt{n}\left(\theta _ {n}-\theta\right) \xrightarrow[d]{ } 𝑯^{\prime} \xi . \qquad (8.9)
$$

The convergence is by Theorem 8.6, as $𝑯+a _ {n} \xrightarrow[d]{ } 𝑯, \sqrt{n}\left(\theta _ {n}-\theta\right) \xrightarrow[d]{ } \xi$, and their product is continuous. This establishes (8.5)

When $\xi \sim \mathrm{N}(0, 𝑽)$, the right-hand-side of (8.9) equals

$$
    𝑯^{\prime} \xi=𝑯^{\prime} \mathrm{N}(0, 𝑽)=\mathrm{N}\left(0, 𝑯^{\prime} 𝑽 𝑯\right)
$$

establishing (8.6).

**Note (printed slip).** The Taylor expansion in the proof writes the intermediate point as $\theta _ {j n}^{\ast}$, and the sentence after it as $\theta _ {n j}^{\ast}$. Both denote the same point, the one for element $j$ of $h$.

**Note (addendum).** Mathematical completion (Fréchet vs. directional differentiability, measurable-remainder proof, and second-order degenerate limit): (1) *Dimensions and optimal differentiability*: Let $\theta \in U \subseteq ℝ^\ell$ ($U$ open, $\ell, k \ge 1$), $\widehat{\theta} = \widehat{\theta} _ n$ and $\xi$ take values in $ℝ^\ell$, and $h : U \to ℝ^k$ (extended Borel-measurably outside $U$) have transposed Jacobian $𝑯(u) = \frac{\partial}{\partial u}h(u)^{\prime} \in ℝ^{\ell \times k}$ with $(a, j)$ entry $\partial h _ j(u)/\partial u _ a$, so $𝑯^{\prime} = Dh(\theta) \in ℝ^{k \times \ell}$ (cf. `hansen_2022_econometrics :: Theorem 6.8` and `hansen_2022_econometrics :: Theorem 7.9`). By van der Vaart (1998, Theorem 3.1), continuous differentiability on $U$ can be weakened to total (Fréchet) differentiability at the single point $\theta$, i.e., $h(\theta + v) - h(\theta) - 𝑯^{\prime}v = o(\Vert v\Vert)$ as $v \to 0$ (at any diverging rate $r _ n \to \infty$), whereas Gâteaux/partial derivatives at $\theta$ alone fail: for $h(u _ 1, u _ 2) = u _ 1^2 u _ 2/(u _ 1^2 + u _ 2^2)$ ($h(0) = 0$) and $\sqrt{n}\widehat{\theta} _ n = Z \sim \mathrm{N}(0, 𝑰 _ 2)$, $𝑯(0) = 0$ yet $\sqrt{n}h(\widehat{\theta} _ n) = Z _ 1^2 Z _ 2/(Z _ 1^2 + Z _ 2^2) \overset{d\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 0$. More generally, if $h$ is Hadamard directionally differentiable at $\theta$ with continuous positively homogeneous directional derivative $h _ \theta^{\prime} : ℝ^\ell \to ℝ^k$ (such as $h(u) = \max(u, 0)$ at $\theta = 0$), Fang and Santos (2019, Theorem 2.1) and Fang and Santos (2019, Proposition 2.1) (cf. Gafarov, Meier, and Montiel Olea (2018)) show $\sqrt{n}(h(\widehat{\theta} _ n) - h(\theta)) = h _ \theta^{\prime}(\sqrt{n}(\widehat{\theta} _ n - \theta)) + o _ p(1) \xrightarrow{d} h _ \theta^{\prime}(\xi)$, which is linear iff $h$ is fully differentiable at $\theta$ (while continuous differentiability near $\theta$ additionally yields the uniform drifting-parameter limit $\sqrt{n}(h(\widehat{\theta} _ n) - h(\theta _ n)) \xrightarrow{d} 𝑯^{\prime}\xi$ for $\theta _ n \to \theta$ in van der Vaart (1998, Theorem 3.8)). (2) *Completing the proof*: Since $W _ n := \sqrt{n}(\widehat{\theta} _ n - \theta) \xrightarrow{d} \xi$ and $n^{-1/2} \to 0$, part 2 of `Theorem 8.7` and `Result (8.2 convergence to a constant)` give $\widehat{\theta} _ n - \theta = n^{-1/2}W _ n \xrightarrow{p} 0$ (yielding $h(\widehat{\theta} _ n) \xrightarrow{p} h(\theta)$ by `Theorem 7.7` and `hansen_2022_econometrics :: Theorem 7.8`), so $ℙ(\widehat{\theta} _ n \in U) \to 1$. Avoiding non-measurable Axiom-of-Choice selection of componentwise Mean Value Theorem points $\theta _ {jn}^{\ast}$ (which differ across coordinates $1 \le j \le k$), define the Borel-measurable remainder $R : ℝ^\ell \to ℝ^k$ by $R(0) = 0$, $R(v) = \Vert v\Vert^{-1}(h(\theta + v) - h(\theta) - 𝑯^{\prime}v)$ for $v \in (U - \theta) \setminus \lbrace0\rbrace$, and $R(v) = 0$ otherwise. Fréchet differentiability at $\theta$ means $R$ is continuous at ${0}$, so van der Vaart (1998, Lemma 2.12) (`Theorem 7.7`) gives $R(\widehat{\theta} _ n - \theta) \xrightarrow{p} 0$. On $\lbrace\widehat{\theta} _ n \in U\rbrace$ (probability ${1} - o(1){}$), $\sqrt{n}(h(\widehat{\theta} _ n) - h(\theta)) = 𝑯^{\prime}W _ n + \Vert W _ n\Vert\thinspace R(\widehat{\theta} _ n - \theta)$; by `Theorem 8.6` and `Theorem 8.7`, $\Vert W _ n\Vert\thinspace R(\widehat{\theta} _ n - \theta) \xrightarrow{p} 0$ and $𝑯^{\prime}W _ n \xrightarrow{d} 𝑯^{\prime}\xi$, establishing (8.5) (and in (8.9), under $h \in C^1(B(\theta, r _ 0))$, $\Vert a _ {jn}\Vert \le \sup _ {\Vert v - \theta\Vert \le \Vert\theta _ n - \theta\Vert}\Vert\nabla h _ j(v) - \nabla h _ j(\theta)\Vert \xrightarrow{p} 0$ gives joint convergence $(𝑯 + a _ n, W _ n) \xrightarrow{d} (𝑯, \xi)$ by van der Vaart (1998, Theorem 2.7)). (3) *Normal limit and second-order Delta Method when* $\nabla h(\theta) = 0$: When $\xi \sim \mathrm{N}(0, 𝑽)$ ($𝑽 \ge 0$), `Theorem 5.15` gives $𝑯^{\prime}\xi \sim \mathrm{N}(0, 𝑯^{\prime}𝑽𝑯)$, proving (8.6) including singular $𝑯^{\prime}𝑽𝑯$. If $k = 1$ and $\nabla h(\theta) = 0$, (8.5) degenerates to $\sqrt{n}(h(\widehat{\theta} _ n) - h(\theta)) \xrightarrow{p} 0$; if $h : U \to ℝ$ is twice differentiable at $\theta$ with $\nabla h(\theta) = 0$ and symmetric Hessian $\boldsymbol{\mathcal{H}} := \nabla^2 h(\theta) \in ℝ^{\ell \times \ell}$ (`Theorem A.15`), setting $R _ 2(v) := \Vert v\Vert^{-2}(h(\theta + v) - h(\theta) - \frac{1}{2}v^{\prime}\boldsymbol{\mathcal{H}}v)$ ($R _ 2(0) := 0$) gives $R _ 2(\widehat{\theta} _ n - \theta) \xrightarrow{p} 0$ by van der Vaart (1998, Lemma 2.12), whence $n(h(\widehat{\theta} _ n) - h(\theta)) = \frac{1}{2}W _ n^{\prime}\boldsymbol{\mathcal{H}}W _ n + \Vert W _ n\Vert^2 R _ 2(\widehat{\theta} _ n - \theta) \xrightarrow{d} \frac{1}{2}\xi^{\prime}\boldsymbol{\mathcal{H}}\xi$ by `Theorem 8.6` and `Theorem 8.7` (cf. van der Vaart (1998, Example 3.7)), distributed for $\xi \sim \mathrm{N}(0, 𝑽)$ as $\frac{1}{2}\sum _ {j=1}^\ell \lambda _ j Z _ j^2$ with $Z \sim \mathrm{N}(0, 𝑰 _ \ell)$ and eigenvalues $\lambda _ 1, \dots, \lambda _ \ell$ of $𝑽^{1/2}\boldsymbol{\mathcal{H}}𝑽^{1/2}$.

**Note.** The proof uses θₙ for the estimator denoted by a hatted θ in the statement. Section 8.9 Delta Method. Source passage: Ch_08/Ch_08.md, lines 228-238; proof lines 472-492; manuscript p. 171.

**Note (references).** (1) Fang, Z. and Santos, A. (2019). "Inference on Directionally Differentiable Functions." Review of Economic Studies 86(1), 377–412. · [DOI 10.1093/restud/rdy049](https://doi.org/10.1093/restud/rdy049) (2) Gafarov, Bulat, Matthias Meier, and José Luis Montiel Olea (2018): “Delta-method inference for a class of set-identified SVARs,” *Journal of Econometrics*, 203, 316-327. · [DOI 10.1016/j.jeconom.2017.12.004](https://doi.org/10.1016/j.jeconom.2017.12.004) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/DeltaMethodAndPlugin.lean#L148-L173). Also: [`theorem_8_8_part1`](../../../lean/Hansen_PSE/Ch08/DeltaMethodAndPlugin.lean#L90-L107), [`theorem_8_8_part2`](../../../lean/Hansen_PSE/Ch08/DeltaMethodAndPlugin.lean#L109-L146)

---

### Result (8.9 scalar delta method)

**Depends on:** Theorem 8.8

**Regime.** Scalar parameter and scalar transformation with a normal input limit, inherited: Theorem 8.8.

**Delivers.** Scalar transformed normal limit with variance equal to the squared derivative times V.

**Statement.**
When $\theta$ and $h$ are scalar the expression (8.6) can be written as

$$
    \sqrt{n}(h(\widehat{\theta})-h(\theta)) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0,\left(h^{\prime}(\theta)\right)^{2} V\right) .
$$

**Referenced equations:**

$$
    \sqrt{n}(h(\widehat{\theta})-h(\theta)) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑯^{\prime} 𝑽 𝑯\right) . \qquad (8.6)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of scalar specialization): Let $\ell = k = 1$, $\theta \in U \subseteq ℝ$ ($U$ open), $\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} \xi \sim \mathrm{N}(0, V)$ with $V \ge 0$, and $h : U \to ℝ$ be differentiable at $\theta$ (van der Vaart (1998, Theorem 3.1); cf. `hansen_2022_econometrics :: Theorem 6.8`). In `Theorem 8.8`, the ${1 \times 1}$ derivative matrix is $𝑯 = h^{\prime}(\theta)$ and the ${1 \times 1}$ covariance is $𝑽 = V$, so $𝑯^{\prime}𝑽𝑯 = (h^{\prime}(\theta))^2 V$ and (8.6) specializes immediately to $\sqrt{n}(h(\widehat{\theta}) - h(\theta)) \xrightarrow{d} h^{\prime}(\theta)\xi \sim \mathrm{N}(0, (h^{\prime}(\theta))^2 V)$ (`Definition 5.2` and `Theorem 5.15`). This Gaussian limit is non-degenerate if and only if $V \gt 0$ and $h^{\prime}(\theta) \ne 0$; when $h^{\prime}(\theta) = 0$, $\sqrt{n}(h(\widehat{\theta}) - h(\theta)) \xrightarrow{p} 0$, and if $h$ is twice differentiable at $\theta$ (`Theorem A.15`) with $h^{\prime\prime}(\theta) \ne 0$, then $n(h(\widehat{\theta}) - h(\theta)) = \frac{1}{2}h^{\prime\prime}(\theta)[\sqrt{n}(\widehat{\theta} - \theta)]^2 + o _ p(1) \xrightarrow{d} \frac{1}{2}h^{\prime\prime}(\theta)\xi^2 \stackrel{d}{=} \frac{1}{2}h^{\prime\prime}(\theta)V\chi _ 1^2$ (cf. van der Vaart (1998, Example 3.7) and `Exercise 8.9`).

**Note.** The text gives this formula as the scalar specialization of (8.6). Section 8.9 Delta Method. Source passage: Ch_08/Ch_08.md, lines 240-244; manuscript p. 171.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/DeltaMethodAndPlugin.lean#L175-L216)

---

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

---

### Definition (8.12 plug-in covariance matrix estimator)

**Depends on:** none

**Statement.**
To use the asymptotic distribution in Theorem 8.9 we need an estimator of the asymptotic covariance matrix $𝑽 _ {\beta}=𝑯^{\prime} 𝑽 𝑯$. The natural plug-in estimator is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\beta} & =\widehat{𝑯}^{\prime} \widehat{𝑽} \widehat{𝑯} \cr
    \widehat{𝑯} & =𝑯(\widehat{\theta}) \cr
    \widehat{𝑽} & =\frac{1}{n-1} \sum _ {i=1}^{n}\left(g\left(X _ {i}\right)-\widehat{\theta}\right)\left(g\left(X _ {i}\right)-\widehat{\theta}\right)^{\prime} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Defining $\widehat{𝑽}$ with denominator $n - 1$ requires sample size $n \ge 2$ (replacing $(n - 1)^{-1}$ by $n^{-1}$ yields an asymptotically equivalent estimator since $n/(n - 1) \to 1$). If $𝑯(u)$ is defined only on an open neighborhood $U \subseteq ℝ^\ell$ of $\theta$, extend $𝑯$ Borel-measurably outside $U$ (e.g., by ${0}$) so $\widehat{𝑯} = 𝑯(\widehat{\theta})$ is well-defined for every $n \ge 2$, with $ℙ(\widehat{\theta} \in U) \to 1$ under `Theorem 8.9` (cf. `hansen_2022_econometrics :: Definition (7.10 plug-in derivative matrix)` and `hansen_2022_econometrics :: Definition (7.10 asymptotic covariance matrix estimator)`). For every $n \ge 2$ and every sample realization, $v^{\prime}\widehat{𝑽}v = \frac{1}{n-1}\sum _ {i=1}^n (v^{\prime}(g(X _ i) - \widehat{\theta}))^2 \ge 0$ for all $v \in ℝ^\ell$, so $\widehat{𝑽} \ge 0$ and $\widehat{𝑽} _ \beta = \widehat{𝑯}^{\prime}\widehat{𝑽}\widehat{𝑯} \ge 0$ are symmetric positive semidefinite (with $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑽}) \le \min(\ell, n - 1)$ since $\sum _ {i=1}^n(g(X _ i) - \widehat{\theta}) = 0$, so nonsingularity of $\widehat{𝑽} _ \beta$ requires $n \ge k + 1$).

**Note.** The notation is specified in Theorem 8.9. The hatted θ averages g over the sample and H is the Jacobian of the transposed transformation h. Section 8.12 Covariance Matrix Estimation. Source passage: Ch_08/Ch_08.md, lines 284-292; manuscript p. 172.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 8.10

**Depends on:** Definition (8.12 plug-in covariance matrix estimator), Theorem 8.9, Theorem 7.6, Theorem 7.7

**Regime.** i.i.d. observations, finite second norm moment of g(X) and a continuous Jacobian near θ, inherited: Theorem 8.9.

**Delivers.** Consistency in probability of the plug-in asymptotic covariance estimator.

**Statement.**
**Theorem 8.10** Under the assumptions of Theorem 8.9, $\widehat{𝑽} _ {\beta} \xrightarrow[p]{ } 𝑽 _ {\beta}$ as $n \rightarrow \infty$.

**Proof.**
Under the assumptions of Theorem 8.9, the WLLN implies $\widehat{\theta} \xrightarrow[p]{ } \theta$ and $\widehat{𝑽} \underset{p}{\longrightarrow} 𝑽$. The CMT implies $\widehat{𝑯} \underset{p}{\longrightarrow} 𝑯$ and with a second application, $\widehat{𝑽} _ {\beta}=\widehat{𝑯}^{\prime} \widehat{𝑽} \widehat{𝑯} \underset{p}{\longrightarrow} 𝑯^{\prime} 𝑽 𝑯=𝑽 _ {\beta}$. We have established that $\widehat{𝑽} _ {\beta}$ is consistent for $𝑽 _ {\beta}$.

**Note (addendum).** Mathematical completion: Assume $n \ge 2$. Because the centered summands $(g(X _ i) - \widehat{\theta})(g(X _ i) - \widehat{\theta})^{\prime}$ depend on $\widehat{\theta}$ across all observations and are therefore neither independent nor identically distributed, `Theorem 7.6` (WLLN) does not apply to $\widehat{𝑽}$ directly; instead, set $Y _ i := g(X _ i) \in ℝ^\ell$ and use $\sum _ {i=1}^n Y _ i = n\widehat{\theta}$ to expand $\widehat{𝑽} = \frac{1}{n-1}\left(\sum _ {i=1}^n Y _ i Y _ i^{\prime} - n\widehat{\theta}\widehat{\theta}^{\prime}\right) = \frac{n}{n-1}\left(\frac{1}{n}\sum _ {i=1}^n Y _ i Y _ i^{\prime} - \widehat{\theta}\widehat{\theta}^{\prime}\right)$ (cf. van der Vaart (1998, Example 2.9)). Since $𝔼[\Vert Y _ 1\Vert^2] \lt \infty$, Cauchy–Schwarz gives $𝔼\vert Y _ {1,a}Y _ {1,b}\vert \le 𝔼[\Vert Y _ 1\Vert^2] \lt \infty$ for all $1 \le a, b \le \ell$, so `Theorem 7.6` applied entrywise yields $\widehat{\theta} \xrightarrow{p} \theta$ and $\frac{1}{n}\sum _ {i=1}^n Y _ i Y _ i^{\prime} \xrightarrow{p} 𝔼[Y _ 1 Y _ 1^{\prime}] = 𝑽 + \theta\theta^{\prime}$. By `Definition (7.9 vector convergence in probability)`, componentwise convergence in probability to constants implies joint convergence in probability, and since $n/(n - 1) \to 1$, `Theorem 7.7` gives $\widehat{𝑽} \xrightarrow{p} 1 \cdot (𝑽 + \theta\theta^{\prime} - \theta\theta^{\prime}) = 𝑽$. Continuity of $𝑯(\cdot)$ at $\theta$ (which is essential here even though Fréchet differentiability at $\theta$ alone suffices in `Theorem 8.9`; cf. Gafarov, Meier, and Montiel Olea (2018) and `hansen_2022_econometrics :: Theorem 7.10`) and `Theorem 7.7` yield $\widehat{𝑯} = 𝑯(\widehat{\theta}) \xrightarrow{p} 𝑯$, and applying `Theorem 7.7` to the continuous matrix product $(𝑨, 𝑩) \mapsto 𝑨^{\prime}𝑩𝑨$ gives $\widehat{𝑽} _ \beta \xrightarrow{p} 𝑯^{\prime}𝑽𝑯 = 𝑽 _ \beta$. Moreover, if $𝑽 _ \beta \gt 0$, then since the positive-definite cone $𝒮 _ {++}^k$ is open and $M \mapsto M^{-1}$ and $M \mapsto M^{-1/2}$ are continuous on $𝒮 _ {++}^k$, $ℙ(\widehat{𝑽} _ \beta \gt 0) \to 1$, $\widehat{𝑽} _ \beta^{-1} \xrightarrow{p} 𝑽 _ \beta^{-1}$, $\widehat{𝑽} _ \beta^{-1/2}\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑰 _ k)$, and the Wald statistic satisfies $n(\widehat{\beta} - \beta)^{\prime}\widehat{𝑽} _ \beta^{-1}(\widehat{\beta} - \beta) \xrightarrow{d} \chi _ k^2$ (van der Vaart (1998, Lemma 2.8); `hansen_2022_econometrics :: Theorem 7.13` and `hansen_2022_econometrics :: Theorem 9.2`, whereas rank deficiency $\mathop{\mathrm{rank}}\nolimits(𝑯(\theta)) \lt k$ breaks $\chi _ k^2$ convergence and induces nonlinear Wald reparameterization non-invariance as in `hansen_2022_econometrics :: Result (9.17 invariance of minimum distance tests)`).

**Note.** The paragraph immediately before the statement establishes consistency by the WLLN and continuous mapping. Section 8.12 Covariance Matrix Estimation. Source passage: Ch_08/Ch_08.md, lines 296-296; proof lines 294-294; manuscript p. 172.

**Note (references).** (1) Gafarov, Bulat, Matthias Meier, and José Luis Montiel Olea (2018): “Delta-method inference for a class of set-identified SVARs,” *Journal of Econometrics*, 203, 316-327. · [DOI 10.1016/j.jeconom.2017.12.004](https://doi.org/10.1016/j.jeconom.2017.12.004) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/DeltaMethodAndPlugin.lean#L518-L570). Also: [`theorem_8_10_sampleCov`](../../../lean/Hansen_PSE/Ch08/DeltaMethodAndPlugin.lean#L424-L516)

---

### Theorem 8.11

**Depends on:** Theorem 8.9, Theorem 8.10, Theorem 5.15

**Regime.** Scalar plug-in target (k = 1), inherited: Theorem 8.9.

**Delivers.** Convergence in distribution of the studentized statistic to N(0,1).

**Statement.**
**Theorem 8.11** Under the assumptions of Theorem 8.9, $T \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1)$ as $n \rightarrow \infty$.

**Proof.**
When $k=1$ we can combine Theorems 8.9 and 8.10 to obtain the asymptotic distribution of the studentized statistic

$$
    T=\frac{\sqrt{n}(\widehat{\beta}-\beta)}{\sqrt{\widehat{V} _ {\beta}}} \underset{d}{\longrightarrow} \frac{\mathrm{\nobreakspace N}\left(0, V _ {\beta}\right)}{\sqrt{V _ {\beta}}} \sim \mathrm{N}(0,1) . \qquad (8.7)
$$

The final equality is by the property that affine functions of normal random variables are normally distributed (Theorem 5.15).

**Note (addendum).** Mathematical completion (missing non-degeneracy hypothesis $V _ \beta \gt 0$, zero-gradient counterexample, and complete derivation): Beyond the assumptions of `Theorem 8.9`, `Theorem 8.11` requires $k = 1$, $n \ge 2$, and the indispensable non-degeneracy condition $V _ \beta = 𝑯(\theta)^{\prime}𝑽𝑯(\theta) \gt 0$, i.e., $\nabla h(\theta) \notin \ker(𝑽)$ (in particular $\nabla h(\theta) \ne 0$; cf. `hansen_2022_econometrics :: Assumption 7.4`, `hansen_2022_econometrics :: Theorem 7.11`, `hansen_2022_econometrics :: Theorem 9.1`, and van der Vaart (1998, Example 2.9)). Without $V _ \beta \gt 0$, the literal statement is false even when $\widehat{V} _ \beta \gt 0$ almost surely for every $n \ge 2$: for $X _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $g(x) = x$, and $h(u) = u^2$ ($\theta = \beta = 0$, $V = 1$, $h^{\prime}(0) = 0$, so $V _ \beta = 0$), all hypotheses of `Theorem 8.9` hold and $\widehat{V} _ \beta = 4\bar{X} _ n^2 S _ n^2 \gt 0$ a.s. ($S _ n^2 = \frac{1}{n-1}\sum _ {i=1}^n (X _ i - \bar{X} _ n)^2 \xrightarrow{p} 1$), yet $T = \frac{\sqrt{n}\bar{X} _ n^2}{2\vert\bar{X} _ n\vert S _ n} = \frac{\vert\sqrt{n}\bar{X} _ n\vert}{2S _ n} \xrightarrow{d} \frac{1}{2}\vert\mathrm{N}(0, 1)\vert \not\sim \mathrm{N}(0, 1)$ (cf. Fang and Santos (2019, Theorem 2.1) and `hansen_2022_econometrics :: Example (9.17 powers of the mean)`; and if $X _ i \equiv 1$ a.s. with $g(x) = h(x) = x$, $\widehat{V} _ \beta = 0$ identically so $T = 0/0$). Under $k = 1$, $n \ge 2$, and $V _ \beta \gt 0$: `Theorem 8.9` gives $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \xi _ \beta \sim \mathrm{N}(0, V _ \beta)$; `Theorem 8.10` and `Theorem 7.7` (applied to $u \mapsto \sqrt{u}$ on $[0, \infty){}$) give $\sqrt{\widehat{V} _ \beta} \xrightarrow{p} \sqrt{V _ \beta} \gt 0$, so $ℙ(\widehat{V} _ \beta \gt 0) \to 1$ (setting $T := 0$ on the vanishing event $\lbrace\widehat{V} _ \beta = 0\rbrace$, as in `Mathlib` division); part 3 of `Theorem 8.7` (van der Vaart (1998, Lemma 2.8) and Davidson (1994, Theorem 22.14)) yields $T \xrightarrow{d} \xi _ \beta / \sqrt{V _ \beta}$; and `Theorem 5.15` gives $\xi _ \beta / \sqrt{V _ \beta} \sim \mathrm{N}(0, 1)$.

**Note.** The preceding derivation defines the statistic T in (8.7), combines the two plug-in results, and identifies the standardized normal limit. Section 8.13 t-ratios. Source passage: Ch_08/Ch_08.md, lines 308-308; proof lines 300-306; manuscript p. 173.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Fang, Z. and Santos, A. (2019). "Inference on Directionally Differentiable Functions." Review of Economic Studies 86(1), 377–412. · [DOI 10.1093/restud/rdy049](https://doi.org/10.1093/restud/rdy049) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/DeltaMethodAndPlugin.lean#L572-L682)

---

### Definition (8.14 deterministic order symbols)

**Depends on:** none

**Statement.**
It might be useful to review the common notation for non-random convergence and boundedness. Let $x _ {n}$ and $a _ {n}, n=1,2, \ldots$, be non-random sequences. The notation

$$
    x _ {n}=o(1)
$$

(pronounced "small oh-one") is equivalent to $x _ {n} \rightarrow 0$ as $n \rightarrow \infty$. The notation

$$
    x _ {n}=o\left(a _ {n}\right)
$$

is equivalent to $a _ {n}^{-1} x _ {n} \rightarrow 0$ as $n \rightarrow \infty$. The notation

$$
    x _ {n}=O(1)
$$

(pronounced "big oh-one") means that $x _ {n}$ is bounded uniformly in $n$ – there exists an $M\lt\infty$ such that $\left\vert x _ {n}\right\vert \leq M$ for all $n$. The notation

$$
    x _ {n}=O\left(a _ {n}\right)
$$

is equivalent to $a _ {n}^{-1} x _ {n}=O(1)$.

**Note (addendum).** Mathematical completion: Defining $x _ n = o(a _ n)$ and $x _ n = O(a _ n)$ via the ratio $a _ n^{-1}x _ n$ implicitly requires $a _ n \ne 0$ (customarily $a _ n \gt 0$) for all $n \ge 1$ (or for all $n \ge N _ 0$, with $O(1)$ understood asymptotically as $\limsup _ {n \to \infty}\vert x _ n\vert \lt \infty$; cf. `Definition 7.1`). In `Mathlib` (`Asymptotics.IsLittleO` and `Asymptotics.IsBigO`), the division-free $\text{definitions—}x _ n = o(a _ n)$ iff $\forall \epsilon \gt 0,\thinspace \exists N _ \epsilon,\thinspace \forall n \ge N _ \epsilon,\thinspace \Vert x _ n\Vert \le \epsilon \vert a _ n\vert$, and $x _ n = O(a _ n)$ iff $\exists M \lt \infty,\thinspace \exists N _ 0,\thinspace \forall n \ge N _ 0,\thinspace \Vert x _ n\Vert \le M\vert a _ n\vert$—avoid dividing by $a _ n$ and extend directly to vector or matrix sequences $x _ n$ via $\Vert x _ n\Vert$. Note also that the `=` sign in $x _ n = o(a _ n)$ and $x _ n = O(a _ n)$ is asymmetric set-membership notation ($x _ n \in o(a _ n){}$).

**Note.** Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 314-338; manuscript p. 173.

---

### Definition (8.14 little o in probability)

**Depends on:** Definition 7.2

**Statement.**
We now introduce similar concepts for sequences of random variables. Let $Z _ {n}$ and $a _ {n}, n=1,2,\ldots$ be sequences of random variables and constants, respectively. The notation

$$
    Z _ {n}=o _ {p}(1)
$$

("small oh-P-one") means that $Z _ {n} \xrightarrow[p]{ } 0$ as $n \rightarrow \infty$. For example, for any consistent estimator $\widehat{\theta}$ for $\theta$ we can write

$$
    \widehat{\theta}=\theta+o _ {p}(1) .
$$

We also write

$$
    Z _ {n}=o _ {p}\left(a _ {n}\right)
$$

if $a _ {n}^{-1} Z _ {n}=o _ {p}(1)$.

**Note (addendum).** Mathematical completion: Writing $Z _ n = o _ p(a _ n)$ via $a _ n^{-1}Z _ n = o _ p(1)$ requires $a _ n \ne 0$ (customarily $a _ n \gt 0$) for all sufficiently large $n$ (cf. `hansen_2022_econometrics :: Definition (6.7 little o in probability)` and van der Vaart (1998, Lemma 2.12)); equivalently and without division, $\lim _ {n \to \infty}ℙ(\Vert Z _ n\Vert \gt \epsilon \vert a _ n\vert) = 0$ for every ${\epsilon \gt 0}$. For random vectors or matrices $Z _ n \in ℝ^k$, $Z _ n = o _ p(1)$ means $\Vert Z _ n\Vert \xrightarrow{p} 0$ (equivalently entrywise convergence in probability to ${0}$ by `Definition (7.9 vector convergence in probability)`).

**Note.** The sequence aₙ is deterministic. Section 8.14 also gives consistency of an estimator as an example. Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 340-358; manuscript p. 173.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition (8.14 boundedness in probability)

**Depends on:** none

**Statement.**
Similarly, the notation $Z _ {n}=O _ {p}(1)$ ("big oh-P-one") means that $Z _ {n}$ is bounded in probability. Precisely, for any ${\epsilon\gt0}$ there is a constant $M _ {\epsilon}\lt\infty$ such that

$$
    \limsup _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}\right\vert\gt M _ {\epsilon}\right] \leq \epsilon .
$$

Furthermore, we write

$$
    Z _ {n}=O _ {p}\left(a _ {n}\right)
$$

if $a _ {n}^{-1} Z _ {n}=O _ {p}(1)$.

**Note (addendum).** Mathematical completion: Writing $Z _ n = O _ p(a _ n)$ via $a _ n^{-1}Z _ n = O _ p(1)$ requires $a _ n \ne 0$ (customarily $a _ n \gt 0$) for all sufficiently large $n$ (or, without division, $\forall \epsilon \gt 0,\thinspace \exists M _ \epsilon \lt \infty,\thinspace \limsup _ {n \to \infty}ℙ(\Vert Z _ n\Vert \gt M _ \epsilon \vert a _ n\vert) \le \epsilon$), and for random vectors or matrices $Z _ n \in ℝ^k$ (as in (8.8) where $\widehat{\beta} \in ℝ^k$) $\vert Z _ n\vert$ is replaced by the Euclidean/Frobenius norm $\Vert Z _ n\Vert$ (cf. `hansen_2022_econometrics :: Definition (6.7 big O in probability)`). When every $Z _ n$ is a finite $ℝ^k$-valued random vector ($ℙ(\Vert Z _ n\Vert \lt \infty) = 1$ for all $n \ge 1$), the chapter's asymptotic $\limsup _ {n \to \infty}$ definition is equivalent to uniform tightness of the laws $\lbrace ℙ _ n \circ Z _ n^{-1}\rbrace _ {n \ge 1}$ on $(ℝ^k, ℬ(ℝ^k))$ (since closed balls $\lbrace z \in ℝ^k : \Vert z\Vert \le M\rbrace$ are compact by Heine–Borel; van der Vaart (1998, Theorem 2.4) and Billingsley (1999, Theorem 5.1)), namely $\forall \epsilon \gt 0,\thinspace \exists M _ \epsilon^{\ast} \lt \infty,\thinspace \sup _ {n \ge 1}ℙ(\Vert Z _ n\Vert \gt M _ \epsilon^{\ast}) \le \epsilon$: choosing $M _ {\epsilon/2}$ so $\limsup _ {n \to \infty}ℙ(\Vert Z _ n\Vert \gt M _ {\epsilon/2}) \le \epsilon/2 \lt \epsilon$ yields $N _ \epsilon \ge 1$ with $ℙ(\Vert Z _ n\Vert \gt M _ {\epsilon/2}) \le \epsilon$ for all $n \ge N _ \epsilon$, and for each $1 \le n \lt N _ \epsilon$, continuity of probability from above ($\lim _ {M \to \infty}ℙ(\Vert Z _ n\Vert \gt M) = 0$) furnishes $M _ n \lt \infty$ with $ℙ(\Vert Z _ n\Vert \gt M _ n) \le \epsilon$, so $M _ \epsilon^{\ast} := \max(M _ {\epsilon/2}, M _ 1, \dots, M _ {N _ \epsilon - 1}) \lt \infty$ works uniformly for all $n \ge 1$.

**Note.** As at the start of the stochastic definitions in Section 8.14, Zₙ is random and the norming sequence aₙ is deterministic. Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 360-372; manuscript p. 173-174.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Result (8.14 comparison of stochastic orders)

**Depends on:** Definition (8.14 little o in probability), Definition (8.14 boundedness in probability)

**Regime.** Random sequences with stochastic little-o or big-O bounds, and deterministic relative scales tending to zero in the rescaling assertion. No moment condition.

**Delivers.** Implications between stochastic little-o and big-O at the same and different scales.

**Statement.**
$O _ {p}(1)$ is weaker than $o _ {p}(1)$ in the sense that $Z _ {n}=o _ {p}(1)$ implies $Z _ {n}=O _ {p}(1)$ but not the reverse.
However, if $Z _ {n}=O _ {p}\left(a _ {n}\right)$ then $Z _ {n}=o _ {p}\left(b _ {n}\right)$ for any $b _ {n}$ such that $a _ {n} / b _ {n} \rightarrow 0$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (rate guards and omitted proofs): Assume $Z _ n$ takes values in $ℝ^k$ ($k \ge 1$, with norm $\Vert\cdot\Vert$) and $a _ n, b _ n$ are deterministic sequences with $a _ n \ne 0$ and $b _ n \ne 0$ for all sufficiently large $n$ (cf. `hansen_2022_econometrics :: Result (6.7 comparison of stochastic orders)` and van der Vaart (1998, Lemma 2.12)). (1) $Z _ n = o _ p(1) \implies Z _ n = O _ p(1)$: If $\lim _ {n \to \infty}ℙ(\Vert Z _ n\Vert \gt \delta) = 0$ for every ${\delta \gt 0}$, then for any ${\epsilon \gt 0}$ setting $M _ \epsilon := 1$ gives $\limsup _ {n \to \infty}ℙ(\Vert Z _ n\Vert \gt 1) = 0 \le \epsilon$, so $Z _ n = O _ p(1)$. (2) *Failure of converse*: Deterministic $Z _ n \equiv 1$ satisfies $ℙ(\vert Z _ n\vert \gt 1) = 0$ ($Z _ n = O _ p(1){}$), whereas $ℙ(\vert Z _ n\vert \gt 1/2) = 1 \not\to 0$ ($Z _ n \ne o _ p(1){}$). (3) $Z _ n = O _ p(a _ n)$ *and* $a _ n / b _ n \to 0 \implies Z _ n = o _ p(b _ n)$: Fix ${\delta \gt 0}$ and ${\epsilon \gt 0}$. Since $a _ n^{-1}Z _ n = O _ p(1)$, there exists $M _ \epsilon \in (0, \infty)$ with $\limsup _ {n \to \infty}ℙ(\Vert a _ n^{-1}Z _ n\Vert \gt M _ \epsilon) \le \epsilon$. Since $\vert a _ n / b _ n\vert \to 0$, there exists $N$ such that $a _ n \ne 0$, $b _ n \ne 0$, and $M _ \epsilon \vert a _ n / b _ n\vert \le \delta$ for all $n \ge N$; for such $n$, $\lbrace\Vert b _ n^{-1}Z _ n\Vert \gt \delta\rbrace = \lbrace\Vert a _ n^{-1}Z _ n\Vert\thinspace\vert a _ n / b _ n\vert \gt \delta\rbrace \subseteq \lbrace\Vert a _ n^{-1}Z _ n\Vert \gt M _ \epsilon\rbrace$, so $\limsup _ {n \to \infty}ℙ(\Vert b _ n^{-1}Z _ n\Vert \gt \delta) \le \epsilon$. Letting ${\epsilon \downarrow 0}$ yields $\lim _ {n \to \infty}ℙ(\Vert b _ n^{-1}Z _ n\Vert \gt \delta) = 0$ for every ${\delta \gt 0}$, proving $Z _ n = o _ p(b _ n)$.

**Note.** Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 374-375; manuscript p. 174.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L99-L113). Also: [`result_8_14_comparison_stochastic_orders_part2_ne`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L54-L72), [`result_8_14_comparison_stochastic_orders_part1`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L32-L40), [`result_8_14_comparison_stochastic_orders_part2`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L42-L52), [`result_8_14_comparison_stochastic_orders_converse_false`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L74-L97)

---

### Result (8.14 distributional convergence implies stochastic boundedness)

**Depends on:** Definition (8.14 boundedness in probability), Definition 8.1

**Regime.** A sequence of random variables with a limit in distribution, no moment condition.

**Delivers.** Boundedness in probability.

**Statement.**
If a random variable $Z _ {n}$ converges in distribution then $Z _ {n}=O _ {p}(1)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof, vector extension, and Prohorov equivalence): Let $Z _ n \xrightarrow{d} Z$ in $ℝ$ with CDFs $G _ n(u) = ℙ(Z _ n \le u)$ and $G(u) = ℙ(Z \le u)$. Fix ${\epsilon \gt 0}$. Because $\lim _ {u \to +\infty}G(u) = 1$, $\lim _ {u \to -\infty}G(u) = 0$, and the nondecreasing function $G$ has at most countably many jump discontinuities (so $C(G)$ is unbounded above and below), there exist continuity points $u _ {+} \in C(G) \cap (0, \infty)$ and $v _ {-} \in C(G) \cap (-\infty, 0)$ such that $1 - G(u _ {+}) \le \epsilon/2$ and $G(v _ {-}) \le \epsilon/2$. Setting $M _ \epsilon := \max(u _ {+}, -v _ {-}) \gt 0$ gives $\lbrace\vert Z _ n\vert \gt M _ \epsilon\rbrace = \lbrace Z _ n \gt M _ \epsilon\rbrace \cup \lbrace Z _ n \lt -M _ \epsilon\rbrace \subseteq \lbrace Z _ n \gt u _ {+}\rbrace \cup \lbrace Z _ n \le v _ {-}\rbrace$, whence $\limsup _ {n \to \infty}ℙ(\vert Z _ n\vert \gt M _ \epsilon) \le \lim _ {n \to \infty}(1 - G _ n(u _ {+})) + \lim _ {n \to \infty}G _ n(v _ {-}) = (1 - G(u _ {+})) + G(v _ {-}) \le \epsilon$, proving $Z _ n = O _ p(1)$. More generally, if $Z _ n \xrightarrow{d} Z$ in $ℝ^k$ ($k \ge 1$), applying `Theorem 8.6` to the continuous norm $z \mapsto \Vert z\Vert$ gives $\Vert Z _ n\Vert \xrightarrow{d} \Vert Z\Vert$ in $ℝ$ and hence $\Vert Z _ n\Vert = O _ p(1)$ (cf. `hansen_2022_econometrics :: Definition (6.7 big O in probability)`). While the full-sequence converse fails (e.g., deterministic $Z _ n = (-1)^n = O _ p(1)$ does not converge in distribution), Prohorov's Theorem in van der Vaart (1998, Theorem 2.4), Billingsley (1999, Theorem 5.1), and Billingsley (1999, Theorem 5.2) (cf. Davidson (1994, Theorem 22.21) and Davidson (1994, Theorem 22.22)) establishes the exact subsequential equivalence on $ℝ^k$: for finite $ℝ^k$-valued random vectors $Z _ n$, $Z _ n = O _ p(1)$ holds if and only if every subsequence $(Z _ {n _ m})$ admits a further subsequence $(Z _ {n _ {m _ j}})$ converging in distribution to some $ℝ^k$-valued random vector.

**Note.** Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 377-377; manuscript p. 174.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L117-L128)

---

### Result (8.14 stochastic order of the plug-in estimator)

**Depends on:** Definition (8.14 boundedness in probability), Result (8.14 distributional convergence implies stochastic boundedness), Theorem 8.9

**Regime.** Root-n distributional convergence of the centered plug-in estimator, inherited: Theorem 8.9.

**Delivers.** Stochastic boundedness of the estimation error after multiplication by the square root of n.

**Statement.**
It follows that for estimators $\widehat{\beta}$ which satisfy the convergence of Theorem 8.9 we can write

$$
    \widehat{\beta}=\beta+O _ {p}\left(n^{-1 / 2}\right) . \qquad (8.8)
$$

In words, this statement says that the estimator $\widehat{\beta}$ equals the true coefficient $\beta$ plus a random component which is bounded when scaled by $n^{1 / 2}$. An equivalent way to write (8.8) is

$$
    n^{1 / 2}(\widehat{\beta}-\beta)=O _ {p}(1) .
$$

**Proof.**
If a random variable $Z _ {n}$ converges in distribution then $Z _ {n}=O _ {p}(1)$.

**Note (addendum).** Mathematical completion: Because $\widehat{\beta}$ and $\beta$ in `Theorem 8.9` are $k$-vectors ($k \ge 1$) whereas `Result (8.14 distributional convergence implies stochastic boundedness)` is stated for scalar random variables, the bridge to $k \gt 1$ applies `Theorem 8.6` with the continuous Euclidean norm $z \mapsto \Vert z\Vert$ to $n^{1/2}(\widehat{\beta} - \beta) \xrightarrow{d} \xi _ \beta \sim \mathrm{N}(0, 𝑽 _ \beta)$, giving $\Vert n^{1/2}(\widehat{\beta} - \beta)\Vert \xrightarrow{d} \Vert\xi _ \beta\Vert$ and hence $\Vert n^{1/2}(\widehat{\beta} - \beta)\Vert = O _ p(1)$ (cf. van der Vaart (1998, Theorem 2.4) and `hansen_2022_econometrics :: Theorem 6.10`). With $a _ n = n^{-1/2} \gt 0$, `Definition (8.14 boundedness in probability)` gives $\widehat{\beta} - \beta = O _ p(n^{-1/2})$, and since $n^{-1/2}/1 \to 0$, `Result (8.14 comparison of stochastic orders)` also recovers consistency $\widehat{\beta} - \beta = o _ p(1)$ (`Theorem 7.8`; cf. `hansen_2022_econometrics :: Result (7.2 stochastic-order form of OLS consistency)`).

**Note.** The immediately preceding sentence states that a distributionally convergent sequence is bounded in probability. That single sentence is also recorded as a general result. Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 378-388; proof lines 377-377; manuscript p. 174.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L130-L163)

---

### Theorem 8.12

**Depends on:** Definition (8.14 deterministic order symbols), Definition (8.14 little o in probability), Definition (8.14 boundedness in probability), Theorem 7.3

**Regime.** A random variable sequence, exponent δ > 0 and deterministic scale aₙ bounding its absolute δ-moment in big-O or little-o order.

**Delivers.** Stochastic big-O or little-o at scale aₙ raised to the reciprocal exponent.

**Statement.**
**Theorem 8.12** If $Z _ {n}$ is a random variable which satisfies

$$
    𝔼\left\vert Z _ {n}\right\vert^{\delta}=O\left(a _ {n}\right)
$$

for some sequence $a _ {n}$ and ${\delta\gt0}$ then

$$
    Z _ {n}=O _ {p}\left(a _ {n}^{1 / \delta}\right) .
$$

Similarly, $𝔼\left\vert Z _ {n}\right\vert^{\delta}=o\left(a _ {n}\right)$ implies $Z _ {n}=o _ {p}\left(a _ {n}^{1 / \delta}\right)$.

**Proof.**
The assumptions imply that there is some $M\lt\infty$ such that $𝔼\left\vert Z _ {n}\right\vert^{\delta} \leq M a _ {n}$ for all $n$. For any ${\epsilon\gt0}$ set $B=\left(\frac{M}{\epsilon}\right)^{1 / \delta}$. Then using Markov's inequality (7.3)

$$
    ℙ\left[a _ {n}^{-1 / \delta}\left\vert Z _ {n}\right\vert\gt B\right]=ℙ\left[\left\vert Z _ {n}\right\vert^{\delta}\gt\frac{M a _ {n}}{\epsilon}\right] \leq \frac{\epsilon}{M a _ {n}} 𝔼\left\vert Z _ {n}\right\vert^{\delta} \leq \epsilon
$$

as required.

**Note (printed slip).** The proof cites "Markov's inequality (7.3)". The number is that of Theorem 7.3 (Markov's Inequality), not of equation (7.3), which in Chapter 7 is a bound on the variance of the sample mean.

**Note (addendum).** Mathematical completion: Assume $a _ n \gt 0$ for all $n \ge 1$ (or for all $n \ge N _ 0$) so that $a _ n^{1/\delta} \gt 0$ and $a _ n^{-1/\delta} \gt 0$ are well-defined positive real powers for arbitrary ${\delta \gt 0}$ (cf. `hansen_2022_econometrics :: Theorem 6.11`, van der Vaart (1998, Example 2.6), and Bass (2024, Proposition 21.36)). In the printed proof of the $O(a _ n)$ claim, take $M \in (0, \infty)$ strictly positive (e.g., replacing $M$ by $\max(M, 1) \gt 0$ when $𝔼\vert Z _ n\vert^\delta = 0$) so that $B = (M/\epsilon)^{1/\delta} \gt 0$ and the threshold $Ma _ n / \epsilon \gt 0$ in Markov's inequality (`Theorem 7.3`) does not divide by zero. For the omitted proof of the $\text{little-}o$ claim: suppose $a _ n \gt 0$ and $𝔼\vert Z _ n\vert^\delta = o(a _ n)$, i.e., $a _ n^{-1}𝔼\vert Z _ n\vert^\delta \to 0$ as $n \to \infty$. Fix any ${\eta \gt 0}$; since ${\delta \gt 0}$ and $a _ n \gt 0$, strict monotonicity of $u \mapsto u^\delta$ on $[0, \infty)$ gives $\lbrace a _ n^{-1/\delta}\vert Z _ n\vert \gt \eta\rbrace = \lbrace\vert Z _ n\vert^\delta \gt \eta^\delta a _ n\rbrace$ with $\eta^\delta a _ n \gt 0$, so `Theorem 7.3` yields $ℙ(a _ n^{-1/\delta}\vert Z _ n\vert \gt \eta) \le \eta^{-\delta}a _ n^{-1}𝔼\vert Z _ n\vert^\delta \to 0$ as $n \to \infty$, proving $a _ n^{-1/\delta}Z _ n = o _ p(1)$ and $Z _ n = o _ p(a _ n^{1/\delta})$. Both assertions extend verbatim to random vectors $Z _ n \in ℝ^k$ on replacing $\vert Z _ n\vert$ with $\Vert Z _ n\Vert$, whereas the converses fail without uniform integrability (for $ℙ(Z _ n = n) = 1/n$ and $ℙ(Z _ n = 0) = 1 - 1/n$, $Z _ n = o _ p(1)$ yet $𝔼\vert Z _ n\vert^\delta = n^{\delta - 1} \not\to 0$ for all ${\delta \ge 1}$).

**Note.** The displayed proof treats the big-O assertion. The little-o assertion follows the word “Similarly” in the statement. Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 392-404; proof lines 406-412; manuscript p. 174.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L194-L210). Also: [`theorem_8_12_part1`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L167-L178), [`theorem_8_12_part2`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L180-L192), [`theorem_8_12_bochner`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L212-L247)

---

### Result (8.14 sums and products of stochastic orders)

**Depends on:** Definition (8.14 little o in probability), Definition (8.14 boundedness in probability), Theorem 8.6, Theorem 8.7

**Regime.** Random sequences of the indicated stochastic orders, no moment condition.

**Delivers.** Stochastic orders for sums and products of vanishing and bounded sequences.

**Statement.**
For example,

$$
    \begin{aligned}
    o _ {p}(1)+o _ {p}(1) & =o _ {p}(1) \cr
    o _ {p}(1)+O _ {p}(1) & =O _ {p}(1) \cr
    O _ {p}(1)+O _ {p}(1) & =O _ {p}(1) \cr
    o _ {p}(1) o _ {p}(1) & =o _ {p}(1) \cr
    o _ {p}(1) O _ {p}(1) & =o _ {p}(1) \cr
    O _ {p}(1) O _ {p}(1) & =O _ {p}(1) .
    \end{aligned}
$$

**Proof.**
There are many simple rules for manipulating $o _ {p}(1)$ and $O _ {p}(1)$ sequences which can be deduced from the continuous mapping theorem or Slutsky's Theorem.

**Note (addendum).** Mathematical completion (union-bound proofs and Prohorov subsequential justification of all six rules): Assume for each $n \ge 1$ that the paired sequences $X _ n, Y _ n$ are defined on a common probability space $(\Omega _ n, ℱ _ n, ℙ _ n)$ with conformable dimensions and submultiplicative norms ($\Vert X _ n + Y _ n\Vert \le \Vert X _ n\Vert + \Vert Y _ n\Vert$, $\Vert X _ n Y _ n\Vert \le \Vert X _ n\Vert\thinspace\Vert Y _ n\Vert$; cf. `hansen_2022_econometrics :: Result (6.7 stochastic order arithmetic)`). Contrary to the preceding prose sentence, the four identities involving $O _ p(1)$ cannot be deduced by applying `Theorem 8.6` or `Theorem 8.7` directly to the full sequence because an $O _ p(1)$ sequence need not converge in distribution (e.g., $Y _ n = (-1)^n$). Instead, they hold both by elementary union bounds and via Prohorov's subsequential compactness theorem: (1) *Direct union-bound proofs*: Given $X _ n = O _ p(1)$, $Y _ n = O _ p(1)$, and ${\epsilon \gt 0}$, pick $M _ 1, M _ 2 \in (0, \infty)$ with $\limsup _ {n \to \infty}ℙ(\Vert X _ n\Vert \gt M _ 1) \le \epsilon/2$ and $\limsup _ {n \to \infty}ℙ(\Vert Y _ n\Vert \gt M _ 2) \le \epsilon/2$; since $\lbrace\Vert X _ n + Y _ n\Vert \gt M _ 1 + M _ 2\rbrace$ and $\lbrace\Vert X _ n Y _ n\Vert \gt M _ 1 M _ 2\rbrace$ lie inside $\lbrace\Vert X _ n\Vert \gt M _ 1\rbrace \cup \lbrace\Vert Y _ n\Vert \gt M _ 2\rbrace$, subadditivity gives $\limsup _ {n \to \infty}ℙ(\Vert X _ n + Y _ n\Vert \gt M _ 1 + M _ 2) \le \epsilon$ and $\limsup _ {n \to \infty}ℙ(\Vert X _ n Y _ n\Vert \gt M _ 1 M _ 2) \le \epsilon$, proving $O _ p(1) + O _ p(1) = O _ p(1)$ and $O _ p(1)O _ p(1) = O _ p(1)$ (and hence $o _ p(1) + O _ p(1) = O _ p(1)$ via $o _ p(1) \subseteq O _ p(1)$ from `Result (8.14 comparison of stochastic orders)`). If $X _ n = o _ p(1)$ and $Y _ n = O _ p(1)$, for any ${\delta, \epsilon \gt 0}$ pick $M _ \epsilon \gt 0$ with $\limsup _ {n \to \infty}ℙ(\Vert Y _ n\Vert \gt M _ \epsilon) \le \epsilon$; then $\lbrace\Vert X _ n Y _ n\Vert \gt \delta\rbrace \subseteq \lbrace\Vert X _ n\Vert \gt \delta/M _ \epsilon\rbrace \cup \lbrace\Vert Y _ n\Vert \gt M _ \epsilon\rbrace$ gives $\limsup _ {n \to \infty}ℙ(\Vert X _ n Y _ n\Vert \gt \delta) \le 0 + \epsilon = \epsilon$ for all ${\epsilon \gt 0}$, proving $o _ p(1)O _ p(1) = o _ p(1)$ (and $o _ p(1)o _ p(1) = o _ p(1)$, while $o _ p(1) + o _ p(1) = o _ p(1)$ follows from $\lbrace\Vert X _ n + Y _ n\Vert \gt \delta\rbrace \subseteq \lbrace\Vert X _ n\Vert \gt \delta/2\rbrace \cup \lbrace\Vert Y _ n\Vert \gt \delta/2\rbrace$ or `Theorem 8.7` at $Z = c = 0$). (2) *Prohorov + CMT/Slutsky route*: By van der Vaart (1998, Theorem 2.4), Billingsley (1999, Theorem 5.1), and Billingsley (1999, Theorem 5.2), $X _ n = O _ p(1)$ and $Y _ n = O _ p(1)$ imply $(X _ n, Y _ n)$ is uniformly tight, so every subsequence $(n _ m)$ admits a further subsequence $(n _ {m _ j})$ with $(X _ {n _ {m _ j}}, Y _ {n _ {m _ j}}) \xrightarrow{d} (X, Y)$; applying `Theorem 8.6` gives $X _ {n _ {m _ j}} + Y _ {n _ {m _ j}} \xrightarrow{d} X + Y$ and $X _ {n _ {m _ j}}Y _ {n _ {m _ j}} \xrightarrow{d} XY$ (and if $X _ n = o _ p(1)$, `Theorem 8.7` gives $X _ {n _ {m _ j}}Y _ {n _ {m _ j}} \xrightarrow{p} 0$, whence $X _ n Y _ n \xrightarrow{p} 0$), so Prohorov's converse yields $X _ n + Y _ n = O _ p(1)$ and $X _ n Y _ n = O _ p(1)$ (with general rate rules $O _ p(a _ n)O _ p(b _ n) = O _ p(a _ n b _ n)$ and $o _ p(a _ n)O _ p(b _ n) = o _ p(a _ n b _ n)$ for $a _ n, b _ n \ne 0$).

**Note.** The sentence preceding the six identities attributes them to continuous mapping or Slutsky’s theorem and gives no further derivation. Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 415-426; proof lines 414-414; manuscript p. 174.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L309-L341). Also: [`result_8_14_sums_products_stochastic_orders_part1`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L249-L257), [`result_8_14_sums_products_stochastic_orders_part6`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L299-L307)

---

[Previous part](part_01.md) · End of [`ch08`](../ch08.md)
