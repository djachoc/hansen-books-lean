[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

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
