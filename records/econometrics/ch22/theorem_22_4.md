[Econometrics: records](../README.md) / [`ch22`](README.md)

### Theorem 22.4

**Depends on:** Definition (22.1 m-estimator and criterion function), Definition (22.3 population criterion and identification), Theorem 22.1, Definition (22.6 score functions), Definition (22.6 score covariance matrix), Definition (22.6 expected Hessian matrix), hansen_2022_probabilitystatistics :: Theorem 18.5, hansen_2022_probabilitystatistics :: Definition 18.7

**Regime.** i.i.d. observations (used in the proof via the multivariate CLT and empirical-process equicontinuity); $𝔼\Vert\psi(Y, X, \theta _ 0)\Vert^2 \lt \infty$; $𝑸 \gt 0$ with $𝑸(\theta)$ continuous on neighborhood $𝒩$ of interior $\theta _ 0 \in \Theta$; local $L^2$-Lipschitz score with $𝔼[B(Y, X)^2] \lt \infty$; inherited: Theorem 22.1.

**Delivers.** Asymptotic normality $\sqrt{n}(\widehat{\theta} - \theta _ 0) \xrightarrow{d} \mathrm{N}(0, 𝑽)$ with sandwich covariance matrix $𝑽 = 𝑸^{-1}\Omega 𝑸^{-1}$.

**Statement.**
**Theorem 22.4** Assume the conditions of Theorem 22.1 hold, plus

1. $𝔼\left\Vert\psi\left(Y, X, \theta _ {0}\right)\right\Vert^{2}\lt\infty$.
2. $𝑸\gt0$.
3. $𝑸(\theta)$ is continuous in $\theta \in 𝒩$.
4. For all $\theta _ {1}, \theta _ {2} \in 𝒩,\left\Vert\psi\left(Y, X, \theta _ {1}\right)-\psi\left(Y, X, \theta _ {2}\right)\right\Vert \leq B(Y, X)\left\Vert\theta _ {1}-\theta _ {2}\right\Vert$ where $𝔼\left[B(Y, X)^{2}\right]\lt\infty$.
5. $\theta _ {0}$ is in the interior of $\Theta$.
Then as $n \rightarrow \infty, \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right) \xrightarrow[d]{ } \mathrm{N}(0, 𝑽)$ where $𝑽=𝑸^{-1} \Omega 𝑸^{-1}$.

**Referenced equations:**

$$
    0=\psi\left(\theta _ {0}\right)=𝔼\left[\psi\left(Y, X, \theta _ {0}\right)\right] . \qquad (22.3)
$$

**Proof.**
Expanding the population first-order condition $0=\psi\left(\theta _ {0}\right)$ around $\theta=\widehat{\theta}$ using the mean value theorem we find

$$
    0=\psi(\widehat{\theta})+𝑸\left(\theta _ {n}^{\ast}\right)\left(\theta _ {0}-\widehat{\theta}\right)
$$

where $\theta _ {n}^{\ast}$ is intermediate ${ }^{3}$ between $\theta _ {0}$ and $\widehat{\theta}$. Solving, we find

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right)=𝑸\left(\theta _ {n}^{\ast}\right)^{-1} \sqrt{n} \psi(\widehat{\theta}) .
$$

The assumption that $\psi(\theta)$ is continuously differentiable means that $𝑸(\theta)$ is continuous in $𝒩$. Since $\theta _ {n}^{\ast}$ is intermediate between $\theta _ {0}$ and $\widehat{\theta}$ and the latter converges in probability to $\theta _ {0}$, it follows that $\theta _ {n}^{\ast}$ converges in probability to $\theta _ {0}$ as well. Thus by the continuous mapping theorem $𝑸\left(\theta _ {n}^{\ast}\right) \xrightarrow[p]{ } 𝑸\left(\theta _ {0}\right)=𝑸$.

We next examine the asymptotic distribution of $\sqrt{n} \psi(\widehat{\theta})$. Define

$$
    v _ {n}(\theta)=\sqrt{n}\left(\bar{\psi} _ {n}(\theta)-\psi(\theta)\right) .
$$

An implication of the sample first-order condition $\psi _ {n}(\widehat{\theta})=0$ is

$$
    \sqrt{n} \psi(\widehat{\theta})=\sqrt{n}\left(\psi(\widehat{\theta})-\psi _ {n}(\widehat{\theta})\right)=-v _ {n}(\widehat{\theta})=-v _ {n}\left(\theta _ {0}\right)+r _ {n}
$$

where $r _ {n}=v _ {n}\left(\theta _ {0}\right)-v _ {n}(\widehat{\theta})$.

Since $\psi _ {i}$ is mean zero (see (22.3)) and has a finite covariance matrix $\Omega$ by assumption it satisfies the multivariate central limit theorem. Thus

$$
    \sqrt{n} \psi _ {n}(\theta)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} \psi _ {i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Omega) .
$$

The final step is to show that $r _ {n}=o _ {p}(1)$. Pick any ${\eta\gt0}$ and ${\epsilon\gt0}$. As shown by Theorem 18.5 of *Probability and Statistics for Economists*, Assumption 4 implies that $v _ {n}(\theta)$ is asymptotically equicontinuous, which means that (see Definition 18.7 in *Probability and Statistics for Economists*) given $\epsilon$ and $\eta$ there is a ${\delta\gt0}$ such that

$$
    \limsup _ {n \rightarrow \infty} ℙ\left[\sup _ {\left\Vert\theta-\theta _ {0}\right\Vert \leq \delta}\left\Vert v _ {n}\left(\theta _ {0}\right)-v _ {n}(\theta)\right\Vert\gt\eta\right] \leq \epsilon . \qquad (22.6)
$$

Theorem 22.1 implies that $\widehat{\theta} \xrightarrow[p]{ } \theta _ {0}$ or

$$
    \limsup _ {n \rightarrow \infty} ℙ\left[\left\Vert\widehat{\theta}-\theta _ {0}\right\Vert\gt\delta\right] \leq \epsilon . \qquad (22.7)
$$

We calculate that

$$
    \begin{aligned}
    \limsup _ {n \rightarrow \infty} ℙ\left[r _ {n}\gt\eta\right] & \leq \limsup _ {n \rightarrow \infty} ℙ\left[\left\Vert v _ {n}\left(\theta _ {0}\right)-v _ {n}(\widehat{\theta})\right\Vert\gt\eta,\left\Vert\widehat{\theta}-\theta _ {0}\right\Vert \leq \delta\right]+\limsup _ {n \rightarrow \infty} ℙ\left[\left\Vert\widehat{\theta}-\theta _ {0}\right\Vert\gt\delta\right] \cr
    & \leq \limsup _ {n \rightarrow \infty} ℙ\left[\sup _ {\left\Vert\theta-\theta _ {0}\right\Vert \leq \delta}\left\Vert v _ {n}\left(\theta _ {0}\right)-v _ {n}(\theta)\right\Vert\gt\eta\right]+\epsilon \leq 2 \epsilon .
    \end{aligned}
$$

The second inequality is (22.7) and the final inequality is (22.6). Since $\eta$ and $\epsilon$ are arbitrary we deduce that $r _ {n}=o _ {p}(1)$. We conclude that

$$
    \sqrt{n} \psi(\widehat{\theta})=-v _ {n}\left(\theta _ {0}\right)+r _ {n} \xrightarrow[d]{ } \mathrm{N}(0, \Omega) .
$$

Together, we have shown that

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right)=𝑸\left(\theta _ {n}^{\ast}\right)^{-1} \sqrt{n} \psi(\widehat{\theta}) \underset{d}{\longrightarrow} 𝑸^{-1} \mathrm{\nobreakspace N}(0, \Omega) \sim \mathrm{N}\left(0, 𝑸^{-1} \Omega 𝑸^{-1}\right)
$$

as claimed.

**Note (printed slip).** In the proof, after defining $v _ n(\theta) = \sqrt{n}(\bar{\psi} _ n(\theta) - \psi(\theta))$, the text omits the overbar in $\psi _ n(\widehat{\theta}) = 0$ and $\sqrt{n}(\psi(\widehat{\theta}) - \psi _ n(\widehat{\theta}))$, and prints $\sqrt{n}\psi _ n(\theta)$ on the left-hand side of the central limit display for $\frac{1}{\sqrt{n}}\sum _ {i=1}^n \psi _ i$. Read $\bar{\psi} _ n(\widehat{\theta})$ and $\sqrt{n}\bar{\psi} _ n(\theta _ 0) = v _ n(\theta _ 0)$.

**Note (printed slip).** In the probability bound for $r _ n = v _ n(\theta _ 0) - v _ n(\widehat{\theta})$ near the end of the proof, the left-hand side prints $ℙ[r _ n \gt \eta]$ for the vector remainder $r _ n$, whereas the right-hand side bounds the Euclidean norm $\Vert v _ n(\theta _ 0) - v _ n(\widehat{\theta})\Vert \gt \eta$. Read $ℙ[\Vert r _ n\Vert \gt \eta]$.

**Note (addendum).** Mathematical completion: Making both the statement and proof completely rigorous requires four explicit items: (1) *Implicit hypotheses*: Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d., $𝒩 \subset \mathop{\mathrm{int}}\nolimits(\Theta)$ is an open neighborhood of $\theta _ {0}$ on which $S$ is $C^{2}$, $\psi(\theta) = 𝔼[\psi(Y, X, \theta)]$ holds for all $\theta \in 𝒩$ (when $\rho(Y, X, \cdot) \in C^{1}(𝒩)$ on a convex ball $B(\theta _ {0}, r _ {0}) \subset 𝒩$, Conditions 1 and 4 imply $\sup _ {\theta \in B(\theta _ {0}, r _ {0})}\Vert\psi(Y, X, \theta)\Vert \le \Vert\psi(Y, X, \theta _ {0})\Vert + r _ {0}B(Y, X) \in L^{2} \subset L^{1}$, justifying $\psi(\theta) = 𝔼[\psi(Y, X, \theta)]$ by DCT), and the sample score satisfies the approximate first-order condition $\sqrt{n}\bar{\psi} _ {n}(\widehat{\theta}) = o _ {p}(1)$ (which holds with $\bar{\psi} _ {n}(\widehat{\theta}) = 0$ on $\lbrace\widehat{\theta} \in B(\theta _ {0}, r _ {0})\rbrace$ whenever each $\rho _ {i}$ is differentiable on $B(\theta _ {0}, r _ {0})$, an event of probability tending to ${1}$ since $\widehat{\theta} \xrightarrow{p} \theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta){}$). (2) *Row-wise Mean Value Theorem*: Fix a convex open ball $B(\theta _ {0}, r _ {0}) \subset 𝒩$; on $E _ {n} := \lbrace\widehat{\theta} \in B(\theta _ {0}, r _ {0})\rbrace$, applying the scalar Mean Value Theorem separately to each coordinate $\psi _ {j} : B(\theta _ {0}, r _ {0}) \to ℝ$ ($j = 1, \dots, k$) gives $0 = \psi _ {j}(\theta _ {0}) = \psi _ {j}(\widehat{\theta}) + \nabla\psi _ {j}(\theta _ {n,j}^{\ast})^{\prime}(\theta _ {0} - \widehat{\theta})$ for distinct segment points $\theta _ {n,j}^{\ast} = \widehat{\theta} + t _ {n,j}(\theta _ {0} - \widehat{\theta})$ ($t _ {n,j} \in [0, 1]$). Stacking the $k$ rows forms the matrix $\widetilde{𝑸} _ {n}$ whose $j$-th row is row $j$ of $𝑸(\theta _ {n,j}^{\ast})$; since $\Vert\theta _ {n,j}^{\ast} - \theta _ {0}\Vert \le \Vert\widehat{\theta} - \theta _ {0}\Vert \xrightarrow{p} 0$, Condition 3 and `Theorem 6.6` yield $\widetilde{𝑸} _ {n} \xrightarrow{p} 𝑸$ entrywise. (3) *Invertibility w.p.a. 1*: Because $𝑸 \gt 0$ (Condition 2) is symmetric positive definite ($\det(𝑸) \gt 0$) and $A \mapsto A^{-1}$ is continuous on the open set $\lbrace\det(A) \ne 0\rbrace$, $ℙ(E _ {n} \cap \lbrace\det(\widetilde{𝑸} _ {n}) \ne 0\rbrace) \to 1$ and $\widetilde{𝑸} _ {n}^{-1} \xrightarrow{p} 𝑸^{-1} = (𝑸^{-1})^{\prime}$. (4) *Joint limit*: Combining $\sqrt{n}\psi(\widehat{\theta}) = -v _ {n}(\widehat{\theta}) + \sqrt{n}\bar{\psi} _ {n}(\widehat{\theta}) = -v _ {n}(\theta _ {0}) + r _ {n} + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, \Omega)$ (since $-\mathrm{N}(0, \Omega) \stackrel{d}{=} \mathrm{N}(0, \Omega)$ and $\Vert r _ {n}\Vert = o _ {p}(1)$ by `hansen_2022_probabilitystatistics :: Theorem 18.5`) with $\widetilde{𝑸} _ {n}^{-1} \xrightarrow{p} 𝑸^{-1}$ via `Theorem 6.7` (Slutsky/CMT) yields $\sqrt{n}(\widehat{\theta} - \theta _ {0}) = \widetilde{𝑸} _ {n}^{-1}\sqrt{n}\psi(\widehat{\theta}) + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, 𝑸^{-1}\Omega 𝑸^{-1})$.

**Note.** For correctly specified maximum likelihood estimation, $𝑸 = \Omega$ so the asymptotic covariance matrix simplifies to $𝑽 = 𝑸^{-1} = \Omega^{-1}$. Footnote 3 notes that because $\psi(\widehat{\theta})$ is a vector, the mean-value expansion $0 = \psi(\widehat{\theta}) + 𝑸(\theta _ n^\ast)(\theta _ 0 - \widehat{\theta})$ is applied element by element so the intermediate point $\theta _ n^\ast$ varies across rows of $𝑸(\theta _ n^\ast)$, without affecting the conclusion. Section 22.6 Asymptotic Distribution. Source passage: Ch_22/Ch_22.md, lines 209-216; proof lines 329-396; manuscript p. 766.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch22/MEstimators.lean#L761-L887)
