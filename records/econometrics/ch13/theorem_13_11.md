[Econometrics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.11

**Depends on:** Definition (13.16 nonlinearly constrained GMM estimator), Theorem 13.3, Theorem 13.9, Theorem 13.10, Assumption 12.2, Assumption 8.3, Theorem 8.10

**Regime.** i.i.d. linear IV observations under Assumption 12.2 with true continuously differentiable nonlinear constraint r(beta) = 0 and full-rank Jacobian under Assumption 8.3, for general positive definite W or W = Omega_hat^{-1}, inherited: Assumption 12.2, Assumption 8.3

**Delivers.** Asymptotic normality of the nonlinearly constrained GMM estimator (13.23) with covariance matrix (13.18) in general and (13.20) under the efficient weight matrix.

**Statement.**
**Theorem 13.11** Under Assumptions 12.2 and 8.3, for the constrained GMM estimator (13.23), $\sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\beta\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\mathrm{cgmm}}\right)$ as $n \rightarrow \infty$, where $𝑽 _ {\mathrm{cgmm}}$ equals (13.18). If $𝑾=\widehat{\Omega}^{-1}$, then $𝑽 _ {\text {cgmm }}$ equals (13.20).

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\underset{r(\beta)=0}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) . \qquad (13.23)
$$

$$
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\beta\right)=\left(𝑰 _ {k}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right) . \qquad (13.17)
$$

$$
    \begin{aligned}
    𝑽 _ {\mathrm{cgmm}} & =𝑽 _ {\beta}-\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta}  \qquad (13.18)\cr
    & -𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} \cr
    & +\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} .
    \end{aligned}
$$

$$
    𝑽 _ {\mathrm{cgmm}}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} . \qquad (13.20)
$$

**Proof.**
For the asymptotic distribution assume that the restriction $r(\beta)=0$ is true. Using the same methods as in the proof of Theorem 8.10 we can show that (13.17) approximately holds in the sense that

$$
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\beta\right)=\left(𝑰 _ {k}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right)+o _ {p}(1)
$$

where $𝑹=\frac{\partial}{\partial \beta} r(\beta)^{\prime}$. Thus the asymptotic distribution of the constrained estimator takes the same form as in the linear case.

**Note (addendum).** Mathematical completion (self-contained proof of consistency and asymptotic normality under nonlinear constraints): Assume `Assumption 12.2`, symmetric weight matrix $\widetilde{𝑾}$ satisfying $c _ {n}\widetilde{𝑾} \xrightarrow{p} 𝑾 \gt 0$ (rescale $c _ {n} = 1$ without loss of generality), and `Assumption 8.3` ($r(\beta) = 0$, $r$ continuous on $ℝ^{k}$ so $B _ {r} := \lbrace b \in ℝ^{k} : r(b) = 0\rbrace$ is closed, $r \in C^{1}(B(\beta, \delta _ {0}))$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ with $1 \le q \le k$ for $𝑹 = \frac{\partial}{\partial\beta}r(\beta)^{\prime}$). (1) *Consistency and* $\sqrt{n}$*-tightness without compactness*: Let $\widehat{\beta} _ {\ast} := (𝑿^{\prime}𝒁\widetilde{𝑾}𝒁^{\prime}𝑿)^{-1}(𝑿^{\prime}𝒁\widetilde{𝑾}𝒁^{\prime}𝒀)$ be the unconstrained GMM estimator using the same weight $\widetilde{𝑾}$ (so $\widehat{\beta} _ {\ast} - \beta = (𝑸^{\prime}𝑾𝑸)^{-1}𝑸^{\prime}𝑾(n^{-1}𝒁^{\prime}𝒆) + o _ {p}(n^{-1/2}) = O _ {p}(n^{-1/2})$ by `Theorem 13.3`) and set $\widetilde{𝑴} _ {n} := \widehat{𝑸}^{\prime}\widetilde{𝑾}\widehat{𝑸} \xrightarrow{p} 𝑴 := 𝑸^{\prime}𝑾𝑸 \gt 0$. By the orthogonal decomposition of `Theorem 13.1`, $n^{-1}(J(b) - J(\widehat{\beta} _ {\ast})) = (b - \widehat{\beta} _ {\ast})^{\prime}\widetilde{𝑴} _ {n}(b - \widehat{\beta} _ {\ast})$, so $\widehat{\beta} _ {\mathrm{cgmm}}$ minimizes $(b - \widehat{\beta} _ {\ast})^{\prime}\widetilde{𝑴} _ {n}(b - \widehat{\beta} _ {\ast})$ over $b \in B _ {r}$. With $\lambda _ {0} := \lambda _ {\min}(𝑴) \gt 0$ and $\Lambda _ {0} := \lambda _ {\max}(𝑴) \lt \infty$, on the w.p.a. 1 event $\lbrace\frac{1}{2}\lambda _ {0}𝑰 _ {k} \le \widetilde{𝑴} _ {n} \le 2\Lambda _ {0}𝑰 _ {k}\rbrace$, feasibility of the true $\beta \in B _ {r}$ gives $\frac{1}{2}\lambda _ {0}\Vert\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\ast}\Vert^{2} \le (\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\ast})^{\prime}\widetilde{𝑴} _ {n}(\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\ast}) \le (\beta - \widehat{\beta} _ {\ast})^{\prime}\widetilde{𝑴} _ {n}(\beta - \widehat{\beta} _ {\ast}) \le 2\Lambda _ {0}\Vert\widehat{\beta} _ {\ast} - \beta\Vert^{2}$, whence $\Vert\widehat{\beta} _ {\mathrm{cgmm}} - \beta\Vert \le (1 + 2\sqrt{\Lambda _ {0}/\lambda _ {0}})\Vert\widehat{\beta} _ {\ast} - \beta\Vert = O _ {p}(n^{-1/2}) = o _ {p}(1)$! (2) *KKT and coordinatewise MVT expansion*: Choose $\delta _ {1} \in (0, \delta _ {0}]$ so $\mathop{\mathrm{rank}}\nolimits(𝑹(b)) = q$ on $B(\beta, \delta _ {1})$. On $\lbrace\widehat{\beta} _ {\mathrm{cgmm}} \in B(\beta, \delta _ {1}),\thinspace \widetilde{𝑴} _ {n} \gt 0\rbrace$ (probability ${\to 1}$), Lagrange's theorem (Magnus and Neudecker (2019, Theorem 7.10)) yields $\widetilde{𝑴} _ {n}(\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\ast}) + \widehat{𝑹}\widetilde{\lambda} = 0$ ($\widehat{𝑹} := 𝑹(\widehat{\beta} _ {\mathrm{cgmm}}) \xrightarrow{p} 𝑹$), while coordinatewise MVT on $0 = r _ {j}(\widehat{\beta} _ {\mathrm{cgmm}}) - r _ {j}(\beta)$ ($j = 1, \dots, q$) gives $𝑹 _ {n}^{\ast\prime}(\widehat{\beta} _ {\mathrm{cgmm}} - \beta) = 0$ with segment-evaluated $𝑹 _ {n}^{\ast} \xrightarrow{p} 𝑹$. Since $𝑹 _ {n}^{\ast\prime}\widetilde{𝑴} _ {n}^{-1}\widehat{𝑹} \xrightarrow{p} 𝑹^{\prime}𝑴^{-1}𝑹 \gt 0$ is nonsingular w.p.a. 1, solving for $\widetilde{\lambda}$ yields $\sqrt{n}(\widehat{\beta} _ {\mathrm{cgmm}} - \beta) = (𝑰 _ {k} - \widetilde{𝑴} _ {n}^{-1}\widehat{𝑹}(𝑹 _ {n}^{\ast\prime}\widetilde{𝑴} _ {n}^{-1}\widehat{𝑹})^{-1}𝑹 _ {n}^{\ast\prime})\sqrt{n}(\widehat{\beta} _ {\ast} - \beta) = (𝑰 _ {k} - 𝑴^{-1}𝑹(𝑹^{\prime}𝑴^{-1}𝑹)^{-1}𝑹^{\prime})\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) + o _ {p}(1)$, reducing the limit to `Theorem 13.9` for general $𝑾$ and `Theorem 13.10` for $𝑾 = \widehat{\Omega}^{-1}$ (compare Newey and McFadden (1994, Result (the asymptotic distribution of the constrained GMM estimator)) for the efficient case; their Theorem 9.1 gives only consistency, under a compact parameter set).

**Note.** Section 13.16 states the first-order asymptotic linear expansion analogous to (13.17) by invoking the proof method of Theorem 8.10 immediately before the theorem. In the nonlinear case the covariance matrix is estimated using (13.21) with $𝑹$ replaced by $\widehat{𝑹} = \frac{\partial}{\partial \beta} r(\widehat{\beta} _ {\mathrm{cgmm}})^{\prime}$, and iterated restricted GMM uses $𝑾 = \widetilde{\Omega}^{-1}$ from (13.22). Because the argument reduces the limiting law to Theorems 13.9 and 13.10, it relies on Exercise 13.6, Exercise 13.7, Exercise 13.8, and Exercise 13.9, which are marked UNVERIFIED (exercises posed without solutions). Section 13.16 Nonlinear Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 492-492; proof lines 484-490; manuscript p. 426.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L3677-L3783). Also: [`theorem_13_11`](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L3620-L3675)
