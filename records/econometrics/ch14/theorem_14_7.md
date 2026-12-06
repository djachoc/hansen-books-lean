[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.7

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Theorem 14.8

**Regime.** strictly stationary and ergodic scalar Y_t in R with E[Y^2] < infty

**Delivers.** Cesaro mean of autocovariances n^{-1} sum\_{ell=1}^n cov(Y_t, Y\_{t+ell}) converges to 0

**Statement.**
**Theorem 14.7** If $Y _ {t} \in ℝ$ is strictly stationary, ergodic, and $𝔼\left[Y^{2}\right]\lt\infty$, then

$$
    \lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {\ell=1}^{n} \mathop{\mathrm{cov}}\nolimits\left(Y _ {t}, Y _ {t+\ell}\right)=0 . \qquad (14.4)
$$

**Proof.**
Suppose $Y _ {t}$ is discrete with support on $\left(\tau _ {1}, \ldots, \tau _ {N}\right)$ and without loss of generality assume $𝔼\left[Y _ {t}\right]=0$. Then by Theorem 14.8

$$
    \begin{aligned}
    \lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {\ell=1}^{n} \mathop{\mathrm{cov}}\nolimits\left(Y _ {t}, Y _ {t+\ell}\right) & =\lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {\ell=1}^{n} 𝔼\left[Y _ {t} Y _ {t+\ell}\right] \cr
    & =\lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {\ell=1}^{n} \sum _ {j=1}^{N} \sum _ {k=1}^{N} \tau _ {j} \tau _ {k} ℙ\left[Y _ {t}=\tau _ {j}, Y _ {t+\ell}=\tau _ {k}\right] \cr
    & =\sum _ {j=1}^{N} \sum _ {k=1}^{N} \tau _ {j} \tau _ {k} \lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {\ell=1}^{n} ℙ\left[Y _ {t}=\tau _ {j}, Y _ {t+\ell}=\tau _ {k}\right] \cr
    & =\sum _ {j=1}^{N} \sum _ {k=1}^{N} \tau _ {j} \tau _ {k} ℙ\left[y _ {t}=\tau _ {j}\right] ℙ\left[Y _ {t+\ell}=\tau _ {k}\right] \cr
    & =𝔼\left[Y _ {t}\right] 𝔼\left[Y _ {t+\ell}\right] \cr
    & =0 .
    \end{aligned}
$$

which is (14.4). This can be extended to the case of continuous distributions using the monotone convergence theorem. See Corollary 14.8 of Davidson (1994).

**Note (printed slip).** In the proof, the fourth line of the aligned display prints lowercase $y _ {t}$ in $ℙ[y _ {t}=\tau _ {j}]$; read $Y _ {t}$.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.7): Note first a citation numbering typo in the source: "Corollary 14.8 of Davidson (1994)" refers to Davidson (1994, Corollary 13.14) in Chapter 13 (similarly `Theorem 14.8` below corresponds to Davidson (1994, Theorem 13.13)). Second, to avoid applying the Monotone Convergence Theorem directly to signed/indefinite products where the monotonicity direction breaks down on mixed-sign terms, complete the approximation in $L^2(\Omega, ℱ, ℙ)$ as follows. Assume $(Y _ t) _ {t \in ℤ}$ is strictly stationary and ergodic in $ℝ^m$ and $g, h : (ℝ^m)^{\ell+1} \to ℝ$ are Borel measurable with $𝔼[g(Y _ 0, \dots, Y _ \ell)^2] \lt \infty$ and $𝔼[h(Y _ 0, \dots, Y _ \ell)^2] \lt \infty$. Set $U _ t := g(Y _ t, \dots, Y _ {t-\ell})$ and $V _ t := h(Y _ t, \dots, Y _ {t-\ell})$, which belong to $L^2(\Omega, \sigma(Y _ s : s \in ℤ), ℙ)$ with $\Vert U _ t\Vert _ {L^2} = \Vert U _ 0\Vert _ {L^2}$ and $\Vert V _ t\Vert _ {L^2} = \Vert V _ 0\Vert _ {L^2}$ by strict stationarity (`Theorem 14.2`). For any two simple functions $U^{(M)} = \sum _ {i=1}^{p} a _ i \mathbb{1} _ {A _ i}$ and $V^{(M)} = \sum _ {j=1}^{q} b _ j \mathbb{1} _ {B _ j}$ with $A _ i, B _ j \in \sigma(Y _ 0, \dots, Y _ {-\ell})$, denoting the Koopman shift operator on $L^2(\Omega, \sigma(Y _ s : s \in ℤ), ℙ)$ by $(S^k \mathbb{1} _ A)(\omega) := \mathbb{1} _ {T^{-k}(A)}(Y(\omega))$ (an $L^2$-isometry by strict stationarity), bilinearity and `Theorem 14.8` give $\frac{1}{n}\sum _ {k=1}^n 𝔼[U^{(M)} S^{-k} V^{(M)}] = \sum _ {i=1}^p \sum _ {j=1}^q a _ i b _ j \big(\frac{1}{n}\sum _ {k=1}^n ℙ(A _ i \cap T^{k}(B _ j))\big) \to \sum _ {i=1}^p \sum _ {j=1}^q a _ i b _ j ℙ(A _ i)ℙ(B _ j) = 𝔼[U^{(M)}]𝔼[V^{(M)}]$ (using $ℙ(T^{-k}(A _ i) \cap B _ j) = ℙ(A _ i \cap T^k(B _ j))$ by shift-invariance of $ℙ _ Y$). Given ${\epsilon \gt 0}$, since simple functions in $L^2(\Omega, \sigma(Y _ 0, \dots, Y _ {-\ell}), ℙ)$ are dense (Bass (2024, Exercise 15.2)), choose $U^{(M)}, V^{(M)}$ with $\Vert U _ 0 - U^{(M)}\Vert _ {L^2} \lt \epsilon$ and $\Vert V _ 0 - V^{(M)}\Vert _ {L^2} \lt \epsilon$. By Cauchy-Schwarz and the isometric property $\Vert S^{-k}W\Vert _ {L^2} = \Vert W\Vert _ {L^2}$, uniformly across all $k \ge 1$ we have $\vert 𝔼[U _ t V _ {t-k}] - 𝔼[U^{(M)} S^{-k} V^{(M)}]\vert \le \Vert U _ 0 - U^{(M)}\Vert _ {L^2}\Vert V _ 0\Vert _ {L^2} + \Vert U^{(M)}\Vert _ {L^2}\Vert V _ 0 - V^{(M)}\Vert _ {L^2} \le \epsilon(\Vert V _ 0\Vert _ {L^2} + \Vert U _ 0\Vert _ {L^2} + \epsilon)$, and the identical bound holds for $\vert 𝔼[U _ 0]𝔼[V _ 0] - 𝔼[U^{(M)}]𝔼[V^{(M)}]\vert$. Averaging over $k = 1, \dots, n$, taking $\limsup _ {n \to \infty}$, and letting ${\epsilon \downarrow 0}$ yields $\lim _ {n \to \infty} \frac{1}{n}\sum _ {k=1}^n 𝔼[U _ t V _ {t-k}] = 𝔼[U _ 0]𝔼[V _ 0]$.

**Note.** The proof in Section 14.47 establishes the finite-support discrete case via Theorem 14.8 and cites Corollary 14.8 of Davidson (1994) for extension to continuous distributions. Section 14.7 Ergodicity. Source passage: Ch_14/Ch_14.md, lines 212-216; proof lines 2232-2245; manuscript p. 451.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/ErgodicAverages.lean#L75-L141)
