[Econometrics: records](../README.md) / [`ch14`](../ch14.md) / part 3 of 9

### Definition (14.12 strong mixing and beta-mixing)

**Depends on:** Definition (14.9 information set and conditional expectation)

**Statement.**
Recalling the property (14.5) of ergodic sequences we can measure the dependence between two events $A$ and $B$ by the discrepancy

$$
    \alpha(A, B)=\vert ℙ[A \cap B]-ℙ[A] ℙ[B]\vert . \qquad (14.13)
$$

This equals 0 when $A$ and $B$ are independent and is positive otherwise. In general, $\alpha(A, B)$ can be used to measure the degree of dependence between the events $A$ and $B$.

Now consider the two information sets ( $\sigma$-fields)

$$
    \begin{aligned}
    ℱ _ {-\infty}^{t} & =\sigma\left(\ldots, Y _ {t-1}, Y _ {t}\right) \cr
    ℱ _ {t}^{\infty} & =\sigma\left(Y _ {t}, Y _ {t+1}, \ldots\right) .
    \end{aligned}
$$

The first is the history of the series up until period $t$ and the second is the history of the series starting in period $t$ and going forward. We then separate the information sets by $\ell$ periods, that is, take $ℱ _ {-\infty}^{t-\ell}$ and $ℱ _ {t}^{\infty}$. We can measure the degree of dependence between the information sets by taking all events in each and then taking the largest discrepancy (14.13). This is

$$
    \alpha(\ell)=\sup _ {A \in ℱ _ {-\infty}^{t-\ell}, B \in ℱ _ {t}^{\infty}} \alpha(A, B) .
$$

The constants $\alpha(\ell)$ are known as the **strong mixing coefficients**. We say that $Y _ {t}$ is **strong mixing** if $\alpha(\ell) \rightarrow 0$ as $\ell \rightarrow \infty$. This means that as the time separation increases between the information sets, the degree of dependence decreases, eventually reaching independence.

There are alternative measures of dependence beyond (14.13) and many have been proposed. Strong mixing is one of the weakest (and thus embraces a wide set of time series processes) but is insufficiently strong for some applications. Another popular dependence measure is known as **absolute regularity** or $\beta$**-mixing**. The $\beta$-mixing coefficients are

$$
    \beta(\ell)=\sup _ {A \in ℱ _ {t}^{\infty}} 𝔼\left\vert ℙ\left[A \mid ℱ _ {-\infty}^{t-\ell}\right]-ℙ[A]\right\vert .
$$

Absolute regularity is stronger than strong mixing in the sense that $\beta(\ell) \rightarrow 0$ implies $\alpha(\ell) \rightarrow 0$, and rate conditions for the $\beta$-mixing coefficients imply the same rates for the strong mixing coefficients.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {\ell=1}^{n} ℙ\left[A _ {\ell} \cap B\right]=ℙ[A] ℙ[B] . \qquad (14.5)
$$

**Note (addendum).** Mathematical completion: On $(\Omega, ℱ, ℙ)$, let $ℱ _ {-\infty}^{t-\ell} := \sigma(Y _ s : s \le t - \ell)$ and $ℱ _ t^\infty := \sigma(Y _ s : s \ge t)$ for ${\ell \ge 1}$. Two important measure-theoretic clarifications apply: (1) Under strict stationarity (`Definition 14.2`), $\alpha(t, \ell) := \sup _ {A \in ℱ _ t^\infty,\thinspace B \in ℱ _ {-\infty}^{t-\ell}} \vert ℙ(A \cap B) - ℙ(A)ℙ(B)\vert$ is independent of $t$, whereas for non-stationary processes one defines $\alpha(\ell) := \sup _ {t \in ℤ} \alpha(t, \ell)$ (Davidson (1994, Equation 14.1)); also, since $\vert ℙ(A \cap B) - ℙ(A)ℙ(B)\vert \le ℙ(A)(1 - ℙ(A)) \le \frac{1}{4}$ (evaluating on $B$ or $B^c$ shows $ℙ(A \cap B) - ℙ(A)ℙ(B) \le \min(ℙ(A), ℙ(B)) - ℙ(A)ℙ(B) \le ℙ(A)(1 - ℙ(A)) \le 1/4$), we always have $0 \le \alpha(\ell) \le 1/4$, and $\alpha(\ell + 1) \le \alpha(\ell)$ is monotonically non-increasing because $ℱ _ {-\infty}^{t-\ell-1} \subseteq ℱ _ {-\infty}^{t-\ell}$. (2) *Crucial quantifier order in* $\beta$*-mixing*: In the unnumbered display on p. 458, placing $\sup _ {A \in ℱ _ t^\infty}$ *outside* the expectation gives $\sup _ {A \in ℱ _ t^\infty} 𝔼\vert ℙ(A \mid ℱ _ {-\infty}^{t-\ell}) - ℙ(A)\vert = 2\sup _ {A \in ℱ _ t^\infty} \vert ℙ(A \cap B _ A^+) - ℙ(A)ℙ(B _ A^+)\vert \le 2\alpha(\ell)$ (where $B _ A^+ := \lbrace ℙ(A \mid ℱ _ {-\infty}^{t-\ell}) \ge ℙ(A)\rbrace \in ℱ _ {-\infty}^{t-\ell}$), which is *equivalent* to $\alpha(\ell)$ up to a factor of ${2}$! The true **absolute regularity ($\beta$-mixing) coefficient** of Volkonskii and Rozanov (1959) and Pham and Tran (1985, Section 1) places the supremum *inside* the expectation via regular conditional probabilities (or finite measurable partitions): $\beta(\ell) := \sup _ {t \in ℤ} \frac{1}{2}\sup \sum _ {i=1}^I \sum _ {j=1}^J \vert ℙ(A _ i \cap B _ j) - ℙ(A _ i)ℙ(B _ j)\vert = \sup _ {t \in ℤ} 𝔼\big[\mathop{\mathrm{ess\thinspace sup}}\nolimits _ {A \in ℱ _ t^\infty} \vert ℙ(A \mid ℱ _ {-\infty}^{t-\ell}) - ℙ(A)\vert\big]$, taken over finite $ℱ _ t^\infty$-partitions $\lbrace A _ i\rbrace$ and $ℱ _ {-\infty}^{t-\ell}$-partitions $\lbrace B _ j\rbrace$, which satisfies $2\alpha(\ell) \le \beta(\ell) \le 1$ (so $\beta(\ell) \to 0 \implies \alpha(\ell) \to 0$, matching Hansen's hierarchy that $\beta$-mixing is strictly stronger than strong mixing; meanwhile uniform $\phi$-mixing is even stronger and fails for Gaussian $\mathop{\mathrm{AR}}\nolimits(1)$, Davidson (1994, Example 14.8)).

**Note.** Section 14.12 Mixing. Source passage: Ch_14/Ch_14.md, lines 434-457, 465-471; manuscript p. 457-458.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Pham, Tuan D. and Lanh T. Tran (1985): “Some mixing properties of time series models,” *Stochastic Processes and their Applications*, 19, 297-303. · [DOI 10.1016/0304-4149(85)90031-6](https://doi.org/10.1016/0304-4149%2885%2990031-6) (3) Volkonskii, V. A. and Yu. A. Rozanov (1959): “Some limit theorems for random functions. I,” *Theory of Probability and Its Applications*, 4, 178-197. · [DOI 10.1137/1104015](https://doi.org/10.1137/1104015)

---

### Theorem 14.12

**Depends on:** Definition (14.12 strong mixing and beta-mixing)

**Regime.** process Y_t with strong mixing coefficients alpha_Y(ell); finite-lag transformation X_t = phi(Y_t, ..., Y\_{t-q}); no moment condition

**Delivers.** mixing bound alpha_X(ell) <= alpha_Y(ell - q) for ell >= q and preservation of mixing summation and rate conditions

**Statement.**
**Theorem 14.12** If $Y _ {t}$ has mixing coefficients $\alpha _ {Y}(\ell)$ and $X _ {t}=$ $\phi\left(Y _ {t}, Y _ {t-1}, Y _ {t-2}, \ldots, Y _ {t-q}\right)$ then $X _ {t}$ has mixing coefficients $\alpha _ {X}(\ell) \leq \alpha _ {Y}(\ell-q)$ (for $\ell \geq q$ ). The coefficients $\alpha _ {X}(\ell)$ satisfy the same summation and rate conditions as $\alpha _ {Y}(\ell)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.12): Let $k \in ℕ _ 0$ be fixed and let $g : (ℝ^m)^{k+1} \to ℝ^q$ be Borel measurable ($(ℬ((ℝ^m)^{k+1}), ℬ(ℝ^q))$-measurable), with $X _ t := g(Y _ t, Y _ {t-1}, \dots, Y _ {t-k})$ for all $t \in ℤ$ (Davidson (1994, Theorem 14.1)). Denote the past and future $\sigma$-algebras of $Y$ and $X$ by $ℱ _ {Y,-\infty}^{s} := \sigma(Y _ r : r \le s)$, $ℱ _ {Y,s}^\infty := \sigma(Y _ r : r \ge s)$, $ℱ _ {X,-\infty}^{s} := \sigma(X _ r : r \le s)$, and $ℱ _ {X,s}^\infty := \sigma(X _ r : r \ge s)$, with strong mixing coefficients $\alpha _ Y(\ell)$ and $\alpha _ X(\ell)$. Fix any integer $\ell \ge k + 1$ and any $t \in ℤ$: (1) For every $r \le t - \ell$, $X _ r = g(Y _ r, \dots, Y _ {r-k})$ depends only on $\lbrace Y _ u : u \le r\rbrace \subseteq \lbrace Y _ u : u \le t - \ell\rbrace$, so each $X _ r$ ($r \le t - \ell$) is $ℱ _ {Y,-\infty}^{t-\ell}$-measurable, whence $ℱ _ {X,-\infty}^{t-\ell} \subseteq ℱ _ {Y,-\infty}^{t-\ell}$. (2) For every $r \ge t$, $X _ r = g(Y _ r, \dots, Y _ {r-k})$ depends only on $\lbrace Y _ u : u \ge r - k\rbrace \subseteq \lbrace Y _ u : u \ge t - k\rbrace$, so each $X _ r$ ($r \ge t$) is $ℱ _ {Y,t-k}^\infty$-measurable, whence $ℱ _ {X,t}^\infty \subseteq ℱ _ {Y,t-k}^\infty$. Since the separation between $t - \ell$ and $t - k$ is $(t - k) - (t - \ell) = \ell - k \ge 1$, taking the supremum over $A \in ℱ _ {X,t}^\infty \subseteq ℱ _ {Y,t-k}^\infty$ and $B \in ℱ _ {X,-\infty}^{t-\ell} \subseteq ℱ _ {Y,-\infty}^{(t-k)-(\ell-k)}$ yields $\alpha _ X(t, \ell) \le \alpha _ Y(t - k, \ell - k) \le \alpha _ Y(\ell - k)$ for all $t \in ℤ$, so $\alpha _ X(\ell) \le \alpha _ Y(\ell - k)$ for every $\ell \ge k + 1$. In particular, if $\lim _ {m \to \infty} \alpha _ Y(m) = 0$, then $\lim _ {\ell \to \infty} \alpha _ X(\ell) \le \lim _ {\ell \to \infty} \alpha _ Y(\ell - k) = 0$ (and if $\sum _ {m=1}^\infty \alpha _ Y(m)^\theta \lt \infty$ for some ${\theta \gt 0}$, then $\sum _ {\ell=1}^\infty \alpha _ X(\ell)^\theta \le k\cdot 4^{-\theta} + \sum _ {m=1}^\infty \alpha _ Y(m)^\theta \lt \infty$).

**Note.** Section 14.12 Mixing. Source passage: Ch_14/Ch_14.md, lines 475-475; manuscript p. 458.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Mixing.lean#L129-L181). Also: [`theorem_14_12_tendsto`](../../../lean/Hansen_METRICS/Ch14/Mixing.lean#L183-L199)

---

### Theorem 14.13

**Depends on:** Definition (14.9 information set and conditional expectation), Definition (14.12 strong mixing and beta-mixing), Result (Triangle Inequality B.1), Result (Hölder's Inequality B.31), Result (Conditional Jensen's Inequality B.28)

**Regime.** strong mixing pair (X_t, Z_t) with mixing coefficients alpha(ell); (1) bounded &#124;X_t&#124; <= C_1, &#124;Z_t&#124; <= C_2, (2) E&#124;X_t&#124;^r < infty and E&#124;Z_t&#124;^q < infty with 1/r + 1/q < 1, (3) E[Z_t] = 0 and E&#124;Z_t&#124;^r < infty for r >= 1

**Delivers.** mixing covariance inequalities (parts 1-2) and L^1 conditional-expectation decay bound (part 3)

**Statement.**
**Theorem 14.13** Let $ℱ _ {-\infty}^{t}$ and $ℱ _ {t}^{\infty}$ be constructed from the pair ( $X _ {t}, Z _ {t}$ ).

1. If $\left\vert X _ {t}\right\vert \leq C _ {1}$ and $\left\vert Z _ {t}\right\vert \leq C _ {2}$ then

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, Z _ {t}\right)\right\vert \leq 4 C _ {1} C _ {2} \alpha(\ell) .
$$

2. If $𝔼\left\vert X _ {t}\right\vert^{r}\lt\infty$ and $𝔼\left\vert Z _ {t}\right\vert^{q}\lt\infty$ for $1 / r+1 / q\lt1$ then

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, Z _ {t}\right)\right\vert \leq 8\left(𝔼\left\vert X _ {t}\right\vert^{r}\right)^{1 / r}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \alpha(\ell)^{1-1 / r-1 / q} .
$$

3. If $𝔼\left[Z _ {t}\right]=0$ and $𝔼\left\vert Z _ {t}\right\vert^{r}\lt\infty$ for $r \geq 1$ then

$$
    𝔼\left\vert 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-\ell}\right]\right\vert \leq 6\left(𝔼\left\vert Z _ {t}\right\vert^{r}\right)^{1 / r} \alpha(\ell)^{1-1 / r} .
$$

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert . \qquad (\text{B.1})
$$

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}\left(𝔼\Vert Y\Vert^{q}\right)^{1 / q} . \qquad (\text{B.31})
$$

$$
    g(𝔼[Y \mid X]) \leq 𝔼[g(Y) \mid X] . \qquad (\text{B.28})
$$

**Proof.**
**Proof of Theorem 14.13.1** Without loss of generality suppose $𝔼\left[X _ {t}\right]=0$ and $𝔼\left[Z _ {t}\right]=0$. Set $\eta _ {t-m}=$ $\mathop{\mathrm{sgn}}\nolimits\left(𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]\right)$. By iterated expectations, $\left\vert X _ {t}\right\vert \leq C _ {1},\left\vert 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]\right\vert=\eta _ {t-m} 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]$, and again using iterated expectations

$$
    \begin{aligned}
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-m}, Z _ {t}\right)\right\vert & =\left\vert 𝔼\left[𝔼\left[X _ {t-m} Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]\right]\right\vert \cr
    & =\left\vert 𝔼\left(X _ {t-m} 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]\right)\right\vert \cr
    & \leq C _ {1} 𝔼\left\vert 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]\right\vert \cr
    & =C _ {1} 𝔼\left[\eta _ {t-m} 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]\right] \cr
    & =C _ {1} 𝔼\left[𝔼\left[\eta _ {t-m} Z _ {t} \mid ℱ _ {-\infty}^{t-m}\right]\right] \cr
    & =C _ {1} 𝔼\left[\eta _ {t-m} Z _ {t}\right] \cr
    & =C _ {1} \mathop{\mathrm{cov}}\nolimits\left(\eta _ {t-m}, Z _ {t}\right) . \qquad (14.72)
    \end{aligned}
$$

Setting $\xi _ {t}=\mathop{\mathrm{sgn}}\nolimits\left(𝔼\left[X _ {t-m} \mid ℱ _ {t}^{\infty}\right]\right)$, by a similar argument (14.72) is bounded by $C _ {1} C _ {2} \mathop{\mathrm{cov}}\nolimits\left(\eta _ {t-m}, \xi _ {t}\right)$. Set $A _ {1}=\mathbb{1}\left\lbrace\eta _ {t-m}=1\right\rbrace, A _ {2}=\mathbb{1}\left\lbrace\eta _ {t-m}=-1\right\rbrace, B _ {1}=\mathbb{1}\left\lbrace\xi _ {t}=1\right\rbrace, B _ {2}=\mathbb{1}\left\lbrace\xi _ {t}=-1\right\rbrace$. We calculate

$$
    \begin{aligned}
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(\eta _ {t-m}, \xi _ {t}\right)\right\vert & =\mid ℙ\left[A _ {1} \cap B _ {1}\right]+ℙ\left[A _ {2} \cap B _ {2}\right]-ℙ\left[A _ {2} \cap B _ {1}\right]-ℙ\left[A _ {1} \cap B _ {2}\right] \cr
    & -ℙ\left[A _ {1}\right] ℙ\left[B _ {1}\right]-ℙ\left[A _ {2}\right] ℙ\left[B _ {2}\right]+ℙ\left[A _ {2}\right] ℙ\left[B _ {1}\right]+ℙ\left[A _ {1}\right] ℙ\left[B _ {2}\right] \mid \cr
    & \leq 4 \alpha(m) .
    \end{aligned}
$$

Together, $\left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-m}, z _ {t}\right)\right\vert \leq 4 C _ {1} C _ {2} \alpha(m)$ as claimed. $\square$

**Proof of Theorem 14.13.2** Assume $𝔼\left[X _ {t}\right]=0$ and $𝔼\left[Z _ {t}\right]=0$. We first show that if $\left\vert X _ {t}\right\vert \leq C$ then

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, Z _ {t}\right)\right\vert \leq 6 C\left(𝔼\left\vert Z _ {t}\right\vert^{r}\right)^{1 / r} \alpha(\ell)^{1-1 / r} . \qquad (14.73)
$$

Indeed, if $\alpha(\ell)=0$ the result is immediate so assume $\alpha(\ell)\gt0$. Set $D=\alpha(\ell)^{-1 / r}\left(𝔼\left\vert Z _ {t}\right\vert^{r}\right)^{1 / r}, V _ {t}=Z _ {t} \mathbb{1}\left\lbrace\left\vert Z _ {t}\right\vert \leq D\right\rbrace$ and $W _ {t}=Z _ {t} \mathbb{1}\left\lbrace\left\vert Z _ {t}\right\vert\gt D\right\rbrace$. Using the triangle inequality (B.1) and then part 1, because $\left\vert X _ {t}\right\vert \leq C$ and $\left\vert V _ {t}\right\vert \leq D$,

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, Z _ {t}\right)\right\vert \leq\left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, V _ {t}\right)\right\vert+\left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, W _ {t}\right)\right\vert \leq 4 C D \alpha(\ell)+2 C 𝔼\left\vert w _ {t}\right\vert .
$$

Also,

$$
    𝔼\left\vert W _ {t}\right\vert=𝔼\left\vert Z _ {t} \mathbb{1}\left\lbrace\left\vert Z _ {t}\right\vert\gt D\right\rbrace\right\vert=𝔼\left\vert\frac{\left\vert Z _ {t}\right\vert^{r}}{\left\vert Z _ {t}\right\vert^{r-1}} \mathbb{1}\left\lbrace\left\vert Z _ {t}\right\vert\gt D\right\rbrace\right\vert \leq \frac{𝔼\left\vert Z _ {t}\right\vert^{r}}{D^{r-1}}=\alpha(\ell)^{(r-1) / r}\left(𝔼\left\vert Z _ {t}\right\vert^{r}\right)^{1 / r}
$$

using the definition of $D$. Together we have

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, Z _ {t}\right)\right\vert \leq 6 C\left(𝔼\left\vert X _ {t}\right\vert^{r}\right)^{1 / r} \alpha(\ell)^{1-1 / r} .
$$

which is (14.73) as claimed.

Now set $C=\alpha(\ell)^{-1 / r}\left(𝔼\left\vert X _ {t}\right\vert^{r}\right)^{1 / r}, V _ {t}=X _ {t} \mathbb{1}\left\lbrace\left\vert X _ {t}\right\vert \leq C\right\rbrace$ and $W _ {t}=X _ {t} \mathbb{1}\left\lbrace\left\vert X _ {t}\right\vert\gt C\right\rbrace$. Using the triangle inequality and (14.73)

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, Z _ {t}\right)\right\vert \leq\left\vert\mathop{\mathrm{cov}}\nolimits\left(V _ {t-\ell}, Z _ {t}\right)\right\vert+\left\vert\mathop{\mathrm{cov}}\nolimits\left(W _ {t-\ell}, Z _ {t}\right)\right\vert .
$$

Since $\left\vert V _ {t}\right\vert \leq C$, using (14.73) and the definition of $C$

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(V _ {t-\ell}, Z _ {t}\right)\right\vert \leq 6 C\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \alpha(\ell)^{1-1 / q}=6\left(𝔼\left\vert X _ {t}\right\vert^{r}\right)^{1 / r}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \alpha(\ell)^{1-1 / q-1 / r} .
$$

Using Hölder's inequality (B.31) and the definition of $C$

$$
    \begin{aligned}
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(W _ {t-\ell}, Z _ {t}\right)\right\vert & \leq 2\left(𝔼\left\vert W _ {t}\right\vert^{q /(q-1)}\right)^{(q-1) / q}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \cr
    & =2\left(𝔼\left[\left\vert X _ {t}\right\vert^{q /(q-1)} \mathbb{1}\left\lbrace\left\vert X _ {t}\right\vert\gt C\right\rbrace\right]\right)^{(q-1) / q}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \cr
    & =2\left(𝔼\left[\frac{\left\vert X _ {t}\right\vert^{r}}{\left\vert X _ {t}\right\vert^{r-q /(q-1)}} \mathbb{1}\left\lbrace\left\vert X _ {t}\right\vert\gt C\right\rbrace\right]\right)^{(q-1) / q}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \cr
    & \leq \frac{2}{C^{r(q-1) / q-1}}\left(𝔼\left\vert X _ {t}\right\vert^{r}\right)^{(q-1) / q}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \cr
    & =2\left(𝔼\left\vert X _ {t}\right\vert^{r}\right)^{1 / r}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \alpha(\ell)^{1-1 / q-1 / r} .
    \end{aligned}
$$

Together we have

$$
    \left\vert\mathop{\mathrm{cov}}\nolimits\left(X _ {t-\ell}, Z _ {t}\right)\right\vert \leq 8\left(𝔼\left\vert X _ {t}\right\vert^{r}\right)^{1 / r}\left(𝔼\left\vert Z _ {t}\right\vert^{q}\right)^{1 / q} \alpha(\ell)^{1-1 / r-1 / q}
$$

as claimed. $\square$

**Proof of Theorem 14.13.3** Set $\eta _ {t-\ell}=\mathop{\mathrm{sgn}}\nolimits\left(𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-\ell}\right]\right)$ which satisfies $\left\vert\eta _ {t-\ell}\right\vert \leq 1$. Since $\eta _ {t-\ell}$ is $ℱ _ {-\infty}^{t-\ell}$ - measurable, iterated expectations, using (14.73) with $C=1$, the conditional Jensen's inequality (B.28), and iterated expectations,

$$
    \begin{aligned}
    𝔼\left\vert 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-\ell}\right]\right\vert & =𝔼\left[\eta _ {t-\ell} 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-\ell}\right]\right] \cr
    & =𝔼\left[𝔼\left[\eta _ {t-\ell} Z _ {t} \mid ℱ _ {-\infty}^{t-\ell}\right]\right] \cr
    & =𝔼\left[\eta _ {t-\ell} Z _ {t}\right] \cr
    & \leq 6\left(𝔼\left\vert 𝔼\left[Z _ {t} \mid ℱ _ {-\infty}^{t-\ell}\right]\right\vert^{r}\right)^{1 / r} \alpha(\ell)^{1-1 / r} \cr
    & \leq 6\left(𝔼\left(𝔼\left[\left\vert Z _ {t}\right\vert^{r} \mid ℱ _ {-\infty}^{t-\ell}\right]\right)\right)^{1 / r} \alpha(\ell)^{1-1 / r} \cr
    & =6\left(𝔼\left\vert Z _ {t}\right\vert^{r} \mid\right)^{1 / r} \alpha(\ell)^{1-1 / r}
    \end{aligned}
$$

as claimed.

**Note (printed slip).** In the proof of part 1, the final sentence prints lowercase $z _ {t}$ in $\vert\mathop{\mathrm{cov}}\nolimits(X _ {t-m}, z _ {t})\vert \leq 4 C _ {1} C _ {2} \alpha(m)$; read $Z _ {t}$.

**Note (printed slip).** In the proof of part 2, the covariance split prints lowercase $w _ {t}$ in $2C𝔼\vert w _ {t}\vert$ (read $W _ {t}$), and the display concluding (14.73) prints $(𝔼\vert X _ {t}\vert^{r})^{1/r}$ where $(𝔼\vert Z _ {t}\vert^{r})^{1/r}$ is meant.

**Note (printed slip).** In the proof of part 3, the final line of the aligned display prints a stray bar in $6(𝔼\vert Z _ {t}\vert^{r} \mid)^{1/r}$; read $6(𝔼\vert Z _ {t}\vert^{r})^{1/r}$.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.13): These covariance and $\text{conditional-}L^p$ mixing inequalities are due to Ibragimov (1962, Lemma 1.2), Davydov (1968, Lemma 2.1), and McLeish (1975) (see Davidson (1994, Theorem 14.2) and Davidson (1994, Corollary 14.3)). Two subtle defects in the printed proof on pp. 500–502 must be repaired for Lean 4 formalization: (1) *Proving the exact constants* ${4}$, ${6}$*, and* ${8}$ *without the invalid WLOG centering step*: On p. 500 the printed proof opens with "Without loss of generality, assume $𝔼[X _ t] = 𝔼[Z _ t] = 0$", even though the hypotheses $\vert X _ t\vert \le C _ 1$, $\vert Z _ t\vert \le C _ 2$, and $\Vert X _ t\Vert _ p, \Vert Z _ t\Vert _ q$ in the conclusions are *uncentered*—naively replacing $X _ t, Z _ t$ by $X _ t - 𝔼[X _ t]$ and $Z _ t - 𝔼[Z _ t]$ can double $\vert X _ t - 𝔼[X _ t]\vert \le 2C _ 1$ and $\Vert X _ t - 𝔼[X _ t]\Vert _ p \le 2\Vert X _ t\Vert _ p$, which would inflate ${4}$ to ${16}$ and ${8}$ to ${32}$. Keeping $X _ {t-\ell}$ and $Z _ t$ uncentered preserves every printed constant cleanly: (i) For `Theorem 14.13`(1) ($\vert X _ {t-\ell}\vert \le C _ 1$, $\vert Z _ t\vert \le C _ 2$), set $\Delta := 𝔼[Z _ t \mid ℱ _ {-\infty}^{t-\ell}] - 𝔼[Z _ t]$ and $A^+ := \lbrace\Delta \ge 0\rbrace \in ℱ _ {-\infty}^{t-\ell}$. Since $𝔼[\Delta] = 0$, we have $𝔼\vert\Delta\vert = 𝔼[\Delta\mathbb{1} _ {A^+}] - 𝔼[\Delta\mathbb{1} _ {(A^+)^c}] = 2𝔼[\Delta\mathbb{1} _ {A^+}] = 2(𝔼[Z _ t\mathbb{1} _ {A^+}] - 𝔼[Z _ t]ℙ(A^+))$. Shifting $W _ t := Z _ t + C _ 2 \in [0, 2C _ 2]$ leaves the covariance unchanged and yields by Tonelli's layer-cake representation $W _ t = \int _ 0^{2C _ 2} \mathbb{1} _ {\lbrace W _ t \gt u\rbrace}\thinspace du$ that $𝔼[Z _ t\mathbb{1} _ {A^+}] - 𝔼[Z _ t]ℙ(A^+) = \int _ 0^{2C _ 2} [ℙ(\lbrace W _ t \gt u\rbrace \cap A^+) - ℙ(W _ t \gt u)ℙ(A^+)]\thinspace du \le 2C _ 2\alpha(\ell)$ (since $\lbrace W _ t \gt u\rbrace \in ℱ _ t^\infty$), whence $𝔼\vert\Delta\vert \le 4C _ 2\alpha(\ell)$ and $\vert\mathop{\mathrm{cov}}\nolimits(X _ {t-\ell}, Z _ t)\vert = \vert 𝔼[X _ {t-\ell}\Delta]\vert \le C _ 1𝔼\vert\Delta\vert \le 4C _ 1 C _ 2\alpha(\ell)$. (ii) For (14.73) ($\vert X _ 1\vert \le C$, $Z _ t \in L^q$ with $1 \le q \lt \infty$; if $\alpha(\ell) = 0$ then $ℱ _ {-\infty}^{t-\ell}$ and $ℱ _ t^\infty$ are independent so $\mathop{\mathrm{cov}}\nolimits = 0$, hence assume $\alpha(\ell) \gt 0$), split $Z _ t = Z _ {t,D} + \widetilde{Z} _ {t,D}$ with $Z _ {t,D} := Z _ t\mathbb{1}\lbrace\vert Z _ t\vert \le D\rbrace$, $\widetilde{Z} _ {t,D} := Z _ t\mathbb{1}\lbrace\vert Z _ t\vert \gt D\rbrace$, and $D := \Vert Z _ t\Vert _ q \alpha(\ell)^{-1/q}$. Part 1 gives $\vert\mathop{\mathrm{cov}}\nolimits(X _ 1, Z _ {t,D})\vert \le 4CD\alpha(\ell) = 4C\Vert Z _ t\Vert _ q\alpha(\ell)^{1-1/q}$, while $\vert\mathop{\mathrm{cov}}\nolimits(X _ 1, \widetilde{Z} _ {t,D})\vert \le 𝔼[\vert X _ 1\vert\vert\widetilde{Z} _ {t,D}\vert] + 𝔼\vert X _ 1\vert\thinspace 𝔼\vert\widetilde{Z} _ {t,D}\vert \le 2C𝔼\vert\widetilde{Z} _ {t,D}\vert \le 2CD^{1-q}𝔼\vert Z _ t\vert^q = 2C\Vert Z _ t\Vert _ q\alpha(\ell)^{1-1/q}$, summing to $\vert\mathop{\mathrm{cov}}\nolimits(X _ 1, Z _ t)\vert \le 6C\Vert Z _ t\Vert _ q\alpha(\ell)^{1-1/q}$. (iii) For `Theorem 14.13`(2) ($1/p + 1/q \lt 1$, with $p = \infty$ or $q = \infty$ already covered by (14.73)), split $X _ {t-\ell} = X _ 1 + X _ 2$ at $C := \Vert X _ {t-\ell}\Vert _ p \alpha(\ell)^{-1/p}$ ($\alpha(\ell) \gt 0$), and let $s := q/(q - 1) \in (1, p)$. By (14.73), $\vert\mathop{\mathrm{cov}}\nolimits(X _ 1, Z _ t)\vert \le 6\Vert X _ {t-\ell}\Vert _ p\Vert Z _ t\Vert _ q\alpha(\ell)^{1-1/p-1/q}$; by Hölder's and Lyapunov's inequalities ($1 \le s, q$), $\vert\mathop{\mathrm{cov}}\nolimits(X _ 2, Z _ t)\vert \le 𝔼[\vert X _ 2\vert\vert Z _ t\vert] + 𝔼\vert X _ 2\vert\thinspace 𝔼\vert Z _ t\vert \le 2\Vert X _ 2\Vert _ s\Vert Z _ t\Vert _ q \le 2(C^{s-p}𝔼\vert X _ {t-\ell}\vert^p)^{1/s}\Vert Z _ t\Vert _ q = 2\Vert X _ {t-\ell}\Vert _ p\Vert Z _ t\Vert _ q\alpha(\ell)^{1-1/p-1/q}$ (since $p/s - 1 = p(1 - 1/p - 1/q){}$), summing to $8\Vert X _ {t-\ell}\Vert _ p\Vert Z _ t\Vert _ q\alpha(\ell)^{1-1/p-1/q}$! (2) *Repair of the line-2447 measurability slip in `Theorem 14.13`(3)*: On p. 502, the printed proof treats $p = 1$: with $\Delta := 𝔼[Z _ t \mid ℱ _ {-\infty}^{t-\ell}] - 𝔼[Z _ t]$ (there $𝔼[Z _ t] = 0$) it sets $\eta _ {t-\ell} := \mathop{\mathrm{sgn}}\nolimits(\Delta)$ (for general $p \ge 1$ below, $\eta _ {t-\ell} := \vert\Delta\vert^{p-1}\mathop{\mathrm{sgn}}\nolimits(\Delta) \in ℱ _ {-\infty}^{t-\ell}$), correctly reduces $𝔼\vert\Delta\vert$ to $𝔼[\eta _ {t-\ell} Z _ t]$, but then bounds this by $6(𝔼\vert\Delta\vert^r)^{1/r}\alpha(\ell)^{1-1/r}$, i.e. applies (14.73) to $(\eta _ {t-\ell}, 𝔼[Z _ t \mid ℱ _ {-\infty}^{t-\ell}])$—which is invalid because $𝔼[Z _ t \mid ℱ _ {-\infty}^{t-\ell}]$ is $ℱ _ {-\infty}^{t-\ell}$-measurable, NOT $ℱ _ t^\infty$-measurable! Instead, apply the tower property first: since $\eta _ {t-\ell}$ is $ℱ _ {-\infty}^{t-\ell}$-measurable, $𝔼\vert\Delta\vert^p = 𝔼[\eta _ {t-\ell}\Delta] = 𝔼[\eta _ {t-\ell}(Z _ t - 𝔼[Z _ t])] = \mathop{\mathrm{cov}}\nolimits(\eta _ {t-\ell}, Z _ t)$, where $Z _ t$ IS $ℱ _ t^\infty$-measurable. When $p = r$, Conditional Jensen's inequality gives $\Vert\Delta\Vert _ r \le 2\Vert Z _ t\Vert _ r \le 8\Vert Z _ t\Vert _ r \alpha(\ell)^0$; when $p = 1 \lt r$, $\vert\eta _ {t-\ell}\vert \le 1$, so (14.73) gives $\Vert\Delta\Vert _ 1 \le 6\Vert Z _ t\Vert _ r \alpha(\ell)^{1-1/r} \le 8\Vert Z _ t\Vert _ r \alpha(\ell)^{1-1/r}$; when $1 \lt p \lt r$, `Theorem 14.13`(2) with exponents $(p/(p - 1), r)$ gives $\Vert\Delta\Vert _ p^p = \mathop{\mathrm{cov}}\nolimits(\eta _ {t-\ell}, Z _ t) \le 8\Vert\eta _ {t-\ell}\Vert _ {p/(p-1)}\Vert Z _ t\Vert _ r \alpha(\ell)^{1-(1-1/p)-1/r} = 8\Vert\Delta\Vert _ p^{p-1}\Vert Z _ t\Vert _ r \alpha(\ell)^{1/p-1/r}$, and dividing by $\Vert\Delta\Vert _ p^{p-1}$ (when $\Vert\Delta\Vert _ p \gt 0$) yields $\Vert\Delta\Vert _ p \le 8\Vert Z _ t\Vert _ r \alpha(\ell)^{1/p-1/r}$.

**Note.** Proved part by part under three headings (Proof of Theorem 14.13.1, Proof of Theorem 14.13.2, and Proof of Theorem 14.13.3) in Section 14.47. Section 14.12 Mixing. Source passage: Ch_14/Ch_14.md, lines 481-494; proof lines 2356-2380, 2382-2438, 2440-2453; manuscript p. 459.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Davydov, Yu. A. (1968): “Convergence of distributions generated by stationary stochastic processes,” *Theory of Probability and Its Applications*, 13, 691-696. · [DOI 10.1137/1113086](https://doi.org/10.1137/1113086) (3) Ibragimov, Ildar A. (1962): “Some limit theorems for stationary processes,” *Theory of Probability and Its Applications*, 7, 349-382. · [DOI 10.1137/1107036](https://doi.org/10.1137/1107036) (4) McLeish, Don L. (1975): “A maximal inequality and dependent strong laws,” *The Annals of Probability*, 3, 829-839. · [DOI 10.1214/aop/1176996269](https://doi.org/10.1214/aop/1176996269)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/MixingInequalities.lean#L218-L259)

---

### Theorem 14.14

**Depends on:** Definition (14.7 ergodicity), Definition (14.12 strong mixing and beta-mixing)

**Regime.** i.i.d. sequence Y_t; no moment condition

**Delivers.** strong mixing and ergodicity of Y_t

**Statement.**
**Theorem 14.14** If $Y _ {t}$ is i.i.d. then it is strong mixing and ergodic.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.14): First, i.i.d. $(Y _ t)$ is strictly stationary and has $\alpha(\ell) = 0$ for every ${\ell \ge 1}$, because $ℱ _ {-\infty}^{t-\ell}$ and $ℱ _ {t}^{\infty}$ are generated by disjoint blocks of independent variables and are therefore independent ($\pi\text{–}\lambda$ theorem); it remains to show that a strictly stationary strong-mixing process is ergodic. Assume $(Y _ t) _ {t \in ℤ}$ is strictly stationary (`Definition 14.2`) and strong mixing ($\lim _ {\ell \to \infty} \alpha(\ell) = 0$, `Definition (14.12 strong mixing and beta-mixing)`). Work on the canonical sequence space $(\Omega _ Y, 𝒢 _ Y, ℙ _ Y) = ((ℝ^m)^{ℤ}, ℬ(ℝ^m)^{\otimes ℤ}, ℙ _ Y)$ with left shift $(T y) _ t = y _ {t+1}$, and let $A \in 𝒢 _ Y$ be any shift-invariant event ($T^{-1}(A) = A$, hence $T^{-k}(A) = A$ for all $k \in ℤ$; Davidson (1994, Theorem 13.19) and Rosenblatt (1971)). Let $𝒜 _ 0 \subseteq 𝒢 _ Y$ be the Boolean algebra of finite-dimensional cylinder events depending on finitely many coordinates $\lbrace y _ j : \vert j\vert \le N\rbrace$ ($N \in ℕ _ 0$). Fix ${\epsilon \gt 0}$; because $𝒢 _ Y = \sigma(𝒜 _ 0)$, Carathéodory / monotone-class measure approximation yields $N \in ℕ _ 0$ and $B \in \sigma(y _ j : \vert j\vert \le N)$ such that $ℙ _ Y(A \triangle B) \lt \epsilon$. For every integer ${\ell \ge 1}$, set $k _ \ell := 2N + \ell$; then $B \in ℱ _ {-\infty}^{N}$ while $T^{-k _ \ell}(B) \in \sigma(y _ j : N + \ell \le j \le 3N + \ell) \subseteq ℱ _ {N+\ell}^\infty$, which are separated by lag $(N + \ell) - N = \ell$. By definition of the strong mixing coefficient, $\vert ℙ _ Y(B \cap T^{-k _ \ell}(B)) - ℙ _ Y(B)ℙ _ Y(T^{-k _ \ell}(B))\vert \le \alpha(\ell)$. By strict stationarity, $ℙ _ Y(T^{-k _ \ell}(B)) = ℙ _ Y(B)$, and since $A = A \cap T^{-k _ \ell}(A)$ satisfies $(A \cap T^{-k _ \ell}(A)) \triangle (B \cap T^{-k _ \ell}(B)) \subseteq (A \triangle B) \cup T^{-k _ \ell}(A \triangle B)$, we have $\vert ℙ _ Y(A) - ℙ _ Y(B \cap T^{-k _ \ell}(B))\vert \le 2ℙ _ Y(A \triangle B) \lt 2\epsilon$ and $\vert ℙ _ Y(A) - ℙ _ Y(B)\vert \lt \epsilon$. Combining via the triangle inequality gives $\vert ℙ _ Y(A) - ℙ _ Y(A)^2\vert \le 2\epsilon + \alpha(\ell) + \vert ℙ _ Y(B)^2 - ℙ _ Y(A)^2\vert \le 4\epsilon + \alpha(\ell)$. Letting $\ell \to \infty$ ($\alpha(\ell) \to 0$) and then ${\epsilon \downarrow 0}$ yields $ℙ _ Y(A) = ℙ _ Y(A)^2$, so $ℙ _ Y(A) \in \lbrace0, 1\rbrace$, establishing ergodicity (cf. Davidson (1994, Theorem 13.20) for stationary regular sequences); the converse fails (`Example (14.28 Andrews discrete-error non-mixing AR(1))` and `Example (14.16 oscillatory deterministic component)` are strictly stationary and ergodic yet have $\alpha(\ell) = 1/4$ for all $\ell$).

**Note.** Section 14.12 Mixing. Source passage: Ch_14/Ch_14.md, lines 498-498; manuscript p. 459.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Rosenblatt, Murray (1971): *Markov Processes: Structure and Asymptotic Behavior*, Springer. · [DOI 10.1007/978-3-642-65238-7](https://doi.org/10.1007/978-3-642-65238-7)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Mixing.lean#L201-L221). Also: [`theorem_14_14_of_mixing`](../../../lean/Hansen_METRICS/Ch14/Mixing.lean#L228-L344)

---

### Result (14.13 convergence of normalized sample mean variance)

**Depends on:** Definition 14.1, Definition 14.2, Definition (14.11 normalized sample mean), Definition (14.12 strong mixing and beta-mixing), Result (14.8 variance of sample mean under stationarity), Theorem 14.13, hansen_2022_probabilitystatistics :: Theorem A.4, Result (Triangle Inequality B.16)

**Regime.** strictly stationary mean-zero vector u_t with mixing coefficients alpha(ell), E&#124;&#124;u_t&#124;&#124;^r < infty for some r > 2, and sum\_{ell=0}^infty alpha(ell)^{1-2/r} < infty

**Delivers.** exact Bartlett-weighted variance formula (14.15), absolute summability of autocovariances, and convergence var[S_n] -> Omega = sum\_{ell=-infty}^infty Gamma(ell)

**Statement.**
In the vector case define the variance $\Sigma=𝔼\left[u _ {t} u _ {t}^{\prime}\right]$ and the matrix covariance $\Gamma(\ell)=𝔼\left[u _ {t} u _ {t-\ell}^{\prime}\right]$ which satisfies $\Gamma(-\ell)=\Gamma(\ell)^{\prime}$. We obtain by a calculation analogous to (14.14)

$$
    \mathop{\mathrm{var}}\nolimits\left[S _ {n}\right]=\Sigma+\sum _ {\ell=1}^{n}\left(1-\frac{\ell}{n}\right)\left(\Gamma(\ell)+\Gamma(\ell)^{\prime}\right)=\sum _ {\ell=-n}^{n}\left(1-\frac{\vert\ell\vert}{n}\right) \Gamma(\ell) . \qquad (14.15)
$$

This implies that (14.15) converges if $𝔼\left\Vert u _ {t}\right\Vert^{r}\lt\infty$ and $\sum _ {\ell=0}^{\infty} \alpha(\ell)^{1-2 / r}\lt\infty$. We conclude that under these assumptions

$$
    \mathop{\mathrm{var}}\nolimits\left[S _ {n}\right] \rightarrow \sum _ {\ell=-\infty}^{\infty} \Gamma(\ell) \stackrel{\text { def }}{=} \Omega . \qquad (14.17)
$$

**Referenced equations:**

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[\bar{Y}] & =\frac{1}{n^{2}}\left(n \sigma^{2}+2(n-1) \gamma(1)+2(n-2) \gamma(2)+\cdots+2 \gamma(n-1)\right) \cr
    & =\frac{\sigma^{2}}{n}+\frac{2}{n} \sum _ {\ell=1}^{n}\left(1-\frac{\ell}{n}\right) \gamma(\ell) . \qquad (14.8)
    \end{aligned}
$$

$$
    S _ {n}=\frac{1}{\sqrt{n}} \sum _ {t=1}^{n} u _ {t} \qquad (14.12)
$$

$$
    \Vert 𝑨+𝑩\Vert \leq\Vert 𝑨\Vert+\Vert 𝑩\Vert . \qquad (\text{B.16})
$$

**Proof.**
In (14.8) we found that in the scalar case

$$
    \mathop{\mathrm{var}}\nolimits\left[S _ {n}\right]=\sigma^{2}+2 \sum _ {\ell=1}^{n}\left(1-\frac{\ell}{n}\right) \gamma(\ell)
$$

where $\sigma^{2}=\mathop{\mathrm{var}}\nolimits\left[u _ {t}\right]$ and $\gamma(\ell)=\mathop{\mathrm{cov}}\nolimits\left(u _ {t}, u _ {t-\ell}\right)$. Since $\gamma(-\ell)=\gamma(\ell)$ this can be written as

$$
    \mathop{\mathrm{var}}\nolimits\left[S _ {n}\right]=\sum _ {\ell=-n}^{n}\left(1-\frac{\vert\ell\vert}{n}\right) \gamma(\ell) . \qquad (14.14)
$$

A necessary condition for $S _ {n}$ to converge to a normal distribution is that the variance (14.15) converges to a limit. Indeed, as $n \rightarrow \infty$

$$
    \sum _ {\ell=1}^{n}\left(1-\frac{\ell}{n}\right) \Gamma(\ell)=\frac{1}{n} \sum _ {\ell=1}^{n-1} \sum _ {j=1}^{\ell} \Gamma(j) \rightarrow \sum _ {\ell=0}^{\infty} \Gamma(\ell) \qquad (14.16)
$$

where the convergence holds by the Theorem of Cesàro Means if the limit in (14.16) is convergent. A necessary condition for this to hold is that the covariances $\Gamma(\ell)$ decline to zero as $\ell \rightarrow \infty$. A sufficient condition is that the covariances are absolutely summable which can be verified using a mixing inequality. Using the triangle inequality (B.16) and Theorem 14.13.2, for any $r\gt2$

$$
    \sum _ {\ell=0}^{\infty}\Vert\Gamma(\ell)\Vert \leq 8\left(𝔼\left\Vert u _ {t}\right\Vert^{r}\right)^{2 / r} \sum _ {\ell=0}^{\infty} \alpha(\ell)^{1-2 / r} .
$$

**Note (printed slip).** In equation (14.16) of the derivation, the right-hand limit prints lower summation index $\ell=0$ in $\sum _ {\ell=0}^{\infty} \Gamma(\ell)$, whereas the left-hand sum starts at $\ell=1$ (with $\Gamma(0)=\Sigma$ separated out in (14.15)); read $\sum _ {\ell=1}^{\infty} \Gamma(\ell)$.

**Note (addendum).** Mathematical completion: Assume $(Y _ t) _ {t \in ℤ}$ is covariance stationary in $ℝ^m$ (`Definition 14.1`, $𝔼\Vert Y _ t\Vert^2 \lt \infty$) with autocovariance matrices $\Gamma(\ell) = 𝔼[(Y _ t - \mu)(Y _ {t-\ell} - \mu)'] \in ℝ^{m \times m}$ satisfying entrywise (equivalently operator/Frobenius-norm) absolute summability $\sum _ {\ell=-\infty}^\infty \Vert\Gamma(\ell)\Vert _ F \lt \infty$. First, verify the double-sum grouping in (14.16) for $Z _ n = n^{-1/2}\sum _ {t=1}^n (Y _ t - \mu)$: expanding $\mathop{\mathrm{var}}\nolimits[Z _ n] = \frac{1}{n}\sum _ {t=1}^n \sum _ {s=1}^n 𝔼[(Y _ t - \mu)(Y _ s - \mu)'] = \frac{1}{n}\sum _ {t=1}^n \sum _ {s=1}^n \Gamma(t - s)$ and changing variables to $\ell = t - s \in \lbrace-(n - 1), \dots, n - 1\rbrace$, for each fixed $\ell$ there are exactly $n - \vert\ell\vert$ pairs $(t, s) \in \lbrace1, \dots, n\rbrace^2$ with $t - s = \ell$ (namely $s \in \lbrace\max(1, 1 - \ell), \dots, \min(n, n - \ell)\rbrace$), yielding the exact Bartlett-weighted $\text{finite-}n$ identity $\mathop{\mathrm{var}}\nolimits[Z _ n] = \sum _ {\ell=-(n-1)}^{n-1} \big(1 - \frac{\vert\ell\vert}{n}\big)\Gamma(\ell)$. Define $f _ n(\ell) := \big(1 - \frac{\vert\ell\vert}{n}\big)\mathbb{1} _ {\lbrace\vert\ell\vert \lt n\rbrace}\Gamma(\ell)$ for $\ell \in ℤ$; then $\lim _ {n \to \infty} f _ n(\ell) = \Gamma(\ell)$ for each fixed $\ell \in ℤ$ and $\Vert f _ n(\ell)\Vert _ F \le \Vert\Gamma(\ell)\Vert _ F$ for all $n \ge 1$ and $\ell \in ℤ$. Since $\sum _ {\ell \in ℤ} \Vert\Gamma(\ell)\Vert _ F \lt \infty$, the Dominated Convergence Theorem applied to counting measure on $ℤ$ proves $\lim _ {n \to \infty} \mathop{\mathrm{var}}\nolimits[Z _ n] = \sum _ {\ell=-\infty}^\infty \Gamma(\ell) = \Omega$.

**Note.** Derived directly in Section 14.13 prior to Theorem 14.15. Section 14.13 CLT for Correlated Observations. Source passage: Ch_14/Ch_14.md, lines 516-520, 534-538; proof lines 504-514, 522-532; manuscript p. 459-460.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/StationarySums.lean#L242-L281)

---

### Definition (14.13 long-run variance)

**Depends on:** Definition 14.1

**Statement.**
The matrix $\Omega$ plays a special role in the inference theory for tme series. It is often called the **long-run variance** of $u _ {t}$ as it is the variance of sample means in large samples.

**Referenced equations:**

$$
    \mathop{\mathrm{var}}\nolimits\left[S _ {n}\right] \rightarrow \sum _ {\ell=-\infty}^{\infty} \Gamma(\ell) \stackrel{\text { def }}{=} \Omega . \qquad (14.17)
$$

**Note (addendum).** Mathematical completion: Under covariance stationarity (`Definition 14.1`) and absolute summability $\sum _ {\ell=-\infty}^\infty \Vert\Gamma(\ell)\Vert _ F \lt \infty$, the series $\Omega = \sum _ {\ell=-\infty}^\infty \Gamma(\ell)$ converges absolutely in $ℝ^{m \times m}$ (`hansen_2022_probabilitystatistics :: Theorem A.3`). Because $\Gamma(-\ell) = \Gamma(\ell)'$ for every $\ell \in ℤ$, we can write $\Omega = \Gamma(0) + \sum _ {\ell=1}^\infty (\Gamma(\ell) + \Gamma(\ell)')$, so $\Omega' = \Omega$ is symmetric; moreover, by `Result (14.13 convergence of normalized sample mean variance)`, for every $v \in ℝ^m$, $v'\Omega v = \lim _ {n \to \infty} v'\mathop{\mathrm{var}}\nolimits[Z _ n]v = \lim _ {n \to \infty} 𝔼[(v'Z _ n)^2] \ge 0$, proving $\Omega$ is positive semidefinite (${\Omega \ge 0}$; note $\Omega$ can be singular or zero even when $\Gamma(0) \gt 0$, e.g., the overdifferenced $\mathop{\mathrm{MA}}\nolimits(1)$ $Y _ t = e _ t - e _ {t-1}$ has $\gamma(0) = 2\sigma^2 \gt 0$, $\gamma(\pm 1) = -\sigma^2$, and $\Omega = 2\sigma^2 - 2\sigma^2 = 0$!). In spectral analysis (Brockwell and Davis (1991, Theorem 4.3.2)), $\Omega = 2\pi f _ Y(0)$, where $f _ Y(\lambda) = \frac{1}{2\pi}\sum _ {\ell=-\infty}^\infty \Gamma(\ell)e^{-i\ell\lambda}$ is the continuous spectral density matrix at frequency $\lambda = 0$.

**Note.** Section 14.13 CLT for Correlated Observations. Source passage: Ch_14/Ch_14.md, lines 540-540; manuscript p. 460.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

[Previous part](part_02.md) · [Next part](part_04.md)
