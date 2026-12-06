[Econometrics: records](../README.md) / [`ch14`](README.md)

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
