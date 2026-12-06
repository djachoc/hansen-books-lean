[Econometrics: records](../README.md) / [`ch27`](README.md)

### Result (27.6 nonparametric identification of censored regression under full support)

**Depends on:** none

**Regime.** nonparametric censored regression Y* = m(X) + e, E[e] = 0, Y = max(Y*, 0), with e ~ F independent of X and m(X) having unbounded support on R

**Delivers.** nonparametric identification of the regression function m(x) and error distribution F(e)

**Statement.**
To investigate this question consider the nonparametric censored regression framework

$$
    \begin{aligned}
    Y^{\ast} & =m(X)+e \cr
    𝔼[e] & =0 \cr
    Y & =\max \left(Y^{\ast}, 0\right)
    \end{aligned}
$$

where $e \sim F$ independent of $X$, and the regression function $m(x)$ and distribution function $F(e)$ are unknown.

This discussion shows that so long as we maintain the assumption that $X$ and $e$ are independent, the regression function $m(x)$ and distribution function $F(e)$ are nonparametrically identified when the CEF $m(X)$ has full support.

**Proof.**
Suppose that the random variable $m(X)$ has unbounded support on the real line (as occurs when $m(X)=X^{\prime} \beta$ and $X$ has an unbounded distribution such as the normal). Then we can find a set $𝒳 \subset ℝ^{k}$ such that for $x \in 𝒳, ℙ[Y=0 \mid X=x]=F(-m(x)) \simeq 0$. We can then imagine taking the subsample of observations for which $X \in 𝒳$. The function $m(x)$ is identified for $x \in 𝒳$, permitting the identification of the distribution $F(e)$. As the censoring probability $ℙ[Y=0 \mid X=x]=F(-m(x))$ is globally identified the function $m(x)$ is globally identified as well.

**Note (addendum).** Mathematical completion (exact hypotheses, counterexample, and rigorous identification-at-infinity proof): Two subtle points are needed to make the heuristic ${\simeq 0}$ argument exact: first, inverting the censoring probability $ℙ[Y = 0 \mid X = x] = F(-m(x))$ alone fails wherever $F$ is flat; second, even using the full conditional distribution of $Y \mid X = x$, global identification of $m(x)$ fails if the error distribution $F$ has a finite upper endpoint $\bar{e} := \sup\lbrace u \in ℝ : F(u) \lt 1\rbrace \lt \infty$—for instance, if $e \sim \mathrm{Uniform}(-1, 1)$ ($𝔼[e] = 0$, $\bar{e} = 1$) independent of $X \sim \mathrm{N}(0, 1)$, then $m _ {1}(x) = x$ and $m _ {2}(x) = x\mathbb{1}\lbrace x \ge -1\rbrace + (2x + 1)\mathbb{1}\lbrace x \lt -1\rbrace$ both have full support $ℝ$ yet produce $\max(m _ {1}(X) + e, 0) = \max(m _ {2}(X) + e, 0)$ identically because $m _ {j}(x) + e \le 0$ a.s. for all $x \lt -1$. Rigorous proof: assume $𝔼\vert e\vert \lt \infty$ with $𝔼[e] = 0$, $e \perp X$, and $m(X)$ is unbounded from above ($\mathop{\mathrm{ess\thinspace sup}}\nolimits m(X) = +\infty$). From $(Y, X)$ we identify $G(y \mid x) := ℙ[Y \le y \mid X = x] = F(y - m(x))$ for all $y \ge 0$ and $\mu _ {Y}(x) := 𝔼[Y \mid X = x] = m(x) + 𝔼[\max(-m(x) - e, 0)]$ ($P _ {X}$-a.e.). Because $h(t) := t + 𝔼[\max(-t - e, 0)]$ is continuous and nondecreasing with $\lim _ {t \to +\infty}(h(t) - t) = \lim _ {t \to +\infty}𝔼[(-t - e)\mathbb{1}\lbrace e \lt -t\rbrace] = 0$ by the Dominated Convergence Theorem ($𝔼\vert e\vert \lt \infty$), $\mathop{\mathrm{ess\thinspace sup}}\nolimits\mu _ {Y}(X) = +\infty$ and $\mu _ {Y}(x _ {j}) - m(x _ {j}) \to 0$ along any support sequence $x _ {j}$ with $\mu _ {Y}(x _ {j}) \to +\infty$. For every continuity point $u \in ℝ$ of $F$, $\mu _ {Y}(x _ {j}) + u \ge 0$ for large $j$ and $G(\mu _ {Y}(x _ {j}) + u \mid x _ {j}) = F(u + \mu _ {Y}(x _ {j}) - m(x _ {j})) \to F(u)$, uniquely determining $F$ on $ℝ$ by right-continuity. With $F$ known, $t _ {1} \lt t _ {2}$ yield $F(y - t _ {1}) = F(y - t _ {2})$ for all $y \ge 0$ iff $F(w + (t _ {2} - t _ {1})) = F(w)$ for all $w \ge -t _ {2}$, which by iterating $F(-t _ {2}) = F(-t _ {2} + k(t _ {2} - t _ {1})) \to 1$ ($k \to \infty$) holds iff $F(-t _ {2}) = 1$ ($t _ {2} \le -\bar{e}$); thus $m(x)$ is identified ($P _ {X}$-a.e.) on $\lbrace x : m(x) \gt -\bar{e}\rbrace = \lbrace x : ℙ[Y \gt 0 \mid X = x] \gt 0\rbrace$, and globally on the support of $X$ whenever $\bar{e} = +\infty$.

**Note.** The identification-at-infinity argument immediately precedes the summary claim in Section 27.6. When full support fails so that $m(X) \leq \bar{m}$ with $F(-\bar{m}) \gt 0$, $F(e)$ is not identified for $e \leq -\bar{m}$ and the location (intercept) of $m(x)$ is not identified. Section 27.6 Identification in Tobit Regression. Source passage: Ch_27/Ch_27.md, lines 208-218, 222-222; proof lines 221-221; manuscript p. 858-859.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch27/CensoredIdentification.lean#L222-L294)
