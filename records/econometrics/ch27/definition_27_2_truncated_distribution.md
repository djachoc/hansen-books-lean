[Econometrics: records](../README.md) / [`ch27`](README.md)

### Definition (27.2 truncated distribution)

**Depends on:** Definition (27.2 Tobit regression model)

**Statement.**
A common "remedy" to the censoring problem is deletion of the censored observations. This creates a **truncated** distribution which is defined by the following transformation

$$
    Y^{{\char"23}}=\left\lbrace\begin{array}{cc}
    Y & \text { if } Y\gt0 \cr
    \text { missing } & \text { if } Y=0 .
    \end{array}\right.
$$

To summarize: we distinguish between three distributions and variables: **uncensored** $\left(Y^{\ast}\right)$, **censored** $(Y)$, and **truncated** $\left(Y^{{\char"23}}\right)$.

**Note (addendum).** Mathematical completion: Because $\text{missing}$ is not an element of $ℝ$, on $(\Omega, ℱ, ℙ)$ the truncated outcome $Y^{{\char"23}}$ is formalized in Lean 4 / `Mathlib` either as an $\mathrm{Option}\thinspace ℝ$-valued map ($\mathrm{some}(Y(\omega))$ on $\lbrace Y \gt 0\rbrace$ and $\mathrm{none}$ on $\lbrace Y = 0\rbrace$) or as the restriction of $Y$ (equivalently $Y^{\ast}$) to the conditional probability space $(\Omega, ℱ, ℙ(\cdot \mid Y \gt 0))$, which requires $ℙ[Y \gt 0] = ℙ[Y^{\ast} \gt 0] \gt 0$ (and conditionally on $X = x$, $ℙ[Y \gt 0 \mid X = x] = \Phi(x'\beta/\sigma) \gt 0$, guaranteed for every $x \in ℝ^{k}$ when ${\sigma \gt 0}$). Accordingly, while $Y^{\ast} \le \max(Y^{\ast}, 0) = Y$ holds pointwise on $\Omega$, the ordering $Y \le Y^{{\char"23}}$ invoked in Section 27.3 is first-order stochastic dominance between conditional laws rather than a pointwise inequality on $\lbrace Y = 0\rbrace$: for any $x \in ℝ^{k}$ with $p _ {0}(x) := ℙ[Y = 0 \mid X = x] \lt 1$ and every $t \ge 0$, $F _ {Y^{{\char"23}} \mid X}(t \mid x) = \frac{F _ {Y \mid X}(t \mid x) - p _ {0}(x)}{1 - p _ {0}(x)} \le F _ {Y \mid X}(t \mid x)$ since $F _ {Y \mid X}(t \mid x) \le 1$ and $p _ {0}(x) \ge 0$, with strict inequality on $\lbrace t \ge 0 : F _ {Y \mid X}(t \mid x) \lt 1\rbrace$ whenever $p _ {0}(x) \gt 0$.

**Note.** Section 27.2 Censoring. Source passage: Ch_27/Ch_27.md, lines 39-46, 56-56; manuscript p. 854-855.
