[Econometrics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.11

**Depends on:** Assumption 7.2, Assumption 7.3, Assumption 7.4, Definition (7.12 t-statistic), Definition (7.12 absolute t-ratio), Theorem 7.9, Theorem 7.10, Theorem 5.2

**Regime.** i.i.d., finite fourth moments, positive definite regressor moment matrix, smooth full-rank transformation and positive definite transformed variance. Inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** Standard normal convergence of the t-ratio and convergence of its absolute value to the absolute standard normal.

**Statement.**
**Theorem 7.11** Under Assumptions 7.2, 7.3, and 7.4, $T(\theta) \xrightarrow[d]{ } Z \sim \mathrm{\nobreakspace N}(0,1)$ and $\vert T(\theta)\vert \xrightarrow[d]{}\vert Z\vert$.

**Proof.**
By Theorems 7.9 and 7.10, $\sqrt{n}(\widehat{\theta}-\theta) \xrightarrow[d]{ } \mathrm{N}\left(0, V _ {\theta}\right)$ and $\widehat{V} _ {\theta} \xrightarrow[p]{ } V _ {\theta}$. Thus

$$
    \begin{aligned}
    T(\theta) & =\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} \cr
    & =\frac{\sqrt{n}(\widehat{\theta}-\theta)}{\sqrt{\widehat{V} _ {\theta}}} \cr
    & \xrightarrow[d]{ } \frac{\mathrm{N}\left(0, V _ {\theta}\right)}{\sqrt{V _ {\theta}}} \cr
    & =Z \sim \mathrm{\nobreakspace N}(0,1) .
    \end{aligned}
$$

The last equality is the property that affine functions of normal variables are normal (Theorem 5.2).

This calculation requires that $V _ {\theta}\gt0$, otherwise the continuous mapping theorem cannot be employed. In practice this is an innocuous requirement as it only excludes degenerate sampling distributions. Formally we add the following assumption.

Assumption 7.4 states that $𝑽 _ {\theta}$ is positive definite. Since $𝑹$ is full rank under Assumption 7.3 a sufficient condition is that $𝑽 _ {\beta}\gt0$. Since $𝑸 _ {X X}\gt0$ a sufficient condition is ${\Omega\gt0}$. Thus Assumption 7.4 could be replaced by the assumption ${\Omega\gt0}$. Assumption 7.4 is weaker so this is what we use.

Since $T(\theta) \xrightarrow[d]{ } Z$ the continuous mapping theorem yields $\vert T(\theta)\vert \xrightarrow[d]{ }\vert Z\vert$.

**Note (addendum).** Mathematical completion: Here $q = 1$ ($\theta = r(\beta) \in ℝ$). Under `Assumptions 7.2`, `7.3`, and `7.4` ($V _ {\theta} \gt 0$), `Theorem 7.9` gives $U _ {n} := \sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} U \sim \mathrm{N}(0, V _ {\theta})$ and `Theorem 7.10` gives $\widehat{V} _ {\theta} \xrightarrow{p} V _ {\theta} \gt 0$ (for any of HC0–HC3). Continuity of $v \mapsto \sqrt{\max(v, 0)}$ at $V _ {\theta} \gt 0$ (`Theorem 6.6`) yields $\sqrt{\widehat{V} _ {\theta}} \xrightarrow{p} \sqrt{V _ {\theta}} \gt 0$ and $ℙ(G _ {n}) \to 1$ where $G _ {n} := \lbrace\widehat{V} _ {\theta} \gt 0\rbrace$. Writing $T(\theta) = U _ {n}/\sqrt{\widehat{V} _ {\theta}}$ on $G _ {n}$ (and ${0}$ on $G _ {n}^{c}$, an $o _ {p}(1)$ modification), Slutsky's theorem (`hansen_2022_probabilitystatistics :: Theorem 8.7`; `Theorem 6.7` applied to $(u, s) \mapsto u/s$ whose discontinuity set $ℝ \times \lbrace0\rbrace$ has probability ${0}$ under $(U, \sqrt{V _ {\theta}}){}$) and `Theorem 5.2` give $T(\theta) \xrightarrow{d} U/\sqrt{V _ {\theta}} =: Z \sim \mathrm{N}(0, 1)$, and `Theorem 6.7` applied to the everywhere continuous map $x \mapsto \vert x\vert$ gives $\vert T(\theta)\vert \xrightarrow{d} \vert Z\vert$. `Assumption 7.4` is indispensable: if $V _ {\theta} = 0$ (e.g., $e \equiv 0$), $\widehat{V} _ {\theta} \xrightarrow{p} 0$ and $T(\theta)$ degenerates (${0}/0$ when $e \equiv 0$).

**Note.** Section 7.12 standardizes the limiting normal variable and applies continuous mapping to the absolute value. Section 7.12 t-statistic. Source passage: Ch_07/Ch_07.md, lines 924-924; proof lines 889-902, 906-906, 912-912; manuscript p. 180.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L667-L768)
