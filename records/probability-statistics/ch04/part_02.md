[Probability and Statistics: records](../README.md) / [`ch04`](../ch04.md) / part 2 of 3

### Theorem 4.7

**Depends on:** Definition 4.11, Theorem 4.5

**Regime.** Independent real-valued random variables and separate real-valued functions of them. No moment condition.

**Delivers.** Independence of the transformed pair.

**Statement.**
**Theorem 4.7** If $X$ and $Y$ are independent then for any functions $g: ℝ \rightarrow ℝ$ and $h: ℝ \rightarrow ℝ, U=g(X)$ and $V=h(Y)$ are independent.

**Proof.**
For any $u \in ℝ$ and $v \in ℝ$ define the sets $A(u)=\lbrace x: g(x) \leq u\rbrace$ and $B(v)=\lbrace y: h(y) \leq v\rbrace$. The joint distribution of $(U, V)$ is

$$
    \begin{aligned}
    F _ {U, V}(u, v) & =ℙ[U \leq u, V \leq v] \cr
    & =ℙ[g(X) \leq u, h(Y) \leq v] \cr
    & =ℙ[X \in A(u), Y \in B(v)] \cr
    & =ℙ[X \in A(u)] ℙ[Y \in B(v)] \cr
    & =ℙ[g(X) \leq u] ℙ[h(Y) \leq v] \cr
    & =ℙ[U \leq u] ℙ[V \leq v] \cr
    & =F _ {U}(u) F _ {V}(v) .
    \end{aligned}
$$

Thus the distribution function factors, satisfying the definition of independence. The key is the fourth equality, which uses the fact that the events $\lbrace X \in A(u)\rbrace$ and $\lbrace Y \in B(v)\rbrace$ are independent, which can be shown by an extension of Theorem 4.5.

**Note (addendum).** Mathematical completion: Requires $g : ℝ \to ℝ$ and $h : ℝ \to ℝ$ to be Borel-measurable (`ProbabilityTheory.IndepFun.comp` in `Mathlib`; Davidson (1994, Theorem 10.3), Davidson (1994, Theorem 10.21), Bass (2024, Definition (independent sigma-fields))); without measurability, $U = g(X)$ and $V = h(Y)$ need not be random variables (for example, if $X \sim U[0, 1]$ on $([0, 1], ℬ([0, 1]), \lambda _ {1})$ and $g = \mathbb{1} _ {E}$ for a non-Borel Vitali set $E \subset [0, 1]$, then $A(1/2) = [0, 1] \setminus E \notin ℬ([0, 1])$ and $ℙ[U \le 1/2]$ is undefined). When $g$ and $h$ are Borel-measurable, $A(u) = g^{-1}((-\infty, u]) \in ℬ(ℝ)$ and $B(v) = h^{-1}((-\infty, v]) \in ℬ(ℝ)$ for all $u, v \in ℝ$, so the fourth equality $ℙ[X \in A(u), Y \in B(v)] = ℙ[X \in A(u)]ℙ[Y \in B(v)]$ holds for *all* distributions by the two-step Dynkin $\pi\text{-}\lambda$ proof given under `Definition 4.11` (or directly via `Theorem 4.5` applied to the bounded Borel functions $\mathbb{1} _ {A(u)}(X)$ and $\mathbb{1} _ {B(v)}(Y)$, since $\sigma(g(X)) \subseteq \sigma(X)$ and $\sigma(h(Y)) \subseteq \sigma(Y)$ inherit $\sigma(g(X)) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \sigma(h(Y))$ from $\sigma(X) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \sigma(Y)$, extending verbatim to Borel maps $g : ℝ^{m _ {X}} \to ℝ^{q _ {X}}$ and $h : ℝ^{m _ {Y}} \to ℝ^{q _ {Y}}$).

**Note.** Section 4.11 Independence. Source passage: Ch_04/Ch_04.md, lines 586-586; proof lines 588-602; manuscript p. 91.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L135-L141)

---

### Definition 4.12

**Depends on:** Definition 4.6

**Statement.**
**Definition 4.12** If $X$ and $Y$ have finite variances, the **covariance** between $X$ and $Y$ is

$$
    \begin{aligned}
    \mathop{\mathrm{cov}}\nolimits(X, Y) & =𝔼[(X-𝔼[X])(Y-𝔼[Y])] \cr
    & =𝔼[X Y]-𝔼[X] 𝔼[Y] .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Finite variances mean $𝔼[X^{2}] \lt \infty$ and $𝔼[Y^{2}] \lt \infty$ (`ProbabilityTheory.covariance` in `Mathlib`; Bass (2024, Definition (covariance)), `hansen_2022_econometrics :: Definition (2.21 covariance matrix)`); since $\vert x\vert \le \frac{1}{2}(1 + x^{2})$ and $\vert xy\vert \le \frac{1}{2}(x^{2} + y^{2})$ for all $x, y \in ℝ$, we have $𝔼\vert X\vert \lt \infty$, $𝔼\vert Y\vert \lt \infty$, $𝔼\vert XY\vert \le \frac{1}{2}(𝔼[X^{2}] + 𝔼[Y^{2}]) \lt \infty$, and likewise $𝔼\vert(X - 𝔼[X])(Y - 𝔼[Y])\vert \lt \infty$, so both expectations exist and are finite. Setting $\mu _ {X} = 𝔼[X]$ and $\mu _ {Y} = 𝔼[Y]$, linearity (`Theorem 2.5`) gives $𝔼[(X - \mu _ {X})(Y - \mu _ {Y})] = 𝔼[XY - \mu _ {X}Y - \mu _ {Y}X + \mu _ {X}\mu _ {Y}] = 𝔼[XY] - \mu _ {X}\mu _ {Y}$, confirming equivalence of the two displayed expressions.

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 630-637; manuscript p. 91.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition 4.13

**Depends on:** Definition 4.12

**Statement.**
**Definition 4.13** If $X$ and $Y$ have finite variances, the **correlation** between $X$ and $Y$ is

$$
    \mathop{\mathrm{corr}}\nolimits(X, Y)=\frac{\mathop{\mathrm{cov}}\nolimits(X, Y)}{\sqrt{\mathop{\mathrm{var}}\nolimits[X] \mathop{\mathrm{var}}\nolimits[Y]}} .
$$

**Note (addendum).** Mathematical completion: In addition to finite variances ($\mathop{\mathrm{var}}\nolimits[X] \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[Y] \lt \infty$), $\mathop{\mathrm{corr}}\nolimits(X, Y)$ is well-defined only when both random variables are non-degenerate (`Result (2.16 variance and degeneracy)`), i.e., $0 \lt \mathop{\mathrm{var}}\nolimits[X] \lt \infty$ and $0 \lt \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$; if $\mathop{\mathrm{var}}\nolimits[X] = 0$ ($X = 𝔼[X]$ $ℙ$-almost surely) or $\mathop{\mathrm{var}}\nolimits[Y] = 0$ ($Y = 𝔼[Y]$ $ℙ$-almost surely), both numerator and denominator vanish and the ratio is undefined (${0}/0$).

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 639-643; manuscript p. 92.

---

### Definition (4.12 uncorrelated random variables)

**Depends on:** Definition 4.12, Definition 4.13

**Statement.**
If $\mathop{\mathrm{cov}}\nolimits(X, Y)=0$ then $\mathop{\mathrm{corr}}\nolimits(X, Y)=0$ and it is typical to say that $X$ and $Y$ are **uncorrelated**.

**Note (addendum).** Mathematical completion: The primary definition of uncorrelatedness (for $X, Y$ with finite variances, or more generally $𝔼\vert X\vert, 𝔼\vert Y\vert, 𝔼\vert XY\vert \lt \infty$) is $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$; the implication $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0 \implies \mathop{\mathrm{corr}}\nolimits(X, Y) = 0$ holds when $\mathop{\mathrm{var}}\nolimits[X] \gt 0$ and $\mathop{\mathrm{var}}\nolimits[Y] \gt 0$, whereas if $\mathop{\mathrm{var}}\nolimits[X] = 0$ or $\mathop{\mathrm{var}}\nolimits[Y] = 0$ (for example, when one variable is a constant as in `Exercise 4.10`), $X$ and $Y$ are still uncorrelated via $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$ even though $\mathop{\mathrm{corr}}\nolimits(X, Y)$ is undefined. In econometric regression theory (`hansen_2022_econometrics :: Definition (2.8 mean independence)` and `hansen_2022_econometrics :: Result (2.18 projection error orthogonality)`), statistical independence ($X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$) strictly implies mean independence ($𝔼[Y \mid X] = 𝔼[Y]$ $ℙ$-a.s.; Davidson (1994, Corollary 10.23)), which strictly implies $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$ (Davidson (1994, Theorem 10.11)).

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 645-645; manuscript p. 92.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 4.8

**Depends on:** Definition 4.11, Definition (4.12 uncorrelated random variables)

**Regime.** Independent random variables with finite variances.

**Delivers.** Zero covariance.

**Statement.**
**Theorem 4.8** If $X$ and $Y$ are independent with finite variances, then $X$ and $Y$ are uncorrelated.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof, moment caveat, and Gaussian converse counterexample): (1) *Proof*: Finite variances imply $𝔼\vert X\vert \le \frac{1}{2}(1 + 𝔼[X^{2}]) \lt \infty$ and $𝔼\vert Y\vert \le \frac{1}{2}(1 + 𝔼[Y^{2}]) \lt \infty$ (in fact finite first absolute moments $𝔼\vert X\vert \lt \infty$ and $𝔼\vert Y\vert \lt \infty$ already suffice; Davidson (1994, Theorem 9.17)). Applying `Theorem 4.5` with the Borel identity maps $g(x) = x$ and $h(y) = y$ yields $𝔼[X Y] = 𝔼[X]𝔼[Y]$, so `Definition 4.12` gives $\mathop{\mathrm{cov}}\nolimits(X, Y) = 𝔼[XY] - 𝔼[X]𝔼[Y] = 0$ (and $\mathop{\mathrm{corr}}\nolimits(X, Y) = 0$ whenever $\mathop{\mathrm{var}}\nolimits[X] \gt 0$ and $\mathop{\mathrm{var}}\nolimits[Y] \gt 0$). (2) *Moment necessity*: If $X$ and $Y$ lack finite first moments—e.g., independent $X, Y \sim \mathop{\mathrm{Cauchy}}\nolimits(0, 1)$ (`Result (3.13 Cauchy integer moments)`)—then $𝔼\vert X\vert = 𝔼\vert Y\vert = \infty$, so $\mathop{\mathrm{cov}}\nolimits(X, Y)$ does not exist. (3) *Failure of the converse even for smooth Gaussian transformations*: Beyond `Example (4.12 uncorrelated dependent pair)`, let $X \sim \mathrm{N}(0, 1)$ and $Y = X^{2}$ (`hansen_2022_econometrics :: Definition (2.8 mean independence)`): all moments are finite with $𝔼[X] = 𝔼[X^{3}] = 0$ (`Result (3.12 normal moments)`, `Theorem 2.16`), so $\mathop{\mathrm{cov}}\nolimits(X, Y) = 𝔼[X^{3}] - 𝔼[X]𝔼[X^{2}] = 0$ and $\mathop{\mathrm{corr}}\nolimits(X, Y) = 0$, yet $Y = X^{2}$ is deterministically dependent on $X$ (e.g., $ℙ[\vert X\vert \le 1/2, Y \gt 1] = 0 \ne ℙ[\vert X\vert \le 1/2]ℙ[X^{2} \gt 1] \gt 0$).

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 647-647; manuscript p. 92.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L150-L167). Also: [`theorem_4_8`](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L143-L148)

---

### Theorem 4.9

**Depends on:** Definition 4.12

**Regime.** Two random variables with finite variances.

**Delivers.** Variance of their sum in terms of their variances and covariance.

**Statement.**
**Theorem 4.9** If $X$ and $Y$ have finite variances, $\mathop{\mathrm{var}}\nolimits[X+Y]=\mathop{\mathrm{var}}\nolimits[X]+\mathop{\mathrm{var}}\nolimits[Y]+2 \mathop{\mathrm{cov}}\nolimits(X, Y)$.

**Proof.**
To see this it is sufficient to assume that $X$ and $Y$ are zero mean. Completing the square and using the linear property of expectations

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[X+Y] & =𝔼\left[(X+Y)^{2}\right] \cr
    & =𝔼\left[X^{2}+Y^{2}+2 X Y\right] \cr
    & =𝔼\left[X^{2}\right]+𝔼\left[Y^{2}\right]+2 𝔼[X Y] \cr
    & =\mathop{\mathrm{var}}\nolimits[X]+\mathop{\mathrm{var}}\nolimits[Y]+2 \mathop{\mathrm{cov}}\nolimits(X, Y) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: To justify the centering reduction (`ProbabilityTheory.variance_add` in `Mathlib`; Davidson (1994, Theorem 9.18)), since $\mathop{\mathrm{var}}\nolimits[X] \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[Y] \lt \infty$ imply $X, Y, XY \in L^{1}(ℙ)$ (`Definition 4.12`), linearity (`Theorem 2.5`) gives $𝔼[X + Y] = 𝔼[X] + 𝔼[Y]$; setting $\tilde{X} := X - 𝔼[X]$ and $\tilde{Y} := Y - 𝔼[Y]$, we have $𝔼[\tilde{X}] = 𝔼[\tilde{Y}] = 0$, $(X + Y) - 𝔼[X + Y] = \tilde{X} + \tilde{Y}$, $\mathop{\mathrm{var}}\nolimits[\tilde{X}] = \mathop{\mathrm{var}}\nolimits[X]$, $\mathop{\mathrm{var}}\nolimits[\tilde{Y}] = \mathop{\mathrm{var}}\nolimits[Y]$, and $𝔼[\tilde{X}\tilde{Y}] = \mathop{\mathrm{cov}}\nolimits(X, Y)$, so expanding $𝔼[(\tilde{X} + \tilde{Y})^{2}]$ simultaneously establishes $\mathop{\mathrm{var}}\nolimits[X + Y] \lt \infty$ and the stated formula (more generally, for any $a, b \in ℝ$, $\mathop{\mathrm{var}}\nolimits[aX + bY] = a^{2}\mathop{\mathrm{var}}\nolimits[X] + b^{2}\mathop{\mathrm{var}}\nolimits[Y] + 2ab\mathop{\mathrm{cov}}\nolimits(X, Y){}$).

**Note.** The paragraph and display after the statement expand the square for centered variables. Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 660-660; proof lines 662-671; manuscript p. 92.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L169-L175)

---

### Theorem 4.10

**Depends on:** Definition (4.12 uncorrelated random variables), Theorem 4.9

**Regime.** Uncorrelated random variables.

**Delivers.** Additivity of variances.

**Statement.**
**Theorem 4.10** If $X$ and $Y$ are uncorrelated, then $\mathop{\mathrm{var}}\nolimits[X+Y]=\mathop{\mathrm{var}}\nolimits[X]+\mathop{\mathrm{var}}\nolimits[Y]$.

**Proof.**
This follows from the previous theorem, since uncorrelatedness means that $\mathop{\mathrm{cov}}\nolimits(X, Y)=0$.

**Note (addendum).** Mathematical completion: Assumes $\mathop{\mathrm{var}}\nolimits[X] \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[Y] \lt \infty$ (inherited from `Definition 4.12` so that $\mathop{\mathrm{cov}}\nolimits(X, Y)$ and `Theorem 4.9` apply). Moreover, by `Theorem 4.9`, for any $X, Y \in L^{2}(ℙ)$ the converse also holds: $\mathop{\mathrm{var}}\nolimits[X + Y] = \mathop{\mathrm{var}}\nolimits[X] + \mathop{\mathrm{var}}\nolimits[Y]$ if and only if $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$ (the $L^{2}(ℙ)$ Hilbert-space Pythagorean identity $\Vert\tilde{X} + \tilde{Y}\Vert _ {L^{2}}^{2} = \Vert\tilde{X}\Vert _ {L^{2}}^{2} + \Vert\tilde{Y}\Vert _ {L^{2}}^{2} \iff \langle \tilde{X}, \tilde{Y} \rangle _ {L^{2}} = 0$ for centered variables; Bass (2024, Chapter 19)).

**Note.** The following sentence sets the covariance term in the preceding theorem to zero. Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 673-673; proof lines 675-675; manuscript p. 92.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L177-L184). Also: [`theorem_4_10_iff`](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L186-L193)

---

### Theorem 4.11

**Depends on:** Theorem 2.13

**Regime.** Any two random variables. No moment condition stated.

**Delivers.** Upper bound on the expected absolute product in terms of the second moments.

**Statement.**
**Theorem 4.11 Cauchy-Schwarz Inequality**. For any random variables $X$ and $Y$

$$
    𝔼\vert X Y\vert \leq \sqrt{𝔼\left[X^{2}\right] 𝔼\left[Y^{2}\right]} .
$$

**Proof.**
By the Geometric Mean Inequality (Theorem 2.13)

$$
    \vert a b\vert=\sqrt{a^{2}} \sqrt{b^{2}} \leq \frac{a^{2}+b^{2}}{2} . \qquad (4.1)
$$

Set $U=\vert X\vert / \sqrt{𝔼\left[X^{2}\right]}$ and $V=\vert Y\vert / \sqrt{𝔼\left[Y^{2}\right]}$. Using (4.1) we obtain

$$
    \vert U V\vert \leq \frac{U^{2}+V^{2}}{2} .
$$

Taking expectations we find

$$
    \frac{𝔼\vert X Y\vert}{\sqrt{𝔼\left[X^{2}\right] 𝔼\left[Y^{2}\right]}}=𝔼\vert U V\vert \leq 𝔼\left[\frac{U^{2}+V^{2}}{2}\right]=1
$$

the final equality since $𝔼\left[U^{2}\right]=1$ and $𝔼\left[V^{2}\right]=1$. This is the theorem.

**Note (addendum).** Mathematical completion (boundary cases and exact $ℙ$-a.s. equality conditions): In `Mathlib` (`ENNReal.lintegral_mul_le_Lp_mul_Lq` at $p = q = 2$ and `real_inner_le_norm`; Bass (2024, Proposition 15.1), Bass (2024, Theorem 19.2), Davidson (1994, Theorem 9.20), `hansen_2022_econometrics :: Result (Cauchy-Schwarz Inequality B.32)`), the printed proof divides by $\sqrt{𝔼[X^{2}]}$ and $\sqrt{𝔼[Y^{2}]}$, which requires $0 \lt 𝔼[X^{2}] \lt \infty$ and $0 \lt 𝔼[Y^{2}] \lt \infty$. The remaining extended-nonnegative cases in $[0, \infty]$ hold directly: if $𝔼[X^{2}] = 0$ (or $𝔼[Y^{2}] = 0$), then $X^{2} \ge 0$ forces $X = 0$ $ℙ$-almost surely (or $Y = 0$ $ℙ$-a.s. by Bass (2024, Proposition 8.1)), so $\vert XY\vert = 0$ $ℙ$-a.s. and $𝔼\vert XY\vert = 0 \le 0$ (using the measure-theoretic convention $0 \cdot \infty = 0$); if $𝔼[X^{2}] \gt 0$ and $𝔼[Y^{2}] \gt 0$ with at least one equal to $+\infty$, the right-hand side is $+\infty$ so the bound holds trivially in $[0, \infty]$. When $X, Y \in L^{2}(ℙ)$, combining with `Theorem 2.10` (`hansen_2022_econometrics :: Result (Expectation Inequality B.30)`) gives $\vert 𝔼[XY]\vert \le 𝔼\vert XY\vert \le \sqrt{𝔼[X^{2}]𝔼[Y^{2}]}$. For $X, Y \in L^{2}(ℙ)$, since $\frac{U^{2} + V^{2}}{2} - \vert UV\vert = \frac{1}{2}(\vert U\vert - \vert V\vert)^{2} \ge 0$, modulus equality $𝔼\vert XY\vert = \sqrt{𝔼[X^{2}]𝔼[Y^{2}]}$ holds if and only if $\alpha\vert X\vert = \beta\vert Y\vert$ $ℙ$-almost surely for some nonnegative $(\alpha, \beta) \ne (0, 0)$ (i.e., $X = 0$ a.s., $Y = 0$ a.s., or $\vert Y\vert = c\vert X\vert$ a.s. for some $c \gt 0$), whereas signed equality $\vert 𝔼[XY]\vert = \sqrt{𝔼[X^{2}]𝔼[Y^{2}]}$ additionally requires $\vert 𝔼[XY]\vert = 𝔼\vert XY\vert$ ($X Y$ $ℙ$-a.s. of constant sign) and thus holds if and only if $X = 0$ $ℙ$-a.s. or $Y = \lambda X$ $ℙ$-a.s. for some deterministic $\lambda \in ℝ$.

**Note.** Section 4.13 Cauchy-Schwarz. Source passage: Ch_04/Ch_04.md, lines 734-738; proof lines 740-758; manuscript p. 93.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L195-L204). Also: [`theorem_4_11_real`](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L206-L228)

---

### Theorem 4.12

**Depends on:** Definition 4.12, Definition 4.13, Theorem 4.11, Theorem 2.10

**Regime.** Two random variables with finite variances.

**Delivers.** Bounds on the absolute covariance and absolute correlation.

**Statement.**
**Theorem 4.12 Covariance Inequality**. For any random variables $X$ and $Y$ with finite variances

$$
    \begin{aligned}
    \vert\mathop{\mathrm{cov}}\nolimits(X, Y)\vert & \leq(\mathop{\mathrm{var}}\nolimits[X] \mathop{\mathrm{var}}\nolimits[Y]])^{1 / 2} \cr
    \vert\mathop{\mathrm{corr}}\nolimits(X, Y)\vert & \leq 1 .
    \end{aligned}
$$

**Proof.**
We apply the Expectation (Theorem 2.10) and Cauchy-Schwarz (Theorem 4.11) inequalities to find

$$
    \vert\mathop{\mathrm{cov}}\nolimits(X, Y)\vert \leq 𝔼\vert(X-𝔼[X])(Y-𝔼[Y])\vert \leq(\mathop{\mathrm{var}}\nolimits[X] \mathop{\mathrm{var}}\nolimits[Y])^{1 / 2}
$$

as stated.

**Note (addendum).** Mathematical completion: The covariance bound $\vert\mathop{\mathrm{cov}}\nolimits(X, Y)\vert \le \sqrt{\mathop{\mathrm{var}}\nolimits[X]\mathop{\mathrm{var}}\nolimits[Y]}$ holds for all $X, Y \in L^{2}(ℙ)$ ($𝔼[X^{2}] \lt \infty$ and $𝔼[Y^{2}] \lt \infty$, using `Theorem 2.10` for $\vert\mathop{\mathrm{cov}}\nolimits(X, Y)\vert = \vert 𝔼[(X - \mu _ {X})(Y - \mu _ {Y})]\vert \le 𝔼\vert(X - \mu _ {X})(Y - \mu _ {Y})\vert$ together with `Theorem 4.11`; cf. Davidson (1994, Theorem 9.20) and `hansen_2022_econometrics :: Result (Cauchy-Schwarz Inequality B.32)`), whereas the correlation bound $\vert\mathop{\mathrm{corr}}\nolimits(X, Y)\vert \le 1$ additionally requires non-degeneracy $\mathop{\mathrm{var}}\nolimits[X] \gt 0$ and $\mathop{\mathrm{var}}\nolimits[Y] \gt 0$ (`Definition 4.13`), under which dividing by $\sqrt{\mathop{\mathrm{var}}\nolimits[X]\mathop{\mathrm{var}}\nolimits[Y]} \gt 0$ completes the proof. By the signed equality characterization in `Theorem 4.11` applied to $X - \mu _ {X}$ and $Y - \mu _ {Y}$, when $0 \lt \mathop{\mathrm{var}}\nolimits[X], \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$, equality $\vert\mathop{\mathrm{corr}}\nolimits(X, Y)\vert = 1$ holds if and only if $Y - \mu _ {Y} = b(X - \mu _ {X})$, i.e., $Y = a + b X$ $ℙ$-almost surely for deterministic constants $a = \mu _ {Y} - b\mu _ {X} \in ℝ$ and $b \ne 0$, with $\mathop{\mathrm{corr}}\nolimits(X, Y) = +1 \iff b \gt 0$ and $\mathop{\mathrm{corr}}\nolimits(X, Y) = -1 \iff b \lt 0$.

**Note.** Section 4.13 Cauchy-Schwarz. Source passage: Ch_04/Ch_04.md, lines 762-769; proof lines 771-777; manuscript p. 94.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L248-L265)

---

### Definition 4.14

**Depends on:** Definition 4.7, Definition 4.8, Definition 4.9, Definition 4.10

**Statement.**
**Definition 4.14** The **conditional expectation** of $Y$ given $X=x$ is the expected value of the conditional distribution $F _ {Y \mid X}(y \mid x)$ and is written as $m(x)=𝔼[Y \mid X=x]$. For discrete random variables this is

$$
    𝔼[Y \mid X=x]=\frac{\sum _ {j=1}^{\infty} \tau _ {j} \pi\left(x, \tau _ {j}\right)}{\pi _ {X}(x)} .
$$

For continuous $Y$ this is

$$
    𝔼[Y \mid X=x]=\int _ {-\infty}^{\infty} y f _ {Y \mid X}(y \mid x) d y.
$$

**Note (addendum).** Mathematical completion: Requires $\pi _ {X}(x) \gt 0$ in the discrete formula and $0 \lt f _ {X}(x) \lt \infty$ in the joint-density formula (or $ℙ[X = x] \gt 0$ with conditional density $f _ {Y \mid X}(\cdot \mid x)$ as in `Definition 4.8`; cf. `hansen_2022_econometrics :: Definition (2.5 conditional expectation function)` and `hansen_2022_econometrics :: Definition (2.6 conditional expectation from a density)`), together with absolute conditional integrability: $\sum _ {j=1}^{\infty} \vert\tau _ {j}\vert\pi(x, \tau _ {j}) \lt \infty$ in the discrete case and $\int _ {-\infty}^{\infty} \vert y\vert f _ {Y \mid X}(y \mid x)\thinspace dy \lt \infty$ in the $\text{continuous-}Y$ case. Whenever $𝔼\vert Y\vert \lt \infty$, Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)) ensures these absolute sums/integrals are finite for every $x$ with $\pi _ {X}(x) \gt 0$ in the discrete case and for $ℙ _ {X}$-almost every $x$ in the density case (setting $m(x) := 0$ on the $ℙ _ {X}$-null set where $f _ {X}(x) \in \lbrace0, \infty\rbrace$ or $\int _ {-\infty}^{\infty} \vert y\vert f(x, y)\thinspace dy = \infty$ yields a Borel-measurable function $m : ℝ \to ℝ$ everywhere). Cases omitted here—such as discrete or mixed $Y$ given continuous $X$—are unified without density assumptions under $𝔼\vert Y\vert \lt \infty$ by `Theorem 4.26` (`hansen_2022_econometrics :: Theorem 2.13`).

**Note.** The following paragraph calls this object the conditional mean. The discrete formula sums over possible values of Y. Section 4.14 Conditional Expectation. Source passage: Ch_04/Ch_04.md, lines 785-795; manuscript p. 94.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (4.14 conditional mean from the joint density)

**Depends on:** Definition 4.14, Definition 4.9, Definition 4.5

**Regime.** Continuous random variables with conditional expectation at x.

**Delivers.** Ratio of joint-density integrals for the conditional expectation.

**Statement.**

$$
    𝔼[Y \mid X=x]=\frac{\int _ {-\infty}^{\infty} y f(y, x) d y}{\int _ {-\infty}^{\infty} f(x, y) d y} .
$$

**Proof.**
In the continuous case, using the definition of the conditional PDF we can write $𝔼[Y \mid X=x]$ as

**Note (printed slip).** The numerator prints f(y,x), whereas Definition 4.9 and the denominator use f(x,y).

**Note (addendum).** Mathematical completion: Complementing the printed argument-order slip in the numerator, this ratio (`hansen_2022_econometrics :: Definition (2.6 conditional expectation from a density)`) requires $(X, Y)$ to have joint Lebesgue density $f(x, y)$, $0 \lt f _ {X}(x) = \int _ {-\infty}^{\infty} f(x, y)\thinspace dy \lt \infty$, and $\int _ {-\infty}^{\infty} \vert y\vert f(x, y)\thinspace dy \lt \infty$ (both of which hold for $ℙ _ {X}$-almost every $x$ whenever $𝔼\vert Y\vert = \iint _ {ℝ^{2}} \vert y\vert f(x, y)\thinspace dy\thinspace dx \lt \infty$ by Tonelli's theorem, Bass (2024, Theorem 11.3)), so that factoring $1/f _ {X}(x)$ outside $\int _ {-\infty}^{\infty} y\thinspace\frac{f(x, y)}{f _ {X}(x)}\thinspace dy$ yields $\frac{\int _ {-\infty}^{\infty} y f(x, y)\thinspace dy}{\int _ {-\infty}^{\infty} f(x, y)\thinspace dy}$.

**Note.** The preceding sentence identifies substitution of the conditional density as the argument. Section 4.14 Conditional Expectation. Source passage: Ch_04/Ch_04.md, lines 801-803; proof lines 799-799; manuscript p. 94.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L882-L912)

---

### Definition (4.15 conditional expectation as a random variable)

**Depends on:** Definition 4.14

**Statement.**
The function $m(x)=𝔼[Y \mid X=x]$ is not random. Rather, it is a feature of the joint distribution. Sometimes, however, it is useful to treat the conditional expectation as a random variable. To do so, we evaluate the function $m(x)$ at the random variable $X$. This is $m(X)=𝔼[Y \mid X]$. This is a random variable, a transformation of $X$.

**Note (addendum).** Mathematical completion: In measure-theoretic probability (`MeasureTheory.condExp` in `Mathlib`; Bass (2024, Definition (conditional expectation)), Bass (2024, Proposition 21.22), Davidson (1994, Theorem 10.5)), for any $Y \in L^{1}(\Omega, ℱ, ℙ)$ ($𝔼\vert Y\vert \lt \infty$) and measurable random vector $X : (\Omega, ℱ) \to (ℝ^{m _ {X}}, ℬ(ℝ^{m _ {X}}))$, the conditional expectation $𝔼[Y \mid X] := 𝔼[Y \mid \sigma(X)]$ is defined directly (without assuming discrete PMFs or continuous densities) as the $ℙ$-almost surely unique $\sigma(X)$-measurable integrable random variable satisfying $𝔼[\mathbb{1} _ {E}𝔼[Y \mid X]] = 𝔼[\mathbb{1} _ {E}Y]$ for all $E \in \sigma(X)$. By the Doob–Dynkin measurable factorization theorem (`MeasureTheory.StronglyMeasurable.exists_eq_measurable_comp` in `Mathlib`; Kallenberg (2021, Lemma 1.14)), $\sigma(X)$-measurability of $𝔼[Y \mid X]$ is equivalent to $𝔼[Y \mid X] = m(X)$ for a Borel-measurable conditional expectation function $m : ℝ^{m _ {X}} \to ℝ$ that is unique $ℙ _ {X}$-almost everywhere (`Theorem 4.26`; `hansen_2022_econometrics :: Definition (2.5 conditional expectation function)` and `hansen_2022_econometrics :: Theorem 2.13`), and the CEF error $e := Y - m(X)$ satisfies $𝔼[e \mid X] = 0$ $ℙ$-a.s. (`hansen_2022_econometrics :: Definition (2.8 CEF error)` and `hansen_2022_econometrics :: Theorem 2.4`).

**Note.** Section 4.15 Law of Iterated Expectations. Source passage: Ch_04/Ch_04.md, lines 840-840; manuscript p. 96.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Kallenberg, Olav (2021): *Foundations of Modern Probability*, Third Edition, Springer. · [DOI 10.1007/978-3-030-61871-1](https://doi.org/10.1007/978-3-030-61871-1)

---

### Theorem 4.13

**Depends on:** Definition (4.15 conditional expectation as a random variable), Definition 4.9, Definition 4.14

**Regime.** Joint distribution of X and Y with finite first absolute moment of Y.

**Delivers.** The expectation of the conditional mean equals the unconditional mean.

**Statement.**
**Theorem 4.13** **Law of Iterated Expectations**. If $𝔼\vert Y\vert\lt\infty$ then $𝔼[𝔼[Y \mid X]]=𝔼[Y]$.

**Proof.**
By treating $𝔼[Y \mid X]$ as a random variable we can do some interesting manipulations. For example, what is the expectation of $𝔼[Y \mid X]$ ? Take the continuous case. We find

$$
    \begin{aligned}
    𝔼[𝔼[Y \mid X]] & =\int _ {-\infty}^{\infty} 𝔼[Y \mid X=x] f _ {X}(x) d x \cr
    & =\int _ {-\infty}^{\infty} \int _ {-\infty}^{\infty} y f _ {Y \mid X}(y \mid x) f _ {X}(x) d y d x \cr
    & =\int _ {-\infty}^{\infty} \int _ {-\infty}^{\infty} y f(y, x) d y d x \cr
    & =𝔼[Y] .
    \end{aligned}
$$

In words, the average across group averages is the grand average.

Now take the discrete case.

$$
    \begin{aligned}
    𝔼[𝔼[Y \mid X]] & =\sum _ {i=1}^{\infty} 𝔼\left[Y \mid X=\tau _ {i}\right] \pi _ {X}\left(\tau _ {i}\right) \cr
    & =\sum _ {i=1}^{\infty} \frac{\sum _ {j=1}^{\infty} \tau _ {j} \pi\left(\tau _ {i}, \tau _ {j}\right)}{\pi _ {X}\left(\tau _ {i}\right)} \pi _ {X}\left(\tau _ {i}\right) \cr
    & =\sum _ {i=1}^{\infty} \sum _ {j=1}^{\infty} \tau _ {j} \pi\left(\tau _ {i}, \tau _ {j}\right) \cr
    & =𝔼[Y] .
    \end{aligned}
$$

**Note (printed slip).** The continuous-case derivation prints f(y, x) for the joint density, which Definition 4.9 writes in the order f(x, y).

**Note (addendum).** Mathematical completion (Fubini rigor, general Radon–Nikodym proofs of simple and tower LIE, Conditioning Theorem, and Conditional/Multivariate Convex Jensen): (1) *Printed continuous and discrete derivations*: Under $𝔼\vert Y\vert \lt \infty$ (essential, since for $Y = X \sim \mathop{\mathrm{Cauchy}}\nolimits(0, 1)$, $m(x) = x$ is finite everywhere yet neither $𝔼[Y]$ nor $𝔼[m(X)]$ exists), restrict the continuous outer integral to $S _ {X}^{\circ} := \lbrace x : 0 \lt f _ {X}(x) \lt \infty,\mkern5mu \int _ {ℝ} \vert y\vert f(x, y)\thinspace dy \lt \infty\rbrace$ (since $\int _ {ℝ \setminus S _ {X}^{\circ}} f _ {X}(x)\thinspace dx = 0$); by Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)), $\int _ {S _ {X}^{\circ}} \vert m(x)\vert f _ {X}(x)\thinspace dx \le \iint _ {ℝ^{2}} \vert y\vert f(x, y)\thinspace dy\thinspace dx = 𝔼\vert Y\vert \lt \infty$, so $m(X) \in L^{1}(ℙ)$ and Fubini's theorem justifies collapsing $\int _ {S _ {X}^{\circ}}\left(\int _ {ℝ} y\thinspace\frac{f(x, y)}{f _ {X}(x)}\thinspace dy\right)f _ {X}(x)\thinspace dx = \iint _ {ℝ^{2}} y f(x, y)\thinspace dy\thinspace dx = 𝔼[Y]$ (and analogously for the countable series on $\lbrace i : \pi _ {X}(\tau _ {i}) \gt 0\rbrace$ via Bass (2024, Example 11.6)). (2) *General Radon–Nikodym proof of simple and tower LIE for arbitrary laws* (`MeasureTheory.integral_condExp` and `MeasureTheory.condExp_condExp_of_le` in `Mathlib`; Bass (2024, Proposition 21.17), Bass (2024, Proposition 21.21), Davidson (1994, Theorem 10.8), Davidson (1994, Theorem 10.26), `hansen_2022_econometrics :: Theorem 2.1`, `hansen_2022_econometrics :: Theorem 2.2`): Let $m(X) = 𝔼[Y \mid X]$ satisfy (4.8) in `Theorem 4.26` for all $A \in ℬ(ℝ^{m _ {X}})$. Applying (4.8) to $A _ {+} = \lbrace m \ge 0\rbrace$ and $A _ {-} = \lbrace m \lt 0\rbrace$ gives $L^{1}$-contraction $𝔼\vert m(X)\vert = 𝔼[\mathbb{1}\lbrace X \in A _ {+}\rbrace Y] - 𝔼[\mathbb{1}\lbrace X \in A _ {-}\rbrace Y] \le 𝔼\vert Y\vert \lt \infty$, and setting $A = ℝ^{m _ {X}}$ immediately yields $𝔼[𝔼[Y \mid X]] = 𝔼[Y]$. More generally, for random vectors $(X _ {1}, X _ {2}) \in ℝ^{m _ {1}} \times ℝ^{m _ {2}}$, let $Z := 𝔼[Y \mid X _ {1}, X _ {2}] \in L^{1}(ℙ)$ and $W := 𝔼[Z \mid X _ {1}] \in L^{1}(ℙ)$; for every $A \in ℬ(ℝ^{m _ {1}})$, applying (4.8) first to $(Z, X _ {1})$ on $A$ and then to $(Y, (X _ {1}, X _ {2}))$ on $A \times ℝ^{m _ {2}}$ gives $𝔼[\mathbb{1}\lbrace X _ {1} \in A\rbrace W] = 𝔼[\mathbb{1}\lbrace X _ {1} \in A\rbrace Z] = 𝔼[\mathbb{1}\lbrace(X _ {1}, X _ {2}) \in A \times ℝ^{m _ {2}}\rbrace Y] = 𝔼[\mathbb{1}\lbrace X _ {1} \in A\rbrace Y]$, so uniqueness in `Theorem 4.26` proves the *tower property* $𝔼[𝔼[Y \mid X _ {1}, X _ {2}] \mid X _ {1}] = 𝔼[Y \mid X _ {1}]$ $ℙ$-a.s. (and $𝔼[𝔼[Y \mid X _ {1}] \mid X _ {1}, X _ {2}] = 𝔼[Y \mid X _ {1}]$ $ℙ$-a.s.). (3) *Conditioning Theorem* (`MeasureTheory.condExp_mul_of_stronglyMeasurable_left` in `Mathlib`; Bass (2024, Proposition 21.20), Davidson (1994, Theorem 10.10), `hansen_2022_econometrics :: Theorem 2.3`): For Borel $g : ℝ^{m _ {X}} \to ℝ$ under *both* $𝔼\vert Y\vert \lt \infty$ *and* $𝔼\vert g(X)Y\vert \lt \infty$, $𝔼[g(X)Y \mid X] = g(X)𝔼[Y \mid X]$ $ℙ$-a.s. and $𝔼[g(X)Y] = 𝔼[g(X)𝔼[Y \mid X]]$ (neither moment hypothesis is dispensable: if $X \sim U(0, 1)$ and $Y = g(X) = X^{-2/3}$, then $𝔼\vert Y\vert = 𝔼\vert g(X)\vert = 3 \lt \infty$ yet $𝔼\vert g(X)Y\vert = 𝔼[X^{-4/3}] = \infty$; if $X \equiv 0$, $g(x) = x$, and $Y \sim \mathop{\mathrm{Cauchy}}\nolimits(0, 1)$, then $𝔼\vert g(X)Y\vert = 0 \lt \infty$ while $𝔼[Y \mid X] = 𝔼[Y]$ does not exist). *Proof*: For simple Borel $g = \sum _ {j=1}^{r} c _ {j}\mathbb{1} _ {B _ {j}}$, applying (4.8) on $A \cap B _ {j} \in ℬ(ℝ^{m _ {X}})$ gives $𝔼[\mathbb{1}\lbrace X \in A\rbrace g(X)Y] = 𝔼[\mathbb{1}\lbrace X \in A\rbrace g(X)m(X)]$; for Borel $g \ge 0$, choosing simple $0 \le g _ {n} \uparrow g$ and using $\vert m(X)\vert \le 𝔼[\vert Y\vert \mid X]$ $ℙ$-a.s. gives $𝔼[g _ {n}(X)\vert m(X)\vert] \le 𝔼[g _ {n}(X)\vert Y\vert] \le 𝔼\vert g(X)Y\vert \lt \infty$, so `Theorem A.25` gives $g(X)m(X) \in L^{1}(ℙ)$ and `Theorem A.26` passes the identity to $n \to \infty$, extending to $g = g^{+} - g^{-}$ by linearity. (4) *Multivariate and Conditional Convex Jensen's Inequality with exact equality conditions* (for $d = 1$: Bass (2024, Proposition 21.6), Bass (2024, Proposition 21.19), Davidson (1994, Theorem 9.12), Davidson (1994, Theorem 10.18); `hansen_2022_econometrics :: Result (Jensen's Inequality B.27)`, `hansen_2022_econometrics :: Result (Conditional Jensen's Inequality B.28)`): Let $C \subseteq ℝ^{d}$ be an open convex set (or $C = ℝ^{d}$), $\varphi : C \to ℝ$ convex, and $Y : \Omega \to C$ with $𝔼\Vert Y\Vert \lt \infty$ and $𝔼\vert\varphi(Y)\vert \lt \infty$. Choosing a countable dense subset $\lbrace z _ {n}\rbrace _ {n=1}^{\infty} \subset C$ with subgradients $b _ {n} \in ℝ^{d}$ such that $\varphi(y) = \sup _ {n \ge 1}[\varphi(z _ {n}) + b _ {n}^{\prime}(y - z _ {n})]$ for all $y \in C$, conditional monotonicity and linearity give $𝔼[\varphi(Y) \mid X] \ge \varphi(z _ {n}) + b _ {n}^{\prime}(𝔼[Y \mid X] - z _ {n})$ $ℙ$-a.s. simultaneously for all $n \ge 1$, taking $\sup _ {n \ge 1}$ yields $\varphi(𝔼[Y \mid X]) \le 𝔼[\varphi(Y) \mid X]$ $ℙ$-a.s. (and unconditionally $\varphi(𝔼[Y]) \le 𝔼[\varphi(Y)]$, complementing `Theorem 2.9`). When $\varphi$ is *strictly* convex on $C$, equality $\varphi(𝔼[Y \mid X]) = 𝔼[\varphi(Y) \mid X]$ $ℙ$-a.s. holds if and only if $Y = 𝔼[Y \mid X]$ $ℙ$-a.s. (since at $z = m(X)$ a measurable subgradient selection $b(X)$ satisfies $\varphi(Y) - \varphi(m(X)) - b(X)^{\prime}(Y - m(X)) \gt 0$ on $\lbrace Y \ne m(X)\rbrace$ while its expectation vanishes under equality; unconditionally, $\varphi(𝔼[Y]) = 𝔼[\varphi(Y)] \iff Y = 𝔼[Y]$ $ℙ$-a.s.).

**Note.** The paragraphs before the theorem evaluate the expectation first by integration and then by summation. Section 4.15 Law of Iterated Expectations. Source passage: Ch_04/Ch_04.md, lines 872-872; proof lines 846-868; manuscript p. 96.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L267-L274)

---

### Definition 4.15

**Depends on:** Definition 4.14

**Statement.**
**Definition 4.15** The **conditional variance** of $Y$ given $X=x$ is the variance of the conditional distribution $F _ {Y \mid X}(y \mid x)$ and is written as $\mathop{\mathrm{var}}\nolimits[Y \mid X=x]$ or $\sigma^{2}(x)$. It equals

$$
    \mathop{\mathrm{var}}\nolimits[Y \mid X=x]=𝔼\left[(Y-m(x))^{2} \mid X=x\right] .
$$

**Note (addendum).** Mathematical completion: Requires $x$ to be a valid conditioning value ($\pi _ {X}(x) \gt 0$ or $0 \lt f _ {X}(x) \lt \infty$) with $𝔼[Y^{2} \mid X = x] \lt \infty$, which ensures $m(x) = 𝔼[Y \mid X = x]$ is finite and $\mathop{\mathrm{var}}\nolimits[Y \mid X = x] \in [0, \infty)$ (cf. `hansen_2022_econometrics :: Definition 2.1`; whenever $𝔼[Y^{2}] \lt \infty$, applying `Theorem 4.13` to $Y^{2} \ge 0$ shows $𝔼[𝔼[Y^{2} \mid X]] = 𝔼[Y^{2}] \lt \infty$, so $𝔼[Y^{2} \mid X = x] \lt \infty$ for $ℙ _ {X}$-almost every $x$).

**Note.** Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 915-919; manuscript p. 97.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (4.16 conditional variance in terms of conditional moments)

**Depends on:** Definition 4.15, Definition 4.14

**Regime.** Conditional distribution of Y given X = x. No moment condition stated.

**Delivers.** Conditional variance as the conditional second moment minus the square of the conditional mean.

**Statement.**

$$
    \mathop{\mathrm{var}}\nolimits[Y \mid X=x]=𝔼\left[Y^{2} \mid X=x\right]-(𝔼[Y \mid X=x])^{2} . \qquad (4.2)
$$

**Proof.**
By expanding the quadratic we can re-express the conditional variance as

**Note (addendum).** Mathematical completion: Assumes $𝔼[Y^{2} \mid X = x] \lt \infty$ at a valid conditioning point $x$ (which implies $𝔼[\vert Y\vert \mid X = x] \le \frac{1}{2}(1 + 𝔼[Y^{2} \mid X = x]) \lt \infty$, so $m(x) = 𝔼[Y \mid X = x] \in ℝ$ is finite and the right-hand side avoids $\infty - \infty$). Treating $m(x)$ as a deterministic constant under the conditional law $F _ {Y \mid X}(\cdot \mid x)$ and using conditional linearity (Bass (2024, Proposition 21.18); cf. `Theorem 2.6` and `hansen_2022_econometrics :: Definition 2.1`), $\mathop{\mathrm{var}}\nolimits[Y \mid X = x] = 𝔼[Y^{2} - 2m(x)Y + m(x)^{2} \mid X = x] = 𝔼[Y^{2} \mid X = x] - 2m(x)𝔼[Y \mid X = x] + m(x)^{2} = 𝔼[Y^{2} \mid X = x] - m(x)^{2} \ge 0$.

**Note.** The sentence introducing equation (4.2) identifies expansion of the quadratic as the derivation. Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 925-927; proof lines 923-923; manuscript p. 97.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L276-L285). Also: [`result_4_16_conditional_variance_terms_pointwise`](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L287-L293)

---

### Definition (4.16 conditional variance as a random variable)

**Depends on:** Definition 4.15

**Statement.**
We can also define $\mathop{\mathrm{var}}\nolimits[Y \mid X]=\sigma^{2}(X)$, the conditional variance treated as a random variable.

**Note (addendum).** Mathematical completion: For any joint distribution of $(Y, X)$ (without assuming discrete PMFs or continuous densities) satisfying $𝔼[Y^{2}] \lt \infty$, `Theorem 4.26` defines $\sigma(X)$-measurable random variables $m(X) = 𝔼[Y \mid X] \in L^{2}(ℙ)$ and $𝔼[Y^{2} \mid X] \in L^{1}(ℙ)$, so $\sigma^{2}(X) = \mathop{\mathrm{var}}\nolimits[Y \mid X] := 𝔼[(Y - 𝔼[Y \mid X])^{2} \mid X] = 𝔼[Y^{2} \mid X] - (𝔼[Y \mid X])^{2} \ge 0$ is well-defined $ℙ$-almost surely in $L^{1}(ℙ)$ (Davidson (1994, Lemma 10.13); `hansen_2022_econometrics :: Definition 2.1`, with $\sigma^{2}(X)$ $ℙ$-a.s. constant corresponding to homoskedasticity in `hansen_2022_econometrics :: Definition 2.3` and non-constancy to heteroskedasticity in `hansen_2022_econometrics :: Definition 2.4`).

**Note.** Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 929-929; manuscript p. 97.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 4.14

**Depends on:** Definition (4.16 conditional variance as a random variable), Result (4.16 conditional variance in terms of conditional moments), Theorem 4.13

**Regime.** Joint distribution of X and Y. The statement gives no explicit moment condition.

**Delivers.** Decomposition of variance into expected conditional variance and variance of the conditional mean.

**Statement.**
**Theorem 4.14** $\mathop{\mathrm{var}}\nolimits[Y]=𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]]+\mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]]$.

**Referenced equations:**

$$
    \mathop{\mathrm{var}}\nolimits[Y \mid X=x]=𝔼\left[Y^{2} \mid X=x\right]-(𝔼[Y \mid X=x])^{2} . \qquad (4.2)
$$

**Proof.**
We prove the theorem for the continuous case. Using (4.2)

$$
    \begin{aligned}
    𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] & =\int \mathop{\mathrm{var}}\nolimits[Y \mid X=x] f _ {X}(x) d x \cr
    & =\int 𝔼\left[Y^{2} \mid X=x\right] f _ {X}(x) d x-\int m(x)^{2} f _ {X}(x) d x \cr
    & =𝔼\left[Y^{2}\right]-𝔼\left[m(X)^{2}\right] \cr
    & =\mathop{\mathrm{var}}\nolimits[Y]-\mathop{\mathrm{var}}\nolimits[m(X)] .
    \end{aligned}
$$

The third equality uses the law of iterated expecations for $Y^{2}$. The fourth uses $\mathop{\mathrm{var}}\nolimits[Y]=𝔼\left[Y^{2}\right]-(𝔼[Y])^{2}$ and $\mathop{\mathrm{var}}\nolimits[m(X)]=𝔼\left[m(X)^{2}\right]-(𝔼[m(X)])^{2}=𝔼\left[m(X)^{2}\right]-(𝔼[Y])^{2}$.

**Note (addendum).** Mathematical completion (moment hypothesis, $L^{2}$ Hilbert orthogonal projection best-predictor proof, and multivariate $ℝ^{d}$ Loewner / Schur dominance): (1) *Exact moment prerequisite*: Requires $Y \in L^{2}(\Omega, ℱ, ℙ)$, i.e., $𝔼[Y^{2}] \lt \infty$ (`hansen_2022_econometrics :: Theorem 2.8`; without finite second moment, splitting $𝔼[𝔼[Y^{2} \mid X] - m(X)^{2}]$ into $𝔼[Y^{2}] - 𝔼[m(X)^{2}]$ in the second and third lines can produce $\infty - \infty$, e.g., when $X = Y$ with $𝔼\vert Y\vert \lt \infty$ and $𝔼[Y^{2}] = \infty$). (2) $L^{2}$ *Hilbert orthogonal projection and best-predictor proof for arbitrary distributions* (`MeasureTheory.condExpL2` in `Mathlib`; Bass (2024, Theorem 15.4), Bass (2024, Proposition 19.9), Bass (2024, Lemma 19.10), Davidson (1994, Theorem 10.12), `hansen_2022_econometrics :: Theorem 2.7`): Under $𝔼[Y^{2}] \lt \infty$ (hence $𝔼\vert Y\vert \le (𝔼[Y^{2}])^{1/2} \lt \infty$ by `Theorem 2.11`), let $m(X) = 𝔼[Y \mid X]$ from `Theorem 4.26`. By conditional Jensen (Bass (2024, Proposition 21.19), Davidson (1994, Theorem 10.18); `hansen_2022_econometrics :: Result (Conditional Expectation Inequality B.29)`), $m(X)^{2} \le 𝔼[Y^{2} \mid X]$ $ℙ$-a.s., so taking expectations via `Theorem 4.13` proves $L^{2}$-contraction $𝔼[m(X)^{2}] \le 𝔼[Y^{2}] \lt \infty$. In the Hilbert space $L^{2}(\Omega, ℱ, ℙ)$ with $\langle U, V \rangle := 𝔼[UV]$, the subspace $ℳ _ {X} := L^{2}(\Omega, \sigma(X), ℙ) = \lbrace g(X) \in L^{2}(ℙ) : g \text{ Borel}\rbrace$ is complete and hence closed (Bass (2024, Theorem 15.4)). For every $g(X) \in ℳ _ {X}$, $e := Y - m(X) \in L^{2}(ℙ)$ and $m(X) - g(X) \in L^{2}(ℙ)$ satisfy $𝔼\vert e(m(X) - g(X))\vert \lt \infty$ (`Theorem 4.11`), so the Conditioning Theorem (Bass (2024, Proposition 21.20), Davidson (1994, Theorem 10.10)) gives $𝔼[e(m(X) - g(X))] = 𝔼[(m(X) - g(X))𝔼[e \mid X]] = 0$ ($e \in ℳ _ {X}^{\perp}$), identifying $m(X)$ as the unique orthogonal projection of $Y$ onto $ℳ _ {X}$ with Pythagorean MSE decomposition $𝔼[(Y - g(X))^{2}] = 𝔼[e^{2}] + 𝔼[(m(X) - g(X))^{2}] \ge 𝔼[e^{2}]$ (equality iff $g(X) = m(X)$ $ℙ$-a.s., while $𝔼[(Y - g(X))^{2}] = +\infty$ if $g(X) \notin L^{2}(ℙ){}$). Evaluating at $g(X) \equiv 𝔼[Y] = 𝔼[m(X)]$ (`Theorem 4.13`) and noting $𝔼[e^{2}] = 𝔼[𝔼[e^{2} \mid X]] = 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]]$ yields $\mathop{\mathrm{var}}\nolimits[Y] = 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] + \mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]]$ (and for nested $X _ {1}, (X _ {1}, X _ {2})$, information monotonicity $𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X _ {1}, X _ {2}]] \le 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X _ {1}]] \le \mathop{\mathrm{var}}\nolimits[Y]$; Davidson (1994, Theorem 10.27), `hansen_2022_econometrics :: Theorem 2.6`). (3) *Multivariate* $ℝ^{d}$ *Law of Total Covariance and Schur-complement dominance*: For $Y \in L^{2}(\Omega; ℝ^{d})$ ($𝔼\Vert Y\Vert^{2} \lt \infty$) and $X \in ℝ^{m _ {X}}$, setting $m(X) := 𝔼[Y \mid X] \in ℝ^{d}$ and $\mathop{\mathrm{var}}\nolimits[Y \mid X] := 𝔼[(Y - m(X))(Y - m(X))^{\prime} \mid X] \in ℝ^{d \times d}$, entrywise orthogonality $𝔼[(Y - m(X))(m(X) - g(X))^{\prime}] = 𝟎 _ {d \times d}$ yields the Loewner PSD dominance (Horn and Johnson (2012, Definition 7.7.1)) $𝔼[(Y - g(X))(Y - g(X))^{\prime}] = 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] + 𝔼[(m(X) - g(X))(m(X) - g(X))^{\prime}] \succeq 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]]$ for all Borel $g : ℝ^{m _ {X}} \to ℝ^{d}$ with $𝔼\Vert g(X)\Vert^{2} \lt \infty$; taking $g(X) \equiv 𝔼[Y]$ gives the $ℝ^{d}$ ANOVA identity $\mathop{\mathrm{var}}\nolimits[Y] = 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] + \mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]]$, and when $\Sigma _ {XX} := \mathop{\mathrm{var}}\nolimits[X] \succ 𝟎$, taking the affine best linear predictor $g _ {\mathrm{lin}}(X) = \mu _ {Y} + \Sigma _ {YX}\Sigma _ {XX}^{-1}(X - \mu _ {X})$ gives the Schur-complement inequality $\Sigma _ {YY} \succeq \Sigma _ {YY} - \Sigma _ {YX}\Sigma _ {XX}^{-1}\Sigma _ {XY} \succeq 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] \succeq 𝟎$ (Horn and Johnson (2012, Result (Eq. 7.7.5)), Horn and Johnson (2012, Theorem 7.7.7), `hansen_2022_econometrics :: Result (2.20 linear predictor error variance)`, `hansen_2022_econometrics :: Result (Matrix Cauchy-Schwarz Inequality B.33)`).

**Note.** The author proves the continuous case in the paragraph and display following the decomposition. Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 932-932; proof lines 936-947; manuscript p. 97.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L295-L303)

---

### Definition (4.16 within and across group variance)

**Depends on:** Definition (4.16 conditional variance as a random variable), Definition (4.15 conditional expectation as a random variable)

**Statement.**
The first term on the right-hand side is often called the **within group variance**, while the second term is called the **across group variance**.

**Note (addendum).** Mathematical completion: Under $0 \lt \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$, both $𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] = 𝔼[(Y - m(X))^{2}] \ge 0$ (unexplained CEF error variance; `hansen_2022_econometrics :: Definition (2.10 regression variance)`) and $\mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]] = 𝔼[(m(X) - 𝔼[Y])^{2}] \ge 0$ (explained CEF variance) lie in $[0, \mathop{\mathrm{var}}\nolimits[Y]]$, defining Pearson's correlation ratio (nonparametric population $R^{2}$) $\eta _ {Y \mid X}^{2} := \frac{\mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]]}{\mathop{\mathrm{var}}\nolimits[Y]} = 1 - \frac{𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]]}{\mathop{\mathrm{var}}\nolimits[Y]} \in [0, 1]$, with $\eta _ {Y \mid X}^{2} = 0 \iff 𝔼[Y \mid X] = 𝔼[Y]$ $ℙ$-a.s. (mean independence; `hansen_2022_econometrics :: Definition (2.8 mean independence)`) and $\eta _ {Y \mid X}^{2} = 1 \iff Y = 𝔼[Y \mid X]$ $ℙ$-a.s.

**Note.** The two terms are the expected conditional variance and the variance of the conditional mean, in the order displayed in Theorem 4.14. Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 934-934; manuscript p. 97.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 4.15

**Depends on:** Theorem 2.13

**Regime.** Random variables X and Y with conjugate exponents p and q at least one. No moment condition stated.

**Delivers.** Product moment bound by the product of the two moment norms.

**Statement.**
**Theorem 4.15** **Hölder's Inequality**. For any random variables $X$ and $Y$ and any $p \geq 1$ and $q \geq 1$ satisfying ${1} / p+1 / q=1$,

$$
    𝔼\vert X Y\vert \leq\left(𝔼\vert X\vert^{p}\right)^{1 / p}\left(𝔼\vert Y\vert^{q}\right)^{1 / q} .
$$

**Proof.**
By the Geometric Mean Inequality (Theorem 2.13) for non-negative $a$ and $b$

$$
    a b=\left(a^{p}\right)^{1 / p}\left(b^{q}\right)^{1 / q} \leq \frac{a^{p}}{p}+\frac{b^{q}}{q} . \qquad (4.3)
$$

Without loss of generality assume $𝔼\vert X\vert^{p}=1$ and $𝔼\vert Y\vert^{q}=1$. Applying (4.3)

$$
    𝔼\vert X Y\vert \leq \frac{𝔼\vert X\vert^{p}}{p}+\frac{𝔼\vert Y\vert^{q}}{q}=\frac{1}{p}+\frac{1}{q}=1
$$

as needed.

**Note (addendum).** Mathematical completion (conjugate boundary $p=1$, zero/infinite norms, and exact $ℙ$-a.s. equality conditions): In `Mathlib` (`ENNReal.lintegral_mul_le_Lp_mul_Lq` and `MeasureTheory.MemLp.integrable_mul`; Bass (2024, Proposition 15.1), Davidson (1994, Theorem 9.21), Davidson (1994, Lemma 9.22), `hansen_2022_econometrics :: Result (Hölder's Inequality B.31)`), three points complete the statement and proof: (1) *Conjugate-exponent range*: For finite reals $p, q$, ${1}/p + 1/q = 1$ with $p \ge 1, q \ge 1$ requires $p \in (1, \infty)$ and $q = p/(p - 1) \in (1, \infty)$; the boundary case $p = 1$ (or $q = 1$) holds in $[1, \infty]$ with $q = \infty$ by interpreting $(𝔼\vert Y\vert^{\infty})^{1/\infty}$ as the essential supremum $\Vert Y\Vert _ {L^{\infty}(ℙ)} := \inf\lbrace M \ge 0 : ℙ[\vert Y\vert \le M] = 1\rbrace$ (Bass (2024, Definition (L infinity norm))), where $\vert XY\vert \le \vert X\vert\thinspace\Vert Y\Vert _ {L^{\infty}(ℙ)}$ $ℙ$-a.s. gives $𝔼\vert XY\vert \le 𝔼\vert X\vert\thinspace\Vert Y\Vert _ {L^{\infty}(ℙ)}$. (2) *Zero and infinite moment cases*: Rescaling $\tilde{X} = \vert X\vert/(𝔼\vert X\vert^{p})^{1/p}$ and $\tilde{Y} = \vert Y\vert/(𝔼\vert Y\vert^{q})^{1/q}$ requires $0 \lt 𝔼\vert X\vert^{p} \lt \infty$ and $0 \lt 𝔼\vert Y\vert^{q} \lt \infty$; if $𝔼\vert X\vert^{p} = 0$ or $𝔼\vert Y\vert^{q} = 0$, then $X = 0$ $ℙ$-a.s. or $Y = 0$ $ℙ$-a.s. so $𝔼\vert XY\vert = 0 \le 0$ (using $0 \cdot \infty = 0$), while if both norms are positive and at least one is $+\infty$, the right-hand side is $+\infty$. Note also that in the printed proof of Young's inequality (4.3) (`Theorem 2.13`), $ab = \exp(\frac{1}{p}\log u + \frac{1}{q}\log v) \le \frac{u}{p} + \frac{v}{q}$ with $u = a^{p}, v = b^{q}$ assumes $a \gt 0, b \gt 0$ (since ${\log 0}$ is undefined), while if $a = 0$ or $b = 0$ then $0 \le \frac{a^{p}}{p} + \frac{b^{q}}{q}$ holds trivially; strict convexity of $\exp$ forces equality in (4.3) iff $a^{p} = b^{q}$. (3) *Exact* $ℙ$*-a.s. equality conditions and Lyapunov's inequality*: For $p, q \in (1, \infty)$ and $X \in L^{p}(ℙ), Y \in L^{q}(ℙ)$, equality $𝔼\vert XY\vert = (𝔼\vert X\vert^{p})^{1/p}(𝔼\vert Y\vert^{q})^{1/q}$ holds if and only if $\alpha\vert X\vert^{p} = \beta\vert Y\vert^{q}$ $ℙ$-almost surely for some nonnegative $(\alpha, \beta) \ne (0, 0)$ (and for $p = 1, q = \infty$ with $X \in L^{1}(ℙ), Y \in L^{\infty}(ℙ)$, iff $\vert Y\vert = \Vert Y\Vert _ {L^{\infty}(ℙ)}$ $ℙ$-a.s. on $\lbrace X \ne 0\rbrace$). Setting $Y \equiv 1$ and $p = s/r \gt 1$ for $0 \lt r \lt s \lt \infty$ applied to $\vert X\vert^{r}$ immediately yields Lyapunov's inequality $(𝔼\vert X\vert^{r})^{1/r} \le (𝔼\vert X\vert^{s})^{1/s}$ (`Theorem 2.11`; Davidson (1994, Theorem 9.23), `hansen_2022_econometrics :: Result (Lyapunov's Inequality B.35)`).

**Note.** Section 4.17 Hölder's and Minkowski's Inequalities. Source passage: Ch_04/Ch_04.md, lines 998-1002; proof lines 1004-1016; manuscript p. 99.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L305-L313). Also: [`theorem_4_15_one_top`](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L325-L336), [`theorem_4_15_real`](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L315-L323)

---

### Theorem 4.16

**Depends on:** Theorem 4.15

**Regime.** Any random variables X and Y and p at least one. No moment condition stated.

**Delivers.** Triangle inequality for the pth moment norm.

**Statement.**
**Theorem 4.16** **Minkowski's Inequality**. For any random variables $X$ and $Y$ and any $p \geq 1$

$$
    \left(𝔼\vert X+Y\vert^{p}\right)^{1 / p} \leq\left(𝔼\vert X\vert^{p}\right)^{1 / p}+\left(𝔼\vert Y\vert^{p}\right)^{1 / p} .
$$

**Proof.**
Using the triangle inequality and then applying Hölder's inequality (Theorem 4.15) to the two expectations

$$
    \begin{aligned}
    𝔼\vert X+Y\vert^{p} & =𝔼\left[\vert X+Y\vert\vert X+Y\vert^{p-1}\right] \cr
    & \leq 𝔼\left[\vert X\vert\vert X+Y\vert^{p-1}\right]+𝔼\left(\vert Y\vert\vert X+Y\vert^{p-1}\right) \cr
    & \leq\left(𝔼\vert X\vert^{p}\right)^{1 / p}\left(𝔼\vert X+Y\vert^{(p-1) q}\right)^{1 / q} \cr
    & +\left(𝔼\vert Y\vert^{p}\right)^{1 / p}\left(𝔼\vert X+Y\vert^{(p-1) q}\right)^{1 / q} \cr
    & =\left(\left(𝔼\vert X\vert^{p}\right)^{1 / p}+\left(𝔼\vert Y\vert^{p}\right)^{1 / p}\right)\left(𝔼\vert X+Y\vert^{p}\right)^{(p-1) / p}
    \end{aligned}
$$

where the second inequality picks $q$ to satisfy ${1} / p+1 / q=1$, and the final equality uses this fact to make the substitution $q=p /(p-1)$ and then collect terms. Dividing both sides by $\left(𝔼\vert X+Y\vert^{p}\right)^{(p-1) / p}$, we complete the proof.

**Note (addendum).** The statement includes p = 1, where Minkowski's inequality reduces directly to the triangle inequality; the proof's conjugate exponent q = p/(p − 1) applies for p > 1.

**Note (addendum).** Mathematical completion (valid proof avoiding ${0}/0$ and $\infty/\infty$ division and exact $ℙ$-a.s. equality conditions): Complementing the $p = 1$ note, in `Mathlib` (`MeasureTheory.eLpNorm_add_le`; Bass (2024, Proposition 15.3), Davidson (1994, Theorem 9.27), `hansen_2022_econometrics :: Result (Minkowski's Inequality B.34)`), for $p \gt 1$ the final step divides both sides by $(𝔼\vert X + Y\vert^{p})^{(p-1)/p}$, which is invalid unless $0 \lt 𝔼\vert X + Y\vert^{p} \lt \infty$ is established *first*: if $𝔼\vert X\vert^{p} = \infty$ or $𝔼\vert Y\vert^{p} = \infty$, the right-hand side is $+\infty$ and the bound holds trivially in $[0, \infty]$; if $𝔼\vert X\vert^{p} \lt \infty$ and $𝔼\vert Y\vert^{p} \lt \infty$, the elementary bound $\vert X + Y\vert^{p} \le (2\max(\vert X\vert, \vert Y\vert))^{p} \le 2^{p}(\vert X\vert^{p} + \vert Y\vert^{p})$ (or $2^{p-1}(\vert X\vert^{p} + \vert Y\vert^{p})$ by convexity of $t \mapsto t^{p}$; Davidson (1994, Theorem 9.28)) first proves $𝔼\vert X + Y\vert^{p} \le 2^{p}(𝔼\vert X\vert^{p} + 𝔼\vert Y\vert^{p}) \lt \infty$ and hence $𝔼\vert X + Y\vert^{(p-1)q} = 𝔼\vert X + Y\vert^{p} \lt \infty$. If $𝔼\vert X + Y\vert^{p} = 0$, the bound $0 \le (𝔼\vert X\vert^{p})^{1/p} + (𝔼\vert Y\vert^{p})^{1/p}$ holds immediately; otherwise $0 \lt (𝔼\vert X + Y\vert^{p})^{(p-1)/p} \lt \infty$, legitimizing the division at the end of the Hölder chain. For $X, Y \in L^{p}(ℙ)$, equality $(𝔼\vert X + Y\vert^{p})^{1/p} = (𝔼\vert X\vert^{p})^{1/p} + (𝔼\vert Y\vert^{p})^{1/p}$ requires simultaneous equality in $\vert X + Y\vert \le \vert X\vert + \vert Y\vert$ ($XY \ge 0$ $ℙ$-a.s. on $\lbrace X + Y \ne 0\rbrace$) and in both Hölder steps (`Theorem 4.15` applied to $(\vert X\vert, \vert X + Y\vert^{p-1})$ and $(\vert Y\vert, \vert X + Y\vert^{p-1}){}$): thus for $1 \lt p \lt \infty$, equality holds if and only if $X = 0$ $ℙ$-a.s., $Y = 0$ $ℙ$-a.s., or $Y = c X$ $ℙ$-a.s. for some constant $c \gt 0$, whereas for $p = 1$, equality holds if and only if $XY \ge 0$ $ℙ$-almost surely.

**Note.** Section 4.17 Hölder's and Minkowski's Inequalities. Source passage: Ch_04/Ch_04.md, lines 1018-1022; proof lines 1024-1036; manuscript p. 99.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L338-L344). Also: [`theorem_4_16_lintegral`](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L346-L354)

---

### Definition (4.18 column vector notation)

**Depends on:** none

**Statement.**
Write an $m$-vector as

$$
    x=\left(\begin{array}{c}
    x _ {1} \cr
    x _ {2} \cr
    \vdots \cr
    x _ {m}
    \end{array}\right) .
$$

This is an element of $ℝ^{m}, m$-dimensional Euclidean space. In some cases (primarily for matrix algebra) we may use boldface $𝒙$ to indicate a vector.

**Note.** Section 4.18 Vector Notation. Source passage: Ch_04/Ch_04.md, lines 1040-1051; manuscript p. 100.

---

### Definition (4.18 transpose)

**Depends on:** Definition (4.18 column vector notation)

**Statement.**
The **transpose** of a column vector $x$ is the row vector

$$
    x^{\prime}=\left(\begin{array}{llll}
    x _ {1} & x _ {2} & \cdots & x _ {m}
    \end{array}\right) .
$$

There is diversity between fields concerning the choice of notation for the transpose. The above notation is the most common in econometrics. In statistics and mathematics the notation $x^{\top}$ is typically used.

**Note.** Section 4.18 Vector Notation. Source passage: Ch_04/Ch_04.md, lines 1053-1061; manuscript p. 100.

---

### Definition (4.18 Euclidean norm)

**Depends on:** Definition (4.18 column vector notation), Definition (4.18 transpose)

**Statement.**
The **Euclidean norm** is the Euclidean length of the vector $x$, defined as

$$
    \Vert x\Vert=\left(\sum _ {i=1}^{m} \mkern0mu x _ {i}^{2}\right)^{1 / 2}=\left(x^{\prime} x\right)^{1 / 2} .
$$

**Note (addendum).** Mathematical completion: For $x \in ℝ^{m}$, $\Vert x\Vert = (x^{\prime}x)^{1/2} \ge 0$ (`EuclideanSpace` norm in `Mathlib`; Horn and Johnson (2012, Definition 5.1.1), `hansen_2022_econometrics :: Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm)`) satisfies $\Vert x\Vert = 0 \iff x = 0$, $\Vert cx\Vert = \vert c\vert\thinspace\Vert x\Vert$ for $c \in ℝ$, and the triangle inequality (`Theorem 4.20`), equipping $ℝ^{m}$ with its canonical real Hilbert-space structure under the inner product $\langle x, y \rangle := x^{\prime}y$.

**Note.** Section 4.18 Vector Notation. Source passage: Ch_04/Ch_04.md, lines 1063-1067; manuscript p. 100.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

[Previous part](part_01.md) · [Next part](part_03.md)
