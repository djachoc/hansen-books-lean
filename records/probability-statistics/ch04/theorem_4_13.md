[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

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
