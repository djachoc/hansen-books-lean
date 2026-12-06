[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.14

**Depends on:** Definition (9.8 Edgeworth expansion), Definition (9.10 Cornish-Fisher expansion)

**Regime.** A uniform second-order Edgeworth expansion and a fixed interior quantile level. No moment condition is stated separately.

**Delivers.** Cornish–Fisher expansion of a quantile through order n to the power −1.

**Statement.**
**Theorem 9.14** Suppose the distribution of a random variable $T$ has the Edgeworth expansion

$$
    G _ {n}(x)=ℙ[T \leq x]=\Phi(x)+n^{-1 / 2} p _ {1}(x) \phi(x)+n^{-1} p _ {2}(x) \phi(x)+o\left(n^{-1}\right)
$$

uniformly in $x$. For some $\alpha \in(0,1)$ let $q _ {n}$ and $q$ be the $\alpha^{th}$ quantile of $G _ {n}(x)$ and $\Phi(x)$, respectively, that is, the solutions to $G _ {n}\left(q _ {n}\right)=\alpha$ and $\Phi(q)=\alpha$. Then

$$
    q _ {n}=q+n^{-1 / 2} p _ {11}(q)+n^{-1} p _ {21}(q)+o\left(n^{-1}\right) \qquad (9.13)
$$

where

$$
    \begin{aligned}
    & p _ {11}(x)=-p _ {1}(x)  \qquad (9.14)
    \end{aligned}
$$

$$
    \begin{aligned}
    & p _ {21}(x)=-p _ {2}(x)+p _ {1}(x) p _ {1}^{\prime}(x)-\frac{1}{2} x p _ {1}(x)^{2} . \qquad (9.15)
    \end{aligned}
$$

**Proof.**
Theorem 9.14 can be derived from the Edgeworth expansion using Taylor expansions. Evaluating the Edgeworth expansion at $q _ {n}$, substituting in (9.13), we have

$$
    \begin{aligned}
    \alpha & =G _ {n}\left(q _ {n}\right) \cr
    & =\Phi\left(q _ {n}\right)+n^{-1 / 2} p _ {1}\left(q _ {n}\right) \phi\left(q _ {n}\right)+n^{-1} p _ {2}\left(q _ {n}\right) \phi\left(q _ {n}\right)+o\left(n^{-1}\right) \cr
    & =\Phi\left(q+n^{-1 / 2} p _ {11}(q)+n^{-1} p _ {21}(q)\right) \cr
    & +n^{-1 / 2} p _ {1}\left(q+n^{-1 / 2} p _ {11}(q)\right) \phi\left(z _ {\alpha}+n^{-1 / 2} p _ {11}(q)\right) \cr
    & +n^{-1} p _ {21}(q)+o\left(n^{-1}\right) .
    \end{aligned}
$$

Next, expand $\Phi(x)$ in a second-order Taylor expansion about $q$, and $p _ {1}(x)$ and $\phi(x)$ in first-order expansions. We obtain that the above expression equals

$$
    \begin{aligned}
    & \Phi(q)+n^{-1 / 2} \phi(q)\left(p _ {11}(q)+p _ {1}(q)\right) \cr
    & +n^{-1} \phi(q)\left(p _ {21}(q)-\frac{q p _ {1}(q)^{2}}{2}+p _ {1}^{\prime}(q) p _ {11}(q)-q p _ {1}(q) p _ {11}(q)+p _ {2}(q)\right)+o\left(n^{-1}\right) .
    \end{aligned}
$$

For this to equal $\alpha$ we deduce that $p _ {11}(x)$ and $p _ {21}(x)$ must take the values given in (9.14)-(9.15).

**Note (printed slip).** In the manuscript paragraph between (9.15) and the derivation, "moments of $h(X)$ up to order 4" is printed for the specialization to Theorem 9.12; in Theorem 9.12, $h$ acts on $\theta = 𝔼[g(X)]$ rather than $X$, so "moments of $g(X)$" is meant; the order 4 is correct, because the coefficients depend only on moments of $g(X)$ up to order 4 and on derivatives of $h$ at $\theta$ up to order 3, while the order 8 in `Theorem 9.12` is its moment condition.

**Note (printed slip).** In the proof's substitution display, $\phi(z _ \alpha + n^{-1/2}p _ {11}(q))$ prints $z _ \alpha$ where this theorem denotes the $\alpha\text{th}$ standard normal quantile by $q$; read $\phi(q + n^{-1/2}p _ {11}(q))$.

**Note (printed slip).** The final summand after substitution prints $n^{-1}p _ {21}(q)$. The preceding expansion supplies $n^{-1}p _ 2(q)\phi(q)$.

**Note (addendum).** Mathematical completion (printed slips, rigorous generalized-quantile proof, and sample-mean / $t$-ratio formulas): Note first three printed slips: line 443 writes 'moments of $h(X)$ up to order 4' where $g(X)$ (plus partial derivatives of $h$ at $\theta$ up to order ${3}$) is intended in the notation of Theorem 9.11 and Theorem 9.12; line 452 switches $q$ to $z _ {\alpha}$; and line 453 writes $+ n^{-1}p _ {21}(q)$ instead of $+ n^{-1}p _ {2}(q)\phi(q)$. Assume $p _ {1} \in C^{2}(ℝ)$ and $p _ {2} \in C^{1}(ℝ)$ with $p _ {1}\phi, p _ {2}\phi$ bounded on $ℝ$ (automatically satisfied when $p _ {1}, p _ {2}$ are polynomials), fix $\epsilon \in (0, 1/2)$, and let $\alpha \in [\epsilon, 1 - \epsilon]$ with $q = \Phi^{-1}(\alpha)$ and any generalized quantile $q _ {n}$ satisfying $G _ {n}(q _ {n}-) \le \alpha \le G _ {n}(q _ {n})$. Because lines 449-466 substitute the ansatz (9.13) before proving $q _ {n} - q$ admits an expansion, we prove (9.13) rigorously (cf. Hall (1992, Theorem 2.4), `hansen_2022_econometrics :: Result (10.20 bootstrap quantile accuracy)`, and `hansen_2022_econometrics :: Theorem 10.15`): Set $\widehat{G} _ {n}(x) := \Phi(x) + n^{-1/2}p _ {1}(x)\phi(x) + n^{-1}p _ {2}(x)\phi(x)$ and $r _ {n} := \sup _ {x \in ℝ} \vert G _ {n}(x) - \widehat{G} _ {n}(x)\vert = o(n^{-1})$. (1) Continuity of $\widehat{G} _ {n}$ and $G _ {n}(q _ {n}-) \le \alpha \le G _ {n}(q _ {n})$ give $\vert\widehat{G} _ {n}(q _ {n}) - \alpha\vert \le r _ {n} = o(n^{-1})$ uniformly in $\alpha \in [\epsilon, 1 - \epsilon]$; since $\sup _ {x} \vert\widehat{G} _ {n}(x) - \Phi(x)\vert = O(n^{-1/2})$ and $\Phi^{-1}$ is uniformly continuous on $[\epsilon/2, 1 - \epsilon/2]$, $\sup _ {\alpha \in [\epsilon, 1-\epsilon]} \vert q _ {n} - q\vert \to 0$. (2) Define $q _ {n}^{\ast} := q + n^{-1/2}p _ {11}(q) + n^{-1}p _ {21}(q)$ via (9.14)-(9.15). Applying Taylor's Theorem (Theorem A.16) around $q \in [-K _ {\epsilon}, K _ {\epsilon}]$ ($K _ {\epsilon} := \Phi^{-1}(1 - \epsilon){}$) using $\Phi'(q) = \phi(q)$, $\Phi''(q) = -q\phi(q)$, and $(p _ {1}\phi)'(q) = (p _ {1}'(q) - qp _ {1}(q))\phi(q)$ cancels the $n^{-1/2}$ and $n^{-1}$ terms identically (as $-qp _ {1}(q)p _ {11}(q) - \frac{1}{2}qp _ {11}(q)^{2} = +\frac{1}{2}qp _ {1}(q)^{2}$ when $p _ {11} = -p _ {1}$) and yields $\sup _ {\alpha \in [\epsilon, 1-\epsilon]} \vert\widehat{G} _ {n}(q _ {n}^{\ast}) - \alpha\vert = O(n^{-3/2}) = o(n^{-1})$. (3) On $I _ {\epsilon} := [-K _ {\epsilon} - 1, K _ {\epsilon} + 1]$, $\phi(x) \ge c _ {\epsilon} := \phi(K _ {\epsilon} + 1) \gt 0$, so for $n$ large enough $q _ {n}, q _ {n}^{\ast} \in I _ {\epsilon}$ and $\widehat{G} _ {n}'(x) = \phi(x) + O(n^{-1/2}) \ge c _ {\epsilon}/2 \gt 0$ on $I _ {\epsilon}$; by the Mean Value Theorem (Theorem A.14), $(c _ {\epsilon}/2)\vert q _ {n} - q _ {n}^{\ast}\vert \le \vert\widehat{G} _ {n}(q _ {n}) - \widehat{G} _ {n}(q _ {n}^{\ast})\vert \le \vert\widehat{G} _ {n}(q _ {n}) - \alpha\vert + \vert\widehat{G} _ {n}(q _ {n}^{\ast}) - \alpha\vert = o(n^{-1})$ uniformly in $\alpha \in [\epsilon, 1 - \epsilon]$. *Verified specializations* (in both cases the $q^{5}$ terms in $-p _ {2}(q)$ and $-\frac{1}{2}qp _ {1}(q)^{2}$ cancel identically, confirming $\mathop{\mathrm{deg}}\nolimits(p _ {j1}) \le j + 1$ in Hall (1992, Section 2.5)): for the standardized sample mean (9.11) with $\gamma = \kappa _ {3}/\sigma^{3}$ and $\kappa = \kappa _ {4}/\sigma^{4}$, $p _ {11}(q) = \frac{1}{6}\gamma(q^{2} - 1)$ and $p _ {21}(q) = \frac{1}{24}\kappa(q^{3} - 3q) - \frac{1}{36}\gamma^{2}(2q^{3} - 5q)$; for the $(n - 1)$-divisor studentized sample mean $t$-ratio (Theorem 9.12), $p _ {11}(q) = -\frac{1}{6}\gamma(2q^{2} + 1)$ and $p _ {21}^{(n-1)}(q) = q\lbrace\frac{1}{4}(q^{2} + 1) - \frac{1}{12}\kappa(q^{2} - 3) + \frac{5}{72}\gamma^{2}(4q^{2} - 1)\rbrace$ (recovering Fisher's $\text{Student-}t _ {n-1}$ quantile expansion $q + \frac{q^{3} + q}{4n} + O(n^{-2})$ at $\gamma = \kappa = 0$).

**Note.** The Taylor expansion starts after the separate paragraph on parity and ends just before Section 9.11. Section 9.10 Cornish-Fisher Expansions. Source passage: Ch_09/Ch_09.md, lines 417-441; proof lines 445-466; manuscript p. 188.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/HermiteAndCornishFisher.lean#L1767-L1790). Also: [`theorem_9_14`](../../../lean/Hansen_PSE/Ch09/HermiteAndCornishFisher.lean#L1132-L1765)
