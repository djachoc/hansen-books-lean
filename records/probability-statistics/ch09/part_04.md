[Probability and Statistics: records](../README.md) / [`ch09`](../ch09.md) / part 4 of 4

### Theorem 9.11

**Depends on:** Definition (9.8 Edgeworth expansion), Definition (9.8 even and odd functions)

**Regime.** i.i.d. observations, finite fourth moment of g(X), four continuous derivatives of h near the mean of g(X), and the printed exponential bound B < 1.

**Delivers.** Uniform second-order Edgeworth expansion for a smooth function of sample means with population variance scaling.

**Statement.**
**Theorem 9.11** If $X _ {i} \in ℝ^{m}$ are i.i.d., for $\beta=h(\theta) \in ℝ, \theta=𝔼[g(X)] \in ℝ^{\ell}, 𝔼\Vert g(X)\Vert^{4}\lt\infty, h(u)$ has four continuous derivatives in a neighborhood of $\theta$, and $𝔼[\exp (t\Vert g(X)\Vert)] \leq B\lt1$, for $\widehat{\beta}=h(\widehat{\theta}), \widehat{\theta}=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}\right)$, $𝑽=𝔼\left[(g(X)-\theta)(g(X)-\theta)^{\prime}\right]$ and $𝑯=𝑯(\theta)$, as $n \rightarrow \infty$

$$
    ℙ\left[\frac{\sqrt{n}(\widehat{\beta}-\beta)}{\sqrt{𝑯^{\prime} 𝑽 𝑯}} \leq x\right]=\Phi(x)+n^{-1 / 2} p _ {1}(x) \phi(x)+n^{-1} p _ {2}(x) \phi(x)+o\left(n^{-1}\right)
$$

uniformly in $x$, where $p _ {1}(x)$ is an even polynomial of order 2 , and $p _ {2}(x)$ is an odd polynomial of degree 5, with coefficients depending on the moments of $g(X)$ up to order 4.

**Proof.** Not proved in source. The book says: "For a proof see Theorem 2.2 of Hall (1992)."

**Note (addendum).** The printed condition $𝔼[\exp(t\Vert g(X)\Vert)] \leq B \lt 1$ leaves $t$ unquantified, is impossible for $t \geq 0$ (since $\exp(t\Vert g(X)\Vert) \geq 1$), and for $t \lt 0$ fails to exclude lattice distributions (for which a uniform continuous Edgeworth expansion fails). Hall (1992, Theorem 2.2) instead imposes Cramér's condition on the characteristic function of $g(X)$, $\limsup _ {\Vert t\Vert\to\infty}\vert 𝔼[\exp(i t' g(X))]\vert \lt 1$.

**Note (addendum).** Mathematical completion (corrected Cramér/positivity hypotheses and omitted Bhattacharya-Rao / Hall proof): Three hypothesis corrections are required in Theorem 9.11 (Hall (1992, Theorem 2.1), Hall (1992, Theorem 2.2), and Hall (1992, Lemma 5.4); cf. `hansen_2022_econometrics :: Theorem 6.9`, `hansen_2022_econometrics :: Theorem 6.10`, and `hansen_2022_econometrics :: Theorem 10.14`): (i) the printed inequality $𝔼[\exp(t\Vert g(X)\Vert)] \le B \lt 1$ is impossible for $t \ge 0$ (since $\exp(t\Vert g(X)\Vert) \ge 1$ everywhere) and is a misprint for *multivariate Cramér's condition* $\limsup _ {\Vert t\Vert \to \infty} \vert 𝔼[\exp(it'g(X))]\vert \le B \lt 1$ (Hall (1992, Condition (2.34)), which automatically forces $𝑽 \gt 0$ since $v'𝑽v = 0$ for $v \ne 0$ would imply $\vert 𝔼[\exp(i\tau v'g(X))]\vert = 1$ for all $\tau \in ℝ$); (ii) $g : ℝ^{m} \to ℝ^{\ell}$ must be Borel measurable (extending $h$ Borel-measurably outside its $C^{4}$ neighborhood $U$ of $\theta$) and $\sigma _ {\beta}^{2} := 𝑯'𝑽𝑯 \gt 0$ must hold ($𝑯 = \nabla h(\theta) \ne 0$) so the denominator $\sqrt{𝑯'𝑽𝑯}$ is strictly positive; and (iii) $p _ {1}$ (even, degree ${\le 2}$) and $p _ {2}$ (odd, degree ${\le 5}$) depend on both the moments of $g(X)$ up to order ${4}$ and the partial derivatives of $h$ at $\theta$ up to order ${3}$. *Complete derivation* (Hall (1992, Theorem 2.1), Hall (1992, Theorem 2.2), and Hall (1992, Lemma 5.4)): Define $A(u) := (h(u) - h(\theta))/\sigma _ {\beta}$ on $U$ (so $A(\theta) = 0$ and $\mathop{\mathrm{var}}\nolimits[\nabla A(\theta)'g(X)] = 1$) and set $W _ {n} := \sqrt{n}(\widehat{\theta} - \theta) = n^{-1/2}\sum _ {i=1}^{n} (g(X _ {i}) - \theta)$. (1) *Polynomial Taylor reduction*: Under $𝔼\Vert g(X)\Vert^{4} \lt \infty$, Fuk-Nagaev / truncated Rosenthal moderate-deviation bounds (Hall (1992, Lemma 5.4)) yield $ℙ[\Vert W _ {n}\Vert \ge (c\log n)^{1/2}] = o(n^{-1})$, so $\widehat{\theta} = \theta + n^{-1/2}W _ {n} \in U$ outside probability $o(n^{-1})$ and Taylor's Theorem (Theorem A.16) gives $S _ {n} := \sqrt{n}(\widehat{\beta} - \beta)/\sigma _ {\beta} = Q _ {n}(W _ {n}) + R _ {n}$ on $\lbrace\Vert W _ {n}\Vert \lt (c\log n)^{1/2}\rbrace$, where $Q _ {n}(w) := \nabla A(\theta)'w + \frac{1}{2}n^{-1/2}D^{2}A(\theta)[w, w] + \frac{1}{6}n^{-1}D^{3}A(\theta)[w, w, w]$ and $\vert R _ {n}\vert \le Mn^{-3/2}\Vert W _ {n}\Vert^{4}$. (2) *Cumulant polynomials*: By Hall (1992, Theorem 2.1), multilinearity and index-partition counting across $i = 1, \dots, n$ give $\kappa _ {1}(Q _ {n}(W _ {n})) = n^{-1/2}c _ {1} + O(n^{-3/2})$, $\kappa _ {2}(Q _ {n}(W _ {n})) = 1 + n^{-1}c _ {2} + O(n^{-2})$, $\kappa _ {3}(Q _ {n}(W _ {n})) = n^{-1/2}c _ {3} + O(n^{-3/2})$, and $\kappa _ {4}(Q _ {n}(W _ {n})) = n^{-1}c _ {4} + O(n^{-2})$ (specifically $c _ {1} = \frac{1}{2}\mathop{\mathrm{tr}}\nolimits(\nabla^{2}A(\theta)𝑽)$ and $c _ {3} = 𝔼[(\nabla A(\theta)'(g(X) - \theta))^{3}] + 3(\nabla A(\theta)'𝑽)\nabla^{2}A(\theta)(𝑽\nabla A(\theta)){}$), producing via `Result (9.8 Gaussian Hermite transform)` the exact polynomials $p _ {1}(x) = -c _ {1} - \frac{c _ {3}}{6}He _ {2}(x)$ and $p _ {2}(x) = -\frac{c _ {2} + c _ {1}^{2}}{2}He _ {1}(x) - (\frac{c _ {4}}{24} + \frac{c _ {1}c _ {3}}{6})He _ {3}(x) - \frac{c _ {3}^{2}}{72}He _ {5}(x)$. (3) *Bhattacharya-Rao smooth-region integration*: Under $𝔼\Vert g(X)\Vert^{4} \lt \infty$ and multivariate Cramér's condition on $g(X)$, Hall (1992, Lemma 5.4) approximates $ℙ[W _ {n} \in ℛ(n, x)]$ for $ℛ(n, x) := \lbrace w \in ℝ^{\ell} : \Vert w\Vert \lt (c\log n)^{1/2},\nobreakspace\sqrt{n}A(\theta + n^{-1/2}w) \le x\rbrace$ up to $o(n^{-1})$ uniformly in $x \in ℝ$ by integrating the ${2}$-term multivariate Edgeworth signed density $\psi _ {n,2}(w)$ of $W _ {n}$ over $ℛ(n, x)$, and Taylor-expanding the curved boundary matches $\Phi(x) + n^{-1/2}p _ {1}(x)\phi(x) + n^{-1}p _ {2}(x)\phi(x) + o(n^{-1})$ uniformly in $x \in ℝ$ (improving to $O(n^{-3/2})$ when $𝔼\Vert g(X)\Vert^{5} \lt \infty$ and $h \in C^{5}$).

**Note.** Section 8.11, Theorem 8.9, defines H as the derivative of the transposed function h. Here the scalar variance is the quadratic form H′VH. Section 9.9 Edgeworth Expansion for Smooth Function Model. Source passage: Ch_09/Ch_09.md, lines 309-315; manuscript p. 186.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/EdgeworthSmoothFunction.lean#L227-L295). Also: [`theorem_9_11`](../../../lean/Hansen_PSE/Ch09/EdgeworthSmoothFunction.lean#L113-L187)

---

### Theorem 9.12

**Depends on:** Theorem 9.11, Definition (8.12 plug-in covariance matrix estimator)

**Regime.** i.i.d. data, finite eighth moment of g(X), five continuous derivatives of h, positive H′VH and the additional printed exponential bound. Inherited: Theorem 9.11.

**Delivers.** Uniform second-order Edgeworth expansion for the studentized smooth-function statistic.

**Statement.**
**Theorem 9.12** Under the asssumptions of Theorem 9.11, if in addition $𝔼\Vert g(X)\Vert^{8}\lt\infty, h(u)$ has five continuous derivatives in a neighborhood of $\theta, 𝑯^{\prime} 𝑽 𝑯\gt0$, and $𝔼\left[\exp \left(t\Vert g(X)\Vert^{2}\right)\right] \leq B\lt1$, for

$$
    T=\frac{\sqrt{n}(\widehat{\beta}-\beta)}{\sqrt{\widehat{V} _ {\beta}}}
$$

and $\widehat{V} _ {\beta}=\widehat{𝑯}^{\prime} \widehat{𝑽} \widehat{𝑯}$ as defined in Section 8.12, as $n \rightarrow \infty$

$$
    ℙ[T \leq x]=\Phi(x)+n^{-1 / 2} p _ {1}(x) \phi(x)+n^{-1} p _ {2}(x) \phi(x)+o\left(n^{-1}\right)
$$

uniformly in $x$, where $p _ {1}(x)$ is an even polynomial of order 2 , and $p _ {2}(x)$ is an odd polynomial of degree 5 , with coefficients depending on the moments of $g(X)$ up to order 8.

**Proof.**
To see that Theorem 9.11 implies Theorem 9.12, define $\bar{g}\left(X _ {i}\right)$ as the vector stacking $g\left(X _ {i}\right)$ and all squares and cross products of the elements of $g\left(X _ {i}\right)$. Set

$$
    \bar{\mu} _ {n}=\frac{1}{n} \sum _ {i=1}^{n} \bar{g}\left(X _ {i}\right) .
$$

Notice $h(\widehat{\theta}), \widehat{𝑯}=𝑯(\widehat{\theta})$ and $\widehat{𝑽}=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}\right) g\left(X _ {i}\right)^{\prime}-\widehat{\theta} \widehat{\theta}^{\prime}$ are all functions of $\bar{\mu} _ {n}$. We apply Theorem 9.11 to $\sqrt{n} \bar{h}\left(\bar{\mu} _ {n}\right)$ where

$$
    \bar{h}\left(\bar{\mu} _ {n}\right)=\frac{h(\widehat{\mu})-h(\mu)}{\sqrt{\widehat{𝑯}^{\prime} \widehat{𝑽} \widehat{𝑯}}} .
$$

The assumption $𝔼\Vert g(X)\Vert^{8}\lt\infty$ implies $𝔼\Vert\bar{g}(X)\Vert^{4}\lt\infty$, and the assumptions that $h(u)$ has five continuous derivatives and $𝑯^{\prime} 𝑽 𝑯\gt0$ imply that $\bar{h}(u)$ has four continuous derivatives. Thus the conditions of Theorem 9.11 are satisfied. Hence Theorem 9.12 follows.

**Note (printed slip).** The numerator prints $h(\widehat\mu)-h(\mu)$. The statistic just defined uses $h(\widehat\theta)-h(\theta)$.

**Note (addendum).** The printed condition $𝔼[\exp(t\Vert g(X)\Vert^2)] \leq B \lt 1$ leaves $t$ unquantified, is impossible for $t \geq 0$, and for $t \lt 0$ does not exclude lattice distributions. Because the proof applies Theorem 9.11 to the augmented vector $\bar{g}(X)$ stacking $g(X)$ and its squares and cross products, the needed hypothesis is Cramér's condition on $\bar{g}(X)$, $\limsup _ {\Vert t\Vert\to\infty}\vert 𝔼[\exp(i t' \bar{g}(X))]\vert \lt 1$.

**Note (addendum).** The proof writes $\widehat{𝑽}$ with divisor $n$, whereas Section 8.12 defines $\widehat{𝑽}$ with divisor $n-1$; rescaling $T$ by $\sqrt{(n-1)/n} = 1 - (2n)^{-1} + O(n^{-2})$ shifts the $n^{-1}$ polynomial $p _ 2(x)$ by $\frac{1}{2}x$ (preserving odd parity and degree ${5}$).

**Note (addendum).** Mathematical completion (vech stacking, polynomial Cramér condition, $n$ vs $n - 1$ divisor, and studentized polynomials): Five details complete the reduction to Theorem 9.11 (Hall (1992, Section 2.4) and Hall (1992, Section 2.6); cf. `hansen_2022_econometrics :: Theorem 7.15` and `hansen_2022_econometrics :: Theorem 10.15`): (1) *Non-redundant* $\mathop{\mathrm{vech}}\nolimits$ *stacking and Cramér condition*: As in Theorem 9.11, $𝔼[\exp(t\Vert g(X)\Vert^{2})] \le B \lt 1$ is a misprint for multivariate Cramér's condition on $\bar{g}(X)$. When ${\ell \ge 2}$, $\bar{g}(X) \in ℝ^{\ell + \ell(\ell+1)/2}$ must stack $g(X)$ with only the *distinct* upper-triangular products $\mathop{\mathrm{vech}}\nolimits(g(X)g(X)') = (g _ {a}(X)g _ {b}(X)) _ {1 \le a \le b \le \ell}$ (including both $g _ {a}g _ {b}$ and $g _ {b}g _ {a}$ confines $\bar{g}(X)$ to a proper linear subspace where Cramér's condition fails identically). Even with $\mathop{\mathrm{vech}}\nolimits$, $\bar{g}(X)$ lies on a quadratic manifold of Lebesgue measure zero; Hall (1992, Section 2.4) proves via oscillatory-integral decay that $\limsup _ {\Vert s\Vert + \Vert S\Vert \to \infty} \vert 𝔼[\exp(is'g(X) + iS'\mathop{\mathrm{vech}}\nolimits(g(X)g(X)'))]\vert \lt 1$ holds whenever $g(X)$ has a nontrivial absolutely continuous component on $ℝ^{\ell}$. (2) *Verifying* $\bar{h}(\bar{\mu}) = 0$ *and unit asymptotic variance*: In line 348, $\widehat{\mu}, \mu$ denote $\widehat{\theta}, \theta$; writing $\bar{\mu} = 𝔼[\bar{g}(X)] = (\theta', \mathop{\mathrm{vech}}\nolimits(𝑽 + \theta\theta')')'$ and $\bar{h}(u, S) = (h(u) - h(\theta))/\sqrt{𝑯(u)'(S - uu')𝑯(u)}$ on the open neighborhood $U _ {\bar{\mu}}$ where $𝑯(u)'(S - uu')𝑯(u) \gt \frac{1}{2}𝑯'𝑽𝑯 \gt 0$, we have $\bar{h}(\bar{\mu}) = 0$, $\partial\bar{h}/\partial u(\bar{\mu}) = (𝑯'𝑽𝑯)^{-1/2}𝑯$, and $\partial\bar{h}/\partial\mathop{\mathrm{vech}}\nolimits(S)(\bar{\mu}) = 0$, so $\bar{𝑯}'\bar{𝑽}\bar{𝑯} = 1$. (3) *Zero-denominator guard and* $n$ *vs* $n - 1$ *divisor*: Defining $T := 0$ on $\lbrace\widehat{V} _ {\beta} \le 0\rbrace$ alters $ℙ[T \le x]$ by at most $ℙ[\bar{\mu} _ {n} \notin U _ {\bar{\mu}}] = O(n^{-2}) = o(n^{-1})$ under $𝔼\Vert g(X)\Vert^{8} \lt \infty$. Also, line 329 cites `Definition (8.12 plug-in covariance matrix estimator)` (which uses divisor $n - 1$, $\widehat{𝑽} _ {n-1} = \frac{n}{n-1}\widehat{𝑽} _ {n}$), whereas line 345 uses divisor $n$: since $T _ {n-1} = \sqrt{1 - 1/n}\thinspace T _ {n}$ and $x(1 - 1/n)^{-1/2} = x + \frac{x}{2n} + O(n^{-2})$, Taylor-expanding $ℙ[T _ {n-1} \le x] = ℙ[T _ {n} \le x(1 - 1/n)^{-1/2}]$ leaves $p _ {1}(x)$ unchanged and adds $+\frac{1}{2}x$ to $p _ {2}(x)$ (preserving odd parity and degree ${\le 5}$). (4) *Actual moment dependence*: Because $\partial\bar{h}/\partial\mathop{\mathrm{vech}}\nolimits(S)(\bar{\mu}) = 0$, every factor of $\sqrt{n}(\widehat{𝑽} - 𝑽)$ in $T$ carries an extra $n^{-1/2}$, so moments of $g(X)$ of orders ${5}\text{–}{8}$ enter only at $O(n^{-3/2})$ and $p _ {1}, p _ {2}$ depend only on moments of $g(X)$ up to order ${4}$ and derivatives of $h$ at $\theta$ up to order ${3}$ (and dedicated arguments noted in Hall (1992, Section 2.6) relax $𝔼\Vert g(X)\Vert^{8} \lt \infty$ to $𝔼\Vert g(X)\Vert^{4} \lt \infty$). (5) *Explicit studentized sample-mean polynomials*: For scalar $g(x) = x$, $h(u) = u$ with skewness $\gamma = \kappa _ {3}/\sigma^{3}$ and excess kurtosis $\kappa = \kappa _ {4}/\sigma^{4}$, Hall (1992, Section 2.6) gives $p _ {1}(x) = \frac{1}{6}\gamma(2x^{2} + 1)$ (opposite $x^{2}$ sign to non-studentized $-\frac{1}{6}\gamma(x^{2} - 1)$!) and $p _ {2}^{(n)}(x) = x\lbrace\frac{1}{12}\kappa(x^{2} - 3) - \frac{1}{18}\gamma^{2}(x^{4} + 2x^{2} - 3) - \frac{1}{4}(x^{2} + 3)\rbrace$ for divisor $n$ vs $p _ {2}^{(n-1)}(x) = p _ {2}^{(n)}(x) + \frac{1}{2}x = x\lbrace\frac{1}{12}\kappa(x^{2} - 3) - \frac{1}{18}\gamma^{2}(x^{4} + 2x^{2} - 3) - \frac{1}{4}(x^{2} + 1)\rbrace$ for divisor $n - 1$ (matching Student's $t _ {n-1}$ in Theorem 5.20 at $\gamma = \kappa = 0$).

**Note.** The following paragraph applies Theorem 9.11 to augmented sample moments, including squares and cross products. Section 8.12 on folio 172 gives the plug-in estimates of H and V. Section 9.9 Edgeworth Expansion for Smooth Function Model. Source passage: Ch_09/Ch_09.md, lines 323-335; proof lines 339-351; manuscript p. 186.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/EdgeworthStudentized.lean#L14-L92). Also: [`theorem_9_12_core`](../../../lean/Hansen_PSE/Ch09/EdgeworthStudentized.lean#L125-L154), [`theorem_9_12`](../../../lean/Hansen_PSE/Ch09/EdgeworthStudentized.lean#L94-L123)

---

### Result (9.9 normal approximation errors for t-ratios)

**Depends on:** Theorem 9.12, Definition (9.8 even and odd functions)

**Regime.** Studentized statistic with the second-order expansion and parity of the correction polynomials in Theorem 9.12.

**Delivers.** Normal approximation error of order n to the power −1/2 for T and order n to the power −1 for its absolute value.

**Statement.**
Theorem 9.12 is an Edgeworth expansion for a standard t-ratio.
One implication is that when the normal distribution $\Phi(x)$ is used as an approximation to the actual distribution $ℙ[T \leq x]$, the error is

$$
    ℙ[T \leq x]-\Phi(x)=n^{-1 / 2} p _ {1}(x) \phi(x)+O\left(n^{-1}\right)=O\left(n^{-1 / 2}\right) .
$$

Thus when the normal distribution $2 \Phi(x)-1$ is used as an approximation to the actual distribution $ℙ[\vert T\vert \leq x]$, the error is

$$
    ℙ[\vert T\vert \leq x]-(2 \Phi(x)-1)=n^{-1} 2 p _ {2}(x) \phi(x)+o\left(n^{-1}\right)=O\left(n^{-1}\right) .
$$

**Proof.**
Sometimes we are interested in the distribution of the absolute value of the t-ratio $\vert T\vert$. It has the distribution

$$
    ℙ[\vert T\vert \leq x]=ℙ[-x \leq T \leq x]=ℙ[T \leq x]-ℙ[T\lt x] .
$$

From Theorem 9.12 we find that this equals

$$
    \begin{aligned}
    & \Phi(x)+n^{-1 / 2} p _ {1}(x) \phi(x)+n^{-1} p _ {2}(x) \phi(x) \cr
    & -\left(\Phi(-x)+n^{-1 / 2} p _ {1}(-x) \phi(-x)+n^{-1} p _ {2}(-x) \phi(-x)\right)+o\left(n^{-1}\right) \cr
    & =2 \Phi(x)-1+n^{-1} 2 p _ {2}(x) \phi(x)+o\left(n^{-1}\right)
    \end{aligned}
$$

where the equality holds since $\Phi(-x)=1-\Phi(x), \phi(-x)=\phi(x), p _ {1}(-x)=p _ {1}(x)$ (since $\phi$ and $p _ {1}$ are even functions) and $p _ {2}(-x)=-p _ {2}(x)$ (since $p _ {2}$ is an odd function).

What is occurring is that the $O\left(n^{-1 / 2}\right)$ skewness term affects the two distributional tails equally and offsetting. One tail has extra probability and the other has too little (relative to the normal approximation) so they offset. On the other hand the $O\left(n^{-1}\right)$ kurtosis term affects the two tails equally with the same sign, so the effect doubles (either both tails have too much probability or both have too little probability relative to the normal).

**Note (printed slip).** The subtracted probability prints $ℙ[T\lt x]$. The interval on the same line requires $ℙ[T\lt-x]$.

**Note (addendum).** Mathematical completion (printed sign typo, $x \ge 0$ guard, jump bound, and parity cancellation): Note first a printed typo on line 363, which writes $ℙ[T \le x] - ℙ[T \lt x]$ instead of $ℙ[T \le x] - ℙ[T \lt -x]$. Two mathematical qualifications complete the two-sided derivation (Hall (1992, Section 2.3); cf. `hansen_2022_econometrics :: Definition (7.12 asymptotically pivotal statistic)`, `hansen_2022_econometrics :: Result (7.19 one-sided and two-sided coverage errors)`, `hansen_2022_econometrics :: Definition (10.20 asymptotic refinement)`, and `hansen_2022_econometrics :: Result (10.20 accuracy of nonstudentized intervals)`): (1) *Domain* $x \ge 0$: Both $ℙ[\vert T\vert \le x] = ℙ[-x \le T \le x]$ and $ℙ[\vert T\vert \le x] - (2\Phi(x) - 1) = 2n^{-1}p _ {2}(x)\phi(x) + o(n^{-1})$ hold only for $x \ge 0$ (for $x \lt 0$, $ℙ[\vert T\vert \le x] = 0$ while $2\Phi(x) - 1 \lt 0$, an $O(1)$ discrepancy). (2) *Strict lower tail* $ℙ[T \lt -x]$ *vs CDF* $G _ {n}(-x) = ℙ[T \le -x]$: Because the $o(n^{-1})$ remainder in Theorem 9.12 holds *uniformly* over $y \in ℝ$ (thanks to Cramér's condition) and $\widehat{G} _ {n}(y) := \Phi(y) + n^{-1/2}p _ {1}(y)\phi(y) + n^{-1}p _ {2}(y)\phi(y)$ is globally Lipschitz on $ℝ$, sandwiching $G _ {n}(-x - n^{-2}) \le ℙ[T \lt -x] \le G _ {n}(-x)$ gives $\sup _ {x \ge 0} \vert ℙ[T \lt -x] - \widehat{G} _ {n}(-x)\vert = o(n^{-1})$ (in particular $\sup _ {y \in ℝ} ℙ[T = y] = o(n^{-1}){}$). Using $\Phi(-x) = 1 - \Phi(x)$ and $\phi(-x) = \phi(x)$ (`Result (5.2 standard normal symmetry)`), $p _ {1}(-x) = p _ {1}(x)$, and $p _ {2}(-x) = -p _ {2}(x)$ then cancels $n^{-1/2}p _ {1}$ and doubles $n^{-1}p _ {2}$ uniformly over $x \in [0, \infty)$ (moreover, when a ${3}$-term Edgeworth expansion holds, $p _ {3}$ is again even so $n^{-3/2}p _ {3}$ also cancels, sharpening the two-sided remainder to $o(n^{-3/2})$, and to $O(n^{-2})$ when the ${3}$-term remainder is itself $O(n^{-2})$ as in Hall (1992, Section 2.3)).

**Note.** The signed-statistic error follows directly by subtraction. The next page compares the two tails and uses the parity of both correction terms. Section 9.9 Edgeworth Expansion for Smooth Function Model. Source passage: Ch_09/Ch_09.md, lines 353-358, 377-381; proof lines 360-376, 383-383; manuscript p. 186-187.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/HermiteAndCornishFisher.lean#L528-L828). Also: [`result_9_9_normal_approximation_errors_t_leading`](../../../lean/Hansen_PSE/Ch09/HermiteAndCornishFisher.lean#L830-L938)

---

### Theorem 9.13

**Depends on:** Definition (9.8 Edgeworth expansion)

**Regime.** An Edgeworth expansion for T through order 1/a_n and a difference X − T of order o_p(1/a_n). No moment condition is stated.

**Delivers.** Claimed transfer of the first Edgeworth correction from T to X.

**Statement.**
**Theorem 9.13** Suppose the distribution of a random variable $T$ has the Edgeworth expansion

$$
    ℙ[T \leq x]=\Phi(x)+a _ {n}^{-1} p _ {1}(x) \phi(x)+o\left(a _ {n}^{-1}\right)
$$

and a random variable $X$ satisfies $X=T+o _ {p}\left(a _ {n}^{-1}\right)$. Then $X$ has the Edgeworth expansion

$$
    ℙ[X \leq x]=\Phi(x)+a _ {n}^{-1} p _ {1}(x) \phi(x)+o\left(a _ {n}^{-1}\right) .
$$

**Proof.**
To prove this result, the assumption $X=T+o _ {p}\left(a _ {n}^{-1}\right)$ means that for any ${\epsilon\gt0}$ there is $n$ sufficiently large such that $ℙ\left[\vert X-T\vert\gt a _ {n}^{-1} \epsilon\right] \leq \epsilon$. Then

$$
    \begin{aligned}
    ℙ[X \leq x] & \leq ℙ\left[X \leq x,\vert X-T\vert \leq a _ {n}^{-1} \epsilon\right]+\epsilon \cr
    & \leq ℙ\left[T \leq x+a _ {n}^{-1} \epsilon\right]+\epsilon \cr
    & =\Phi\left(x+a _ {n}^{-1} \epsilon\right)+a _ {n}^{-1} p _ {1}\left(x+a _ {n}^{-1} \epsilon\right) \phi\left(x+a _ {n}^{-1} \epsilon\right)+\epsilon+o\left(a _ {n}^{-1}\right) \cr
    & \leq \Phi(x)+a _ {n}^{-1} p _ {1}(x) \phi(x)+\frac{a _ {n}^{-1} \epsilon}{\sqrt{2 \pi}}+\epsilon+o\left(a _ {n}^{-1}\right) \cr
    & \leq \Phi(x)+a _ {n}^{-1} p _ {1}(x) \phi(x)+o\left(a _ {n}^{-1}\right)
    \end{aligned}
$$

the last inequality since $\epsilon$ is arbitrary. Similarly, $ℙ[X \leq x] \geq \Phi(x)+n^{-1 / 2} p _ {1}(x) \phi(x)+o\left(a _ {n}^{-1}\right)$.

**Note (printed slip).** The last lower bound prints $n^{-1/2}$ where the statement and upper bound use $a _ n^{-1}$.

**Note (addendum).** Both the theorem and proof fail under $X - T = o _ p(a _ n^{-1})$ alone: in the proof, $+\epsilon$ (bounding $ℙ[\vert X-T\vert \gt a _ n^{-1}\epsilon]$) is absorbed into $o(a _ n^{-1})$, which requires $ℙ[\vert X-T\vert \gt a _ n^{-1}\epsilon] = o(a _ n^{-1})$ for every ${\epsilon \gt 0}$ (with $a _ n \to \infty$), not merely $o(1)$. For example, if $T \sim \mathrm{N}(0,1)$ and $X = T + B _ n$ where $B _ n \sim \mathrm{Bernoulli}(a _ n^{-1/2})$ is independent of $T$, then $X - T = o _ p(a _ n^{-1})$ as $a _ n \to \infty$, yet $ℙ[X \leq 0] - \Phi(0) = -(\Phi(0)-\Phi(-1))a _ n^{-1/2}$ is not $o(a _ n^{-1})$.

**Note (addendum).** Mathematical completion (counterexample to bare $o _ {p}(a _ {n}^{-1})$ and complete uniform Edgeworth transfer proof): Assume $a _ {n} \gt 0$ with $a _ {n} \to \infty$ as $n \to \infty$ (note also two prose/proof typos: line 385 writes $O _ {p}(a _ {n})$ and $O(a _ {n})$ instead of $o _ {p}(a _ {n}^{-1})$ and $o(a _ {n}^{-1})$, and line 411 writes $n^{-1/2}$ for $a _ {n}^{-1}$). Crucially, as stated under `Definition (8.14 little o in probability)`, $X _ {n} = T _ {n} + o _ {p}(a _ {n}^{-1})$ means only $ℙ[\vert X _ {n} - T _ {n}\vert \gt a _ {n}^{-1}\epsilon] = o(1)$, under which Theorem 9.13 is *false* (in line 406, the additive $+\epsilon = O(1)$ cannot be absorbed into $o(a _ {n}^{-1})$!): take $a _ {n} = \sqrt{n}$, $T _ {n} \sim \mathrm{N}(0, 1)$ ($p _ {1} \equiv 0$), and $X _ {n} = T _ {n} + \sqrt{n}B _ {n}$ with $B _ {n} \sim \mathrm{Bernoulli}(n^{-1/2})$ independent of $T _ {n}$; then $ℙ[\sqrt{n}\vert X _ {n} - T _ {n}\vert \gt \epsilon] = n^{-1/2} \to 0$ so $X _ {n} - T _ {n} = o _ {p}(n^{-1/2})$, yet $ℙ[X _ {n} \le 0] = \frac{1}{2}(1 - n^{-1/2}) + n^{-1/2}\Phi(-\sqrt{n}) = \Phi(0) - \frac{1}{2}n^{-1/2} + O(e^{-n/2}) \ne \Phi(0) + o(n^{-1/2})$! Following Hall (1992, Section 2.7) (cf. `hansen_2022_econometrics :: Theorem 7.15` and `hansen_2022_econometrics :: Theorem 10.15`), strengthen the perturbation hypothesis to the tail-probability bound $\delta _ {n}(\epsilon) := ℙ[\vert X _ {n} - T _ {n}\vert \gt a _ {n}^{-1}\epsilon] = o(a _ {n}^{-1})$ for every fixed ${\epsilon \gt 0}$ (which holds by Markov's inequality Theorem 7.3 whenever $𝔼\vert a _ {n}(X _ {n} - T _ {n})\vert^{r} = o(a _ {n}^{-1})$ for some $r \gt 0$), and assume $p _ {1}$ is a polynomial (so $g _ {1}(u) := p _ {1}(u)\phi(u)$ is globally Lipschitz with $L := \sup _ {u \in ℝ} \vert g _ {1}'(u)\vert \lt \infty$, supplying the variation term omitted in line 406) and $r _ {n} := \sup _ {y \in ℝ} \vert ℙ[T _ {n} \le y] - \Phi(y) - a _ {n}^{-1}g _ {1}(y)\vert = o(a _ {n}^{-1})$. *Complete proof*: For any ${\epsilon \gt 0}$ and $x \in ℝ$, $\lbrace X _ {n} \le x\rbrace \subseteq \lbrace T _ {n} \le x + a _ {n}^{-1}\epsilon\rbrace \cup \lbrace\vert X _ {n} - T _ {n}\vert \gt a _ {n}^{-1}\epsilon\rbrace$ and $\lbrace T _ {n} \le x - a _ {n}^{-1}\epsilon\rbrace \subseteq \lbrace X _ {n} \le x\rbrace \cup \lbrace\vert X _ {n} - T _ {n}\vert \gt a _ {n}^{-1}\epsilon\rbrace$, while the Mean Value Theorem (Theorem A.14) gives $\vert\Phi(x \pm a _ {n}^{-1}\epsilon) - \Phi(x)\vert \le (\epsilon/\sqrt{2\pi})a _ {n}^{-1}$ and $a _ {n}^{-1}\vert g _ {1}(x \pm a _ {n}^{-1}\epsilon) - g _ {1}(x)\vert \le L\epsilon a _ {n}^{-2}$. Hence $\sup _ {x \in ℝ} \vert ℙ[X _ {n} \le x] - \Phi(x) - a _ {n}^{-1}g _ {1}(x)\vert \le (\epsilon/\sqrt{2\pi})a _ {n}^{-1} + L\epsilon a _ {n}^{-2} + r _ {n} + \delta _ {n}(\epsilon)$; multiplying by $a _ {n}$, taking $\limsup _ {n \to \infty}$, and letting ${\epsilon \downarrow 0}$ yields $\lim _ {n \to \infty} a _ {n}\sup _ {x \in ℝ} \vert ℙ[X _ {n} \le x] - \Phi(x) - a _ {n}^{-1}p _ {1}(x)\phi(x)\vert = 0$.

**Note.** The inequality argument directly follows the theorem and ends with the lower bound just before Section 9.10. Section 9.9 Edgeworth Expansion for Smooth Function Model. Source passage: Ch_09/Ch_09.md, lines 387-397; proof lines 399-411; manuscript p. 187.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/HermiteAndCornishFisher.lean#L942-L1089)

---

### Definition (9.10 Cornish-Fisher expansion)

**Depends on:** Definition (9.8 Edgeworth expansion)

**Statement.**
The previous two sections described expansions for distribution functions. For some purposes it is useful to have similar expansions for the quantiles of the distribution function. Such expansions are known as Cornish-Fisher expansions. Recall, the $\alpha^{th}$ quantile of a continuous distribution $F(x)$ is the solution to $F(q)=\alpha$. Suppose that a statistic $T$ has distribution $G _ {n}(x)=ℙ[T \leq x]$. For any $\alpha \in(0,1)$ its $\alpha^{th}$ quantile $q _ {n}$ is the solution to $G _ {n}\left(q _ {n}\right)=\alpha$. A Cornish-Fisher expansion expresses $q _ {n}$ in terms of the $\alpha^{th}$ normal quantile $q$ plus approximation error terms.

**Note (addendum).** Mathematical completion: Even for a continuous CDF $F$, $F(q) = \alpha$ (`Definition (2.9 quantiles and percentiles)`) has a unique root only if $F$ is strictly increasing at $q$ (true for $\Phi$, since $\Phi'(q) = \phi(q) \gt 0$), and a finite-sample statistic $T$ need not have a continuous CDF $G _ {n}$ (even under Cramér's condition, e.g., mixtures with atoms of size $o(n^{-1})$ or discrete studentized values), so $G _ {n}(q _ {n}) = \alpha$ need not admit an exact solution; well-posedness for every $\alpha \in (0, 1)$ is obtained via the generalized left-continuous quantile $q _ {n}(\alpha) := \inf\lbrace x \in ℝ : G _ {n}(x) \ge \alpha\rbrace$ (Hall (1992, Section 2.5); cf. `hansen_2022_econometrics :: Result (10.20 bootstrap quantile accuracy)`), which always lies in $ℝ$ and satisfies $G _ {n}(q _ {n}(\alpha)-) \le \alpha \le G _ {n}(q _ {n}(\alpha))$ by right-continuity of $G _ {n}$ (Theorem 2.2). Moreover, as proved in Hall (1992, Section 2.5), Cornish-Fisher expansions hold uniformly over compact interior quantile intervals $\alpha \in [\epsilon, 1 - \epsilon]$ ($0 \lt \epsilon \lt 1/2$), but *cannot* hold uniformly over all $\alpha \in (0, 1)$ because for a right-skewed sample mean (${\gamma \gt 0}$), $q + n^{-1/2}\frac{\gamma}{6}(q^{2} - 1) \to +\infty$ as ${\alpha \downarrow 0}$ ($q = \Phi^{-1}(\alpha) \to -\infty$), violating monotonicity.

**Note.** Section 9.10 Cornish-Fisher Expansions. Source passage: Ch_09/Ch_09.md, lines 415-415; manuscript p. 187.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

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

---

### Definition (9.11 matrix square root)

**Depends on:** none

**Statement.**
The matrix $𝑨^{1 / 2}$ is called a matrix square root of $𝑨$ and is defined as a solution to $𝑨^{1 / 2} 𝑨^{1 / 2 \prime}=𝑨$.

**Note (addendum).** Mathematical completion: A real matrix $𝑨 \in ℝ^{k \times k}$ admits a real factor $𝑩 = 𝑨^{1/2} \in ℝ^{k \times k}$ solving $𝑩𝑩' = 𝑨$ if and only if $𝑨$ is symmetric positive semidefinite ($𝑨' = 𝑨$ and $x'𝑨x = \Vert 𝑩'x\Vert^{2} \ge 0$ for all $x \in ℝ^{k}$; Horn and Johnson (2012, Theorem 7.2.7); cf. `hansen_2022_econometrics :: Definition (A.13 matrix square root)`, `hansen_2022_econometrics :: Theorem A.2`, and `hansen_2022_econometrics :: Theorem A.4`). The factor $𝑩$ is determined only up to right-multiplication by an orthogonal matrix $𝑼 \in O(k)$ ($(𝑩𝑼)(𝑩𝑼)' = 𝑩𝑩' = 𝑨$): requiring $𝑨^{1/2}$ to be symmetric positive semidefinite singles out the *unique* spectral square root $𝑨 _ {\mathrm{sym}}^{1/2} = 𝑸\boldsymbol{\Lambda}^{1/2}𝑸'$ (Horn and Johnson (2012, Theorem 7.2.6), where $𝑨 = 𝑸\boldsymbol{\Lambda}𝑸'$ with $𝑸'𝑸 = 𝑰 _ {k}$ and $\boldsymbol{\Lambda} = \mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, \dots, \lambda _ {k}) \ge 0$), whereas requiring lower triangularity with positive diagonal when $𝑨 \gt 0$ singles out the unique Cholesky factor (Horn and Johnson (2012, Corollary 7.2.9)). When $𝑨 \gt 0$, every square root $𝑩$ is nonsingular and $𝑨^{-1/2} := 𝑩^{-1}$ satisfies $𝑨^{-1/2}𝑨(𝑨^{-1/2})' = 𝑰 _ {k}$ and $(𝑨^{-1/2})'𝑨^{-1/2} = 𝑨^{-1}$, while $(𝑨^{-1/2})' = 𝑨^{-1/2}$ holds specifically for $𝑨 _ {\mathrm{sym}}^{1/2}$.

**Note.** The definition occurs inside the proof of Theorem 9.3. Section 9.11 Technical Proofs. Source passage: Ch_09/Ch_09.md, lines 477-477; manuscript p. 188.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (9.11 expectation equality)

**Depends on:** none

**Regime.** Nonnegative random variable with finite expectation.

**Delivers.** Expectation as the integral of the upper-tail probability.

**Statement.**
We first establish the following Expectation Equality.
For any non-negative random variable $X$ with $𝔼[X]\lt\infty$,

$$
    𝔼[X]=\int _ {0}^{\infty} ℙ[X\gt u] d u . \qquad (9.16)
$$

**Proof.**
To show this, let $F(u)$ be the distribution function of $X$ and set $F^{\ast}(u)=1-F(u)$. By integration by parts

$$
    𝔼[X]=\int _ {0}^{\infty} u d F(u)=-\int _ {0}^{\infty} u d F^{\ast}(u)=-\left[u F^{\ast}(u)\right] _ {0}^{\infty}+\int _ {0}^{\infty} F^{\ast}(u) d u=\int _ {0}^{\infty} ℙ[X\gt u] d u .
$$

**Note (addendum).** Mathematical completion (Stieltjes boundary justification, unconditional Tonelli proof, and $L^{p}$ layer-cake formula): In the printed Stieltjes proof under $X \ge 0$ and $𝔼[X] \lt \infty$, any point mass at $u = 0$ contributes $0 \cdot ℙ[X = 0] = 0$, so $𝔼[X] = \int _ {(0, \infty)} u\thinspace dF(u)$; on $(0, M]$, Riemann-Stieltjes integration by parts gives $\int _ {(0, M]} u\thinspace dF(u) = -MF^{\ast}(M) + \int _ {0}^{M} F^{\ast}(u)\thinspace du$, where $0 \le MF^{\ast}(M) = Mℙ[X \gt M] \le 𝔼[X\mathbb{1}\lbrace X \gt M\rbrace] \to 0$ as $M \to \infty$ by `Definition (9.5 integrable random variable)` (Theorem A.26) while $\int _ {0}^{M} F^{\ast}(u)\thinspace du \uparrow \int _ {0}^{\infty} ℙ[X \gt u]\thinspace du$ by Theorem A.25. More generally (cf. `hansen_2022_econometrics :: Result (Expectation Equality B.26)` and `MeasureTheory.lintegral_eq_lintegral_meas_lt` in `Mathlib`), writing $X(\omega) = \int _ {0}^{\infty} \mathbb{1}\lbrace X(\omega) \gt u\rbrace\thinspace du$ for all $\omega \in \Omega$ and applying Tonelli's theorem (Davidson (1994, Theorem 4.21)) on $(\Omega \times (0, \infty), ℱ \otimes ℬ((0, \infty)), ℙ \otimes \lambda)$ to the product-measurable indicator $(\omega, u) \mapsto \mathbb{1}\lbrace X(\omega) \gt u\rbrace$ (measurable via $\lbrace X \gt u\rbrace = \bigcup _ {q \in ℚ _ {\gt0}} (\lbrace X \gt q\rbrace \times (0, q)){}$) establishes $𝔼[X] = \int _ {0}^{\infty} ℙ[X \gt u]\thinspace du = \int _ {0}^{\infty} ℙ[X \ge u]\thinspace du \in [0, \infty]$ unconditionally for *every* nonnegative random variable $X \ge 0$ (as needed when Theorem 9.8 applies (9.16) to $\vert Z\vert$), and substituting $X^{p} = \int _ {0}^{\infty} pu^{p-1}\mathbb{1}\lbrace X \gt u\rbrace\thinspace du$ yields $𝔼[X^{p}] = \int _ {0}^{\infty} pu^{p-1}ℙ[X \gt u]\thinspace du$ for every $p \gt 0$.

**Note.** The integration-by-parts calculation inside the proof of Theorem 9.8 ends before the CDFs of the convergent sequence are introduced. Section 9.11 Technical Proofs. Source passage: Ch_09/Ch_09.md, lines 567-572; proof lines 574-578; manuscript p. 190.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L75-L85). Also: [`result_9_11_expectation_equality_le_rpow`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L87-L113), [`result_9_11_expectation_equality_lintegral`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L66-L73)

---

[Previous part](part_03.md) · End of [`ch09`](../ch09.md)
