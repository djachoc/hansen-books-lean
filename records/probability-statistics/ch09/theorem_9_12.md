[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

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
