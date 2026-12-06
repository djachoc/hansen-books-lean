[Probability and Statistics: records](../README.md) / [`ch09`](../ch09.md) / part 2 of 4

### Theorem 9.4

**Depends on:** Theorem 9.2, Theorem 4.19, Theorem 8.4

**Regime.** Independent centered vectors with uniformly bounded moments of order 2 + delta and average covariance converging to a positive definite matrix, as printed.

**Delivers.** Multivariate normal weak limit of the sample mean scaled by the square root of n.

**Statement.**
**Theorem 9.4** Suppose $X _ {n i} \in ℝ^{k}$ are independent but not necessarily identically distributed with expectations $𝔼\left[X _ {n i}\right]=0$ and covariance matrices $\Sigma _ {n i}=𝔼\left[X _ {n i} X _ {n i}^{\prime}\right]$. Set $\bar{\Sigma} _ {n}=n^{-1} \sum _ {i=1}^{n} \Sigma _ {n i}$. Suppose

$$
    \bar{\Sigma} _ {n} \rightarrow \Sigma\gt0
$$

and for some ${\delta\gt0}$

$$
    \sup _ {n, i} 𝔼\left\Vert X _ {n i}\right\Vert^{2+\delta}\lt\infty . \qquad (9.7)
$$

Then as $n \rightarrow \infty$

$$
    \sqrt{n} \bar{X} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma) .
$$

**Referenced equations:**

$$
    \sup _ {n, i} 𝔼\left\vert X _ {n i}\right\vert^{2+\delta}\lt\infty . \qquad (9.3)
$$

$$
    \frac{\bar{\sigma} _ {n}^{2}}{n}=n^{-1} \sum _ {i=1}^{n} \sigma _ {n i}^{2} \rightarrow \sigma^{2}\lt\infty . \qquad (9.5)
$$

**Proof.**
Set $\lambda \in ℝ^{k}$ with $\lambda^{\prime} \lambda=1$ and define $U _ {n i}=\lambda^{\prime} X _ {n i}$. Using the Schwarz inequality (Theorem 4.19) and Assumption (9.7) we obtain

$$
    \sup _ {n, i} 𝔼\left\vert U _ {n i}\right\vert^{2+\delta}=\sup _ {n, i} 𝔼\left\vert\lambda^{\prime} X _ {n i}\right\vert^{2+\delta} \leq\Vert\lambda\Vert^{2+\delta} \sup _ {n, i} 𝔼\left\Vert X _ {n i}\right\Vert^{2+\delta}=\sup _ {n, i} 𝔼\left\Vert X _ {n i}\right\Vert^{2+\delta}\lt\infty
$$

which is (9.3). Notice that

$$
    \frac{1}{n} \sum _ {i=1}^{n} 𝔼\left[U _ {n i}^{2}\right]=\lambda^{\prime} \frac{1}{n} \sum _ {i=1}^{n} \Sigma _ {n i} \lambda=\lambda^{\prime} \bar{\Sigma} _ {n} \lambda \rightarrow \lambda^{\prime} \Sigma \lambda
$$

which is (9.5). Since the $U _ {n i}$ are independent, by Theorem 8.5,

$$
    \lambda^{\prime} \sqrt{n} \bar{X} _ {n}=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} U _ {n i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \lambda^{\prime} \Sigma \lambda\right)=\lambda^{\prime} Z
$$

where $Z \sim \mathrm{\nobreakspace N}(0, \Sigma)$. Since this holds for all $\lambda$, the conditions of Theorem 8.4 are satisfied and we deduce that

$$
    \sqrt{n}\bar{X} _ {n} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma)
$$

as stated.

**Note (printed slip).** The proof cites Theorem 8.5, which assumes i.i.d. observations. The preceding two displays check the heterogeneous scalar hypotheses of Theorem 9.2.

**Note (addendum).** The statement prints $\bar{\Sigma} _ n \to \Sigma \gt 0$ (strictly positive definite), whereas the paragraph immediately following Theorem 9.4 in the text notes that $\Sigma$ may be singular (${\Sigma \geq 0}$), and the Cramér–Wold proof via Theorem 9.2 holds for positive semidefinite ${\Sigma \geq 0}$.

**Note (addendum).** Mathematical completion ($\text{singular-}\Sigma$ statement fix, cross-reference correction, and uncentered extension): Three points clarify the statement and proof (cf. `hansen_2022_econometrics :: Theorem 6.5`): (1) *Allowing singular* ${\Sigma \ge 0}$: Line 114 prints $\bar{\Sigma} _ {n} \to \Sigma \gt 0$, contradicting line 129's explicit remark that Theorem 9.4 'allows the covariance matrix $\Sigma$ to be singular'; the operative hypothesis used in the proof is simply entrywise convergence $\bar{\Sigma} _ {n} \to \Sigma \in ℝ^{k \times k}$ (finite), because each $\Sigma _ {ni} = 𝔼[X _ {ni}X _ {ni}'] \ge 0$ is symmetric positive semidefinite (finite by (9.7) and Theorem 2.11) and limits of positive semidefinite matrices are automatically symmetric positive semidefinite, ${\Sigma \ge 0}$ (Horn and Johnson (2012, Observation 7.1.9), interpreting singular $\mathrm{N}(0, \Sigma)$ via Theorem 5.14 and Theorem 5.15). (2) *Proof cross-reference and scaling*: In the conclusion, $\bar{X}$ denotes $\bar{X} _ {n} = n^{-1}\sum _ {i=1}^{n} X _ {ni}$ for row-wise mutually independent $X _ {n1}, \dots, X _ {nn}$; in line 525, the proof cites Theorem 8.5 (i.i.d. multivariate CLT) where Theorem 9.2 (heterogeneous scalar CLT, covering both $\lambda'\Sigma\lambda \gt 0$ and $\lambda'\Sigma\lambda = 0$) is intended! Specifically, for $\lambda = 0$, $\lambda'\sqrt{n}\bar{X} _ {n} = 0 \xrightarrow{d} 0 = \lambda'Z$; for ${\lambda \ne 0}$, setting $\tilde{\lambda} := \lambda/\Vert\lambda\Vert$ gives $\sup _ {n,i} 𝔼\vert\tilde{\lambda}'X _ {ni}\vert^{2+\delta} \le \sup _ {n,i} 𝔼\Vert X _ {ni}\Vert^{2+\delta} \lt \infty$ (Theorem 4.19) and $n^{-1}\sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits[\tilde{\lambda}'X _ {ni}] = \tilde{\lambda}'\bar{\Sigma} _ {n}\tilde{\lambda} \to \tilde{\lambda}'\Sigma\tilde{\lambda} \ge 0$, so Theorem 9.2 gives $\tilde{\lambda}'\sqrt{n}\bar{X} _ {n} \xrightarrow{d} \mathrm{N}(0, \tilde{\lambda}'\Sigma\tilde{\lambda})$, multiplying by $\Vert\lambda\Vert$ gives $\lambda'\sqrt{n}\bar{X} _ {n} \xrightarrow{d} \mathrm{N}(0, \lambda'\Sigma\lambda) \stackrel{d}{=} \lambda'Z$ for all $\lambda \in ℝ^{k}$, and Theorem 8.4 yields $\sqrt{n}\bar{X} _ {n} \xrightarrow{d} \mathrm{N}(0, \Sigma)$. (3) *General means*: If $\mu _ {ni} := 𝔼[X _ {ni}] \ne 0$, applying the theorem to $X _ {ni} - \mu _ {ni}$ with $\Sigma _ {ni} = \mathop{\mathrm{var}}\nolimits[X _ {ni}]$ (using $\Vert X _ {ni} - \mu _ {ni}\Vert \le \Vert X _ {ni}\Vert + \Vert\mu _ {ni}\Vert$ from Theorem 4.20 and $\Vert\mu _ {ni}\Vert \le 𝔼\Vert X _ {ni}\Vert$ so $\sup _ {n,i} 𝔼\Vert X _ {ni} - \mu _ {ni}\Vert^{2+\delta} \le 2^{2+\delta}\sup _ {n,i} 𝔼\Vert X _ {ni}\Vert^{2+\delta} \lt \infty$) yields $\sqrt{n}(\bar{X} _ {n} - 𝔼[\bar{X} _ {n}]) \xrightarrow{d} \mathrm{N}(0, \Sigma)$.

**Note.** Section 9.3 Multivariate Heterogeneous CLTs. Source passage: Ch_09/Ch_09.md, lines 111-127; proof lines 513-537; manuscript p. 181.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L1280-L1414). Also: [`theorem_9_4_of_tendsto`](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L1416-L1467), [`theorem_9_4_centered`](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L1469-L1595)

---

### Theorem 9.5

**Depends on:** Theorem 9.1, Result (9.2 moment and variance bounds imply Lyapunov's condition), Result (9.2 Lyapunov condition implies the CLT)

**Regime.** Random sampling from a family with a common bound on a moment of order r > 2 and a common positive lower bound on the variance.

**Delivers.** Pointwise in x, convergence of the standardized sample-mean CDF to the normal CDF uniformly over the distribution family.

**Statement.**
**Theorem 9.5** Let $ℱ$ denote the set of distributions such that for some $r\gt2, B\lt\infty$, and $\delta\gt0, 𝔼\vert X\vert^{r} \leq B$ and $\mathop{\mathrm{var}}\nolimits[X] \geq \delta$. Then for all $x$, as $n \rightarrow \infty$

$$
    \sup _ {F \in \Im}\left\vert ℙ\left[\frac{\sqrt{n}\left(\bar{X} _ {n}-𝔼[X]\right)}{\sqrt{\mathop{\mathrm{var}}\nolimits[X]}} \leq x\right]-\Phi(x)\right\vert \rightarrow 0
$$

where $\Phi(x)$ is the standard normal distribution function.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\bar{\sigma} _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[X _ {n i}^{2} \mathbb{1}\left\lbrace X _ {n i}^{2} \geq \epsilon \bar{\sigma} _ {n}^{2}\right\rbrace\right]=0 . \qquad (9.1)
$$

**Proof.**
The proof of Theorem 9.5 is refreshingly straightforward. If it were false there would be a sequence of distributions $F _ {n} \in ℱ$ and some $x$ for which

$$
    ℙ _ {n}\left[\frac{\sqrt{n}\left(\bar{X} _ {n}-𝔼[X]\right)}{\sqrt{\mathop{\mathrm{var}}\nolimits[X]}} \leq x\right] \rightarrow \Phi(x) \qquad (9.8)
$$

fails, where $ℙ _ {n}$ denotes the probability calculated under the distribution $F _ {n}$. However, as discussed after Theorem 9.1, the assumptions of Theorem 9.5 imply that under the sequence $F _ {n}$ the Lindeberg condition (9.1) holds and hence the Lindeberg CLT holds. Thus (9.8) holds for all $x$.

**Note (printed slip).** The supremum prints $F\in\Im$. The family defined in the opening sentence and used in the proof is $ℱ$.

**Note (addendum).** Mathematical completion (quantifier scope, subsequence proof, and constructive Esseen-smoothing Berry-Esseen rate): The parameters $r \gt 2$, $B \lt \infty$, and ${\delta \gt 0}$ must be fixed *prior* to defining $ℱ = ℱ(r, B, \delta) := \lbrace F : 𝔼 _ {F}\vert X\vert^{r} \le B,\nobreakspace\mathop{\mathrm{var}}\nolimits _ {F}[X] \ge \delta\rbrace$ (assuming $\delta \le B^{2/r}$ so $ℱ \ne \emptyset$, with $X _ {1}, \dots, X _ {n} \stackrel{\mathrm{i.i.d.}}{\sim} F$ under $ℙ _ {F}$); allowing $(r, B, \delta)$ to vary with $F$ would include all bounded positive-variance laws, for which uniform convergence fails by `Example (9.4 truncated standardized mean)`. (1) *Completing the printed contradiction proof*: Fix $x \in ℝ$. If $\sup _ {F \in ℱ} \vert ℙ _ {F}[Z _ {n} \le x] - \Phi(x)\vert \not\to 0$, there exist ${\eta \gt 0}$, a subsequence $n _ {k} \uparrow \infty$, and laws $F _ {n _ {k}} \in ℱ$ such that $\vert ℙ _ {F _ {n _ {k}}}[Z _ {n _ {k}} \le x] - \Phi(x)\vert \ge \eta$ (padding $F _ {n} := F _ {n _ {1}} \in ℱ$ for $n \notin \lbrace n _ {k}\rbrace$ yields a full sequence violating (9.8)). Setting $W _ {n i} := X _ {n i} - 𝔼 _ {F _ {n}}[X _ {n i}]$ for $X _ {n1}, \dots, X _ {nn} \stackrel{\mathrm{i.i.d.}}{\sim} F _ {n}$ gives $n^{-1}\bar{\sigma} _ {n}^{2} = \mathop{\mathrm{var}}\nolimits _ {F _ {n}}[X] \ge \delta$ and $𝔼 _ {F _ {n}}\vert W _ {ni}\vert^{r} \le 2^{r}B$ (Theorem 4.16 and Theorem 2.11), so `Result (9.2 moment and variance bounds imply Lyapunov's condition)`, `Result (9.2 Lyapunov condition implies the CLT)`, and Theorem 9.1 plus continuity of $\Phi$ at $x$ (Definition 8.1) yield (9.8), a contradiction. (2) *Constructive Esseen-smoothing / Berry-Esseen proof and joint uniformity over* $x \in ℝ$ (Bobkov, Chistyakov, and Götze (2023, Proposition 3.2.1), Bobkov, Chistyakov, and Götze (2023, Proposition 4.4.1), and Chen and Shao (2004, Theorem 2.4); cf. Davidson (1994, Theorem 25.7)): Set $q := \min(r, 3) \in (2, 3]$ and $Y _ {i} := (X _ {i} - \mu)/(\sigma\sqrt{n})$ under $F \in ℱ$ ($\mu = 𝔼 _ {F}[X]$, $\sigma^{2} = \mathop{\mathrm{var}}\nolimits _ {F}[X] \ge \delta$), so Theorem 2.11 and Theorem 4.16 give $\sum _ {i=1}^{n} 𝔼 _ {F}\vert Y _ {i}\vert^{q} = n^{-(q-2)/2}\sigma^{-q}𝔼 _ {F}\vert X - \mu\vert^{q} \le L _ {n,q}^{\ast} := 2^{q}B^{q/r}\delta^{-q/2}n^{-(q-2)/2}$. Convolving $G _ {n} - \Phi$ ($G _ {n}(x) := ℙ _ {F}[Z _ {n} \le x]$) with the Fejér density $p _ {T}(u) = \frac{1 - \cos(Tu)}{\pi Tu^{2}}$ (whose characteristic function $(1 - \vert t\vert/T) _ {+}$ vanishes outside $[-T, T]$) yields Esseen's smoothing inequality (Bobkov, Chistyakov, and Götze (2023, Proposition 3.2.1) with $\sup _ {x} \phi(x) = (2\pi)^{-1/2}$): $\sup _ {x \in ℝ} \vert G _ {n}(x) - \Phi(x)\vert \le \int _ {-T}^{T} \vert\frac{\varphi _ {Z _ {n}}(t) - e^{-t^{2}/2}}{t}\vert\thinspace dt + \frac{2\pi^{2}}{\sqrt{2\pi}\thinspace T}$ for every $T \gt 0$. Using $\vert e^{iu} - 1 - iu + \frac{1}{2}u^{2}\vert \le \min(u^{2}, \frac{1}{6}\vert u\vert^{3}) \le \vert u\vert^{q}$ ($u \in ℝ$, $q \in (2, 3]$), $\psi(t) := 𝔼 _ {F}[e^{itY _ {1}}]$ satisfies $\vert\psi(t) - (1 - \frac{t^{2}}{2n})\vert \le \frac{1}{n}L _ {n,q}^{\ast}\vert t\vert^{q}$ and, by symmetrization $Y _ {1} - Y _ {1}'$ (Bobkov, Chistyakov, and Götze (2023, Lemma 4.4.2)), $\vert\psi(t)\vert^{2} = 𝔼 _ {F}[\cos(t(Y _ {1} - Y _ {1}'))] \le 1 - \frac{t^{2}}{n} + \frac{2^{q}}{n}L _ {n,q}^{\ast}\vert t\vert^{q} \le e^{-t^{2}/(2n)}$ on $\vert t\vert \le T _ {n} := (2^{q+1}L _ {n,q}^{\ast})^{-1/(q-2)}$, whence $\vert\varphi _ {Z _ {n}}(t) - e^{-t^{2}/2}\vert = \vert\psi(t)^{n} - e^{-t^{2}/2}\vert \le C _ {q}L _ {n,q}^{\ast}(\vert t\vert^{q} + t^{4}n^{-(4-q)/2})e^{-t^{2}/8}$ on $\vert t\vert \le T _ {n}$ (when $L _ {n,q}^{\ast} \le 2^{-(q+2)}$; cf. Bobkov, Chistyakov, and Götze (2023, Lemma 4.4.3)). Choosing $T = T _ {n}$ in Esseen's bound yields a joint uniform rate $O(L _ {n,q}^{\ast})$ with a constant depending only on $q$, and Chen and Shao (2004, Theorem 2.4) (condition (LD3) with $\kappa = 1$, which covers independent summands) gives the explicit joint uniform rate $\sup _ {F \in ℱ} \sup _ {x \in ℝ} \vert ℙ _ {F}[Z _ {n} \le x] - \Phi(x)\vert \le 75 \cdot 2^{q}B^{q/r}\delta^{-q/2}n^{-\min((r-2)/2,\thinspace 1/2)} \to 0$ (and $\le 9.4 \cdot 8B^{3/r}\delta^{-3/2}n^{-1/2}$ when $r \ge 3$ by Chen, Goldstein, and Shao (2011, Theorem 3.6)).

**Note.** The contradiction argument follows the explanatory paragraph after the theorem. It applies the Lindeberg CLT along a putative exceptional sequence of distributions. Section 9.4 Uniform CLT. Source passage: Ch_09/Ch_09.md, lines 147-153; proof lines 157-163; manuscript p. 182.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9) (2) Chen, L. H. Y. and Q.-M. Shao (2004), "Normal Approximation Under Local Dependence," The Annals of Probability 32(3A), 1985-2028. · [DOI 10.1214/009117904000000450](https://doi.org/10.1214/009117904000000450) (3) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (4) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L2025-L2078). Also: [`theorem_9_5`](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L1663-L1884)

---

### Definition (9.5 integrable random variable)

**Depends on:** none

**Statement.**
A random variable $X$ is said to be **integrable** if $𝔼\vert X\vert=\int _ {-\infty}^{\infty}\vert x\vert d F\lt\infty$, or equivalently if

$$
    \lim _ {M \rightarrow \infty} 𝔼[\vert X\vert \mathbb{1}\lbrace\vert X\vert\gt M\rbrace]=\lim _ {M \rightarrow \infty} \int _ {M}^{\infty}\vert x\vert d F=0 .
$$

**Note (printed slip).** The display prints $\int _ M^\infty \vert x\vert\thinspace dF$ for $𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert\gt M\rbrace]$, omitting the lower tail; read $\int _ {\vert x\vert\gt M} \vert x\vert\thinspace dF$.

**Note (addendum).** Mathematical completion: Note a printed domain slip in the displayed integral on line 171: $𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M\rbrace]$ equals the *two-sided* tail integral $\int _ {\lbrace\vert x\vert \gt M\rbrace} \vert x\vert\thinspace dF(x) = \int _ {(-\infty, -M) \cup (M, \infty)} \vert x\vert\thinspace dF(x)$, not the upper-tail integral $\int _ {M}^{\infty} \vert x\vert\thinspace dF(x)$ alone (for $X = -\vert Y\vert$ with $Y \sim \mathrm{Cauchy}(0, 1)$, $\int _ {M}^{\infty} \vert x\vert\thinspace dF(x) = 0$ for every $M \gt 0$ even though $𝔼\vert X\vert = \infty$). With the two-sided tail $𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M\rbrace]$ for real-valued $X$ ($ℙ[\vert X\vert \lt \infty] = 1$), both directions of the equivalence hold: if $𝔼\vert X\vert \lt \infty$, then along any $M _ {k} \to \infty$, $0 \le \vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M _ {k}\rbrace \le \vert X\vert$ and $\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M _ {k}\rbrace \to 0$ pointwise everywhere, so the Dominated Convergence Theorem (Theorem A.26) yields $\lim _ {M \to \infty} 𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M\rbrace] = 0$; conversely, if $\lim _ {M \to \infty} 𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M\rbrace] = 0$, choosing $M _ {0} \in [0, \infty)$ with $𝔼[\vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M _ {0}\rbrace] \le 1$ gives $\vert X\vert = \vert X\vert\mathbb{1}\lbrace\vert X\vert \le M _ {0}\rbrace + \vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M _ {0}\rbrace \le M _ {0} + \vert X\vert\mathbb{1}\lbrace\vert X\vert \gt M _ {0}\rbrace$ and hence $𝔼\vert X\vert \le M _ {0} + 1 \lt \infty$.

**Note.** Section 9.5 Uniform Integrability. Source passage: Ch_09/Ch_09.md, lines 168-172; manuscript p. 182.

---

### Definition 9.1

**Depends on:** Definition (9.5 integrable random variable)

**Statement.**
**Definition 9.1** The sequence of random variables $Z _ {n}$ is **uniformly integrable** as $n \rightarrow \infty$ if

$$
    \lim _ {M \rightarrow \infty} \limsup _ {n \rightarrow \infty} 𝔼\left[\left\vert Z _ {n}\right\vert \mathbb{1}\left\lbrace\left\vert Z _ {n}\right\vert\gt M\right\rbrace\right]=0 .
$$

**Note (addendum).** Mathematical completion: Because Definition 9.1 writes $\limsup _ {n \to \infty}$ rather than $\sup _ {n \ge 1}$ (matching `hansen_2022_econometrics :: Definition 6.4`), one must implicitly require every $Z _ {n}$ to be individually integrable ($𝔼\vert Z _ {n}\vert \lt \infty$ for all $n \ge 1$) to match standard measure-theoretic uniform integrability (`MeasureTheory.UniformIntegrable` in `Mathlib`, $\lim _ {M \to \infty} \sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] = 0$; cf. Billingsley (1999, Section 3)): without individual integrability, $Z _ {1} \sim \mathrm{Cauchy}(0, 1)$ and $Z _ {n} = 0$ ($n \ge 2$) satisfies $\limsup _ {n \to \infty} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] = 0$ for all $M$ even though $𝔼\vert Z _ {1}\vert = \infty$ (breaking Theorem 9.7's proof bound and finite-sample means in `Result (9.5 weak law under uniform integrability)`). When $𝔼\vert Z _ {n}\vert \lt \infty$ for every $n \ge 1$, the $\limsup _ {n \to \infty}$ and $\sup _ {n \ge 1}$ definitions coincide: given ${\epsilon \gt 0}$, pick $M _ {1}$ and $N$ so $𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M _ {1}\rbrace] \lt \epsilon$ for $n \gt N$, and by `Definition (9.5 integrable random variable)` pick $M _ {2} \ge M _ {1}$ so $\max _ {1 \le k \le N} 𝔼[\vert Z _ {k}\vert\mathbb{1}\lbrace\vert Z _ {k}\vert \gt M _ {2}\rbrace] \lt \epsilon$, giving $\sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] \lt \epsilon$ for all $M \ge M _ {2}$. Moreover, on a common probability space $(\Omega, ℱ, ℙ)$, Davidson (1994, Theorem 12.9) proves that $\sup _ {n \ge 1}$ uniform integrability holds if and only if (i) $\sup _ {n \ge 1} 𝔼\vert Z _ {n}\vert \lt \infty$ and (ii) uniform absolute continuity $\lim _ {\delta \downarrow 0} \sup _ {ℙ(A) \le \delta} \sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert\mathbb{1} _ {A}] = 0$ (using $𝔼[\vert Z _ {n}\vert\mathbb{1} _ {A}] \le Mℙ(A) + 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace]$ and Markov's inequality $ℙ[\vert Z _ {n}\vert \gt M] \le (\sup _ {k} 𝔼\vert Z _ {k}\vert)/M$ from Theorem 7.3).

**Note.** Section 9.5 Uniform Integrability. Source passage: Ch_09/Ch_09.md, lines 176-180; manuscript p. 182.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (9.5 weak law under uniform integrability)

**Depends on:** Definition 9.1, Definition (9.5 integrable random variable)

**Regime.** Independent and uniformly integrable sequence. An i.i.d. sequence with a finite absolute first moment is given as a special case.

**Delivers.** Weak law of large numbers for the sample mean.

**Statement.**
If $X _ {i}$ is i.i.d. and $𝔼\vert X\vert\lt\infty$ it is uniformly integrable. Uniform integrability is more general, allowing for non-identically distributed random variables, yet imposing enough homogeneity so that many results for i.i.d. random variables hold as well for uniformly integrable random variables. For example, if $X _ {i}$ is an independent and uniformly integrable sequence then the WLLN holds for the sample mean.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of weak law under uniform integrability): (1) If $\lbrace X _ {i}\rbrace _ {i \ge 1}$ are identically distributed with $𝔼\vert X _ {1}\vert \lt \infty$, then $\sup _ {i \ge 1} 𝔼[\vert X _ {i}\vert\mathbb{1}\lbrace\vert X _ {i}\vert \gt M\rbrace] = 𝔼[\vert X _ {1}\vert\mathbb{1}\lbrace\vert X _ {1}\vert \gt M\rbrace] \to 0$ as $M \to \infty$ by `Definition (9.5 integrable random variable)`, so $\lbrace X _ {i}\rbrace$ is uniformly integrable. (2) For heterogeneous $\lbrace X _ {i}\rbrace _ {i \ge 1}$, require $𝔼\vert X _ {i}\vert \lt \infty$ for every $i \ge 1$ (so $\lim _ {M \to \infty} \sup _ {i \ge 1} 𝔼[\vert X _ {i}\vert\mathbb{1}\lbrace\vert X _ {i}\vert \gt M\rbrace] = 0$) and pairwise (or mutual) independence (independence is indispensable: for $X _ {i} \equiv X _ {1}$ with $ℙ[X _ {1} = \pm 1] = 1/2$, $\lbrace X _ {i}\rbrace$ is uniformly bounded and hence uniformly integrable with $𝔼[X _ {i}] = 0$, yet $\bar{X} _ {n} = X _ {1} \overset{p\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 0$). Because $𝔼[\bar{X} _ {n}]$ need not converge when $\mu _ {i} := 𝔼[X _ {i}]$ varies with $i$, the heterogeneous WLLN states that $\bar{X} _ {n} - 𝔼[\bar{X} _ {n}] \xrightarrow{p} 0$ — and in fact converges in $L^{1}$ (cf. Davidson (1994, Theorem 19.7) and Davidson (1994, Corollary 19.9) for martingale differences): fix ${\epsilon \gt 0}$ and pick $M \gt 0$ such that $\sup _ {i \ge 1} 𝔼[\vert X _ {i}\vert\mathbb{1}\lbrace\vert X _ {i}\vert \gt M\rbrace] \le \epsilon/4$. Split $X _ {i} = Y _ {i} + W _ {i}$ with $Y _ {i} := X _ {i}\mathbb{1}\lbrace\vert X _ {i}\vert \le M\rbrace$ and $W _ {i} := X _ {i}\mathbb{1}\lbrace\vert X _ {i}\vert \gt M\rbrace$. For the tail average, $𝔼\vert n^{-1}\sum _ {i=1}^{n} (W _ {i} - 𝔼[W _ {i}])\vert \le n^{-1}\sum _ {i=1}^{n} 2𝔼\vert W _ {i}\vert \le \epsilon/2$. For the truncated average, $Y _ {1}, \dots, Y _ {n}$ are pairwise independent (Theorem 4.7) and hence uncorrelated (Theorem 4.8) with $\mathop{\mathrm{var}}\nolimits[Y _ {i}] \le 𝔼[Y _ {i}^{2}] \le M^{2}$, so Theorem 2.11 and Theorem 4.10 give $𝔼\vert n^{-1}\sum _ {i=1}^{n} (Y _ {i} - 𝔼[Y _ {i}])\vert \le (\mathop{\mathrm{var}}\nolimits[n^{-1}\sum _ {i=1}^{n} Y _ {i}])^{1/2} = (n^{-2}\sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits[Y _ {i}])^{1/2} \le M/\sqrt{n} \lt \epsilon/2$ for all $n \gt 4M^{2}/\epsilon^{2}$. Thus $𝔼\vert\bar{X} _ {n} - 𝔼[\bar{X} _ {n}]\vert \lt \epsilon$ for all $n \gt 4M^{2}/\epsilon^{2}$, and Markov's inequality (Theorem 7.3) yields $\bar{X} _ {n} - 𝔼[\bar{X} _ {n}] \xrightarrow{p} 0$ (so $\bar{X} _ {n} \xrightarrow{p} \mu$ whenever $n^{-1}\sum _ {i=1}^{n} \mu _ {i} \to \mu$).

**Note.** Section 9.5 Uniform Integrability. Source passage: Ch_09/Ch_09.md, lines 182-182; manuscript p. 182.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L384-L398). Also: [`result_9_5_weak_law_uniform_integrability_part2_pairwise`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L400-L652), [`result_9_5_weak_law_uniform_integrability_part1`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L117-L127), [`result_9_5_weak_law_uniform_integrability_part2`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L129-L382)

---

### Theorem 9.6

**Depends on:** Definition 9.1

**Regime.** Sequence with a uniform bound on an absolute moment of some order r > 1.

**Delivers.** Uniform integrability.

**Statement.**
**Theorem 9.6** If for some $r\gt1, 𝔼\left\vert Z _ {n}\right\vert^{r} \leq C\lt\infty$, then $Z _ {n}$ is uniformly integrable.

**Proof.**
Fix ${\epsilon\gt0}$ and set $M \geq(C / \epsilon)^{1 /(r-1)}$. Then

$$
    \begin{aligned}
    𝔼\left[\left\vert Z _ {n}\right\vert \mathbb{1}\left\lbrace\left\vert Z _ {n}\right\vert\gt M\right\rbrace\right] & =𝔼\left[\frac{\left\vert Z _ {n}\right\vert^{r}}{\left\vert Z _ {n}\right\vert^{r-1}} \mathbb{1}\left\lbrace\left\vert Z _ {n}\right\vert\gt M\right\rbrace\right] \cr
    & \leq \frac{𝔼\left[\left\vert Z _ {n}\right\vert^{r} \mathbb{1}\left\lbrace\left\vert Z _ {n}\right\vert\gt M\right\rbrace\right]}{M^{r-1}} \cr
    & \leq \frac{𝔼\left\vert Z _ {n}\right\vert^{r}}{M^{r-1}} \cr
    & \leq \frac{C}{M^{r-1}} \cr
    & \leq \epsilon .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (division-free proof, $r \gt 1$ sharpness, and de la Vallée Poussin convex criterion): Here $𝔼\vert Z _ {n}\vert^{r} \le C \lt \infty$ means $\sup _ {n \ge 1} 𝔼\vert Z _ {n}\vert^{r} \le C$ for fixed $r \gt 1$ and $C \in [0, \infty)$ independent of $n$ (establishing $\sup _ {n \ge 1}$ uniform integrability, with $𝔼\vert Z _ {n}\vert \le C^{1/r} \lt \infty$ by Theorem 2.11; $\limsup _ {n \to \infty} 𝔼\vert Z _ {n}\vert^{r} \le C$ suffices for Definition 9.1's $\limsup$ form; cf. Billingsley (1999, Section 3) and `hansen_2022_econometrics :: Theorem 6.13`). To guard against $M = 0$ when $C = 0$ and division by ${0}$ on $\lbrace Z _ {n} = 0\rbrace$ in line 543, set $M \ge \max(1, (C/\epsilon)^{1/(r-1)}) \gt 0$ and use the multiplication bound $\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace \le M^{-(r-1)}\vert Z _ {n}\vert^{r}\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace \le M^{-(r-1)}\vert Z _ {n}\vert^{r}$, giving $\sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] \le CM^{-(r-1)} \le \epsilon$. Strict inequality $r \gt 1$ is sharp, since at $r = 1$ `Example (9.7 bounded means without moment convergence)` satisfies $𝔼\vert Z _ {n}\vert = 1$ for all $n$ yet fails uniform integrability. Exact necessity and sufficiency is given by the *de la Vallée Poussin theorem*: $\lbrace Z _ {n}\rbrace _ {n \ge 1}$ ($𝔼\vert Z _ {n}\vert \lt \infty$) is $\sup _ {n \ge 1}$-uniformly integrable if and only if there exists a nondecreasing convex function $\psi : [0, \infty) \to [0, \infty)$ with $\lim _ {x \to \infty} \psi(x)/x = \infty$ and $\sup _ {n \ge 1} 𝔼[\psi(\vert Z _ {n}\vert)] \lt \infty$ — *if*: $b(M) := \inf _ {x \gt M} \psi(x)/x \to \infty$ gives $\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace \le b(M)^{-1}\psi(\vert Z _ {n}\vert)$, so $\sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] \le b(M)^{-1}\sup _ {n \ge 1} 𝔼[\psi(\vert Z _ {n}\vert)] \to 0$; *only if*: pick integers $0 \lt M _ {1} \lt M _ {2} \lt \cdots$ with $\sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M _ {k}\rbrace] \le 2^{-k}$ and set $\psi(x) := \int _ {0}^{x} \sum _ {k=1}^{\infty} \mathbb{1}\lbrace t \ge M _ {k}\rbrace\thinspace dt = \sum _ {k=1}^{\infty} (x - M _ {k}) _ {+}$, which is nondecreasing and convex with $\psi(x)/x \ge \frac{1}{2}\sum _ {k=1}^{\infty} \mathbb{1}\lbrace x/2 \ge M _ {k}\rbrace \to \infty$ while Theorem A.25 (MCT) gives $\sup _ {n \ge 1} 𝔼[\psi(\vert Z _ {n}\vert)] \le \sum _ {k=1}^{\infty} \sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M _ {k}\rbrace] \le \sum _ {k=1}^{\infty} 2^{-k} = 1 \lt \infty$.

**Note.** Section 9.5 Uniform Integrability. Source passage: Ch_09/Ch_09.md, lines 186-186; proof lines 539-551; manuscript p. 182.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L654-L734)

---

### Definition (9.5 uniform square integrability)

**Depends on:** Definition 9.1

**Statement.**
We can apply uniform integrability to powers of random variables. In particular we say $Z _ {n}$ is **uniformly square integrable** if $\left\vert Z _ {n}\right\vert^{2}$ is uniformly integrable, thus if

$$
    \lim _ {M \rightarrow \infty} \limsup _ {n \rightarrow \infty} 𝔼\left[\left\vert Z _ {n}\right\vert^{2} \mathbb{1}\left\lbrace\left\vert Z _ {n}\right\vert^{2}\gt M\right\rbrace\right]=0 . \qquad (9.9)
$$

**Note (addendum).** Mathematical completion: Requiring $𝔼[Z _ {n}^{2}] \lt \infty$ for all $n \ge 1$ makes (9.9) equivalent to $\lim _ {M \to \infty} \sup _ {n \ge 1} 𝔼[\vert Z _ {n}\vert^{2}\mathbb{1}\lbrace\vert Z _ {n}\vert^{2} \gt M\rbrace] = 0$ (and since $\lbrace\vert Z _ {n}\vert^{2} \gt M\rbrace = \lbrace\vert Z _ {n}\vert \gt \sqrt{M}\rbrace$, thresholding $\vert Z _ {n}\vert^{2}$ or $\vert Z _ {n}\vert$ is equivalent). Uniform square integrability implies uniform $L^{2}$-boundedness $\sup _ {n \ge 1} 𝔼[Z _ {n}^{2}] =: C \lt \infty$, uniform integrability of $\lbrace Z _ {n}\rbrace$ itself (by Theorem 9.6 with $r = 2$, or directly from $\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace \le \vert Z _ {n}\vert^{2}\mathbb{1}\lbrace\vert Z _ {n}\vert^{2} \gt M\rbrace$ for $M \ge 1$), and automatic uniform square integrability of the centered sequence $\lbrace Z _ {n} - 𝔼[Z _ {n}]\rbrace$ since $(𝔼[Z _ {n}])^{2} \le C$ (Theorem 2.11) gives $(Z _ {n} - 𝔼[Z _ {n}])^{2} \le 2Z _ {n}^{2} + 2C$ and hence $(Z _ {n} - 𝔼[Z _ {n}])^{2}\mathbb{1}\lbrace(Z _ {n} - 𝔼[Z _ {n}])^{2} \gt M\rbrace \le 4Z _ {n}^{2}\mathbb{1}\lbrace Z _ {n}^{2} \gt M/4\rbrace$ for all $M \gt 4C$.

**Note.** Section 9.5 Uniform Integrability. Source passage: Ch_09/Ch_09.md, lines 188-192; manuscript p. 182.

---

### Result (9.5 uniform square integrability and the Lindeberg condition)

**Depends on:** Definition (9.5 uniform square integrability), Definition (9.2 Lindeberg's condition)

**Regime.** Uniform square integrability of the array entries and a variance scale bounded below by a positive constant, with the normalization as printed.

**Delivers.** Claimed implication from uniform square integrability to the Lindeberg condition.

**Statement.**
Uniform square integrability is similar (but slightly stronger) to the Lindeberg condition (9.1) when $\bar{\sigma} _ {n}^{2} \geq \delta\gt0$.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\bar{\sigma} _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[X _ {n i}^{2} \mathbb{1}\left\lbrace X _ {n i}^{2} \geq \epsilon \bar{\sigma} _ {n}^{2}\right\rbrace\right]=0 . \qquad (9.1)
$$

$$
    \lim _ {M \rightarrow \infty} \limsup _ {n \rightarrow \infty} 𝔼\left[\left\vert Z _ {n}\right\vert^{2} \mathbb{1}\left\lbrace\left\vert Z _ {n}\right\vert^{2}\gt M\right\rbrace\right]=0 . \qquad (9.9)
$$

**Proof.**
To see this, assume (9.9) holds for $Z _ {n}=X _ {n i}$. Then for any ${\epsilon\gt0}$ there is an $M$ large enough so that $\limsup _ {n \rightarrow \infty} 𝔼\left[Z _ {n}^{2} \mathbb{1}\left\lbrace Z _ {n}^{2}\gt M\right\rbrace\right] \leq \epsilon \delta$. Since $\epsilon n \bar{\sigma} _ {n}^{2} \rightarrow \infty$, we have

$$
    \frac{1}{n \bar{\sigma} _ {n}^{2}} \sum _ {i=1}^{n} 𝔼\left[X _ {n i}^{2} \mathbb{1}\left\lbrace X _ {n i}^{2} \geq \epsilon n \bar{\sigma} _ {n}^{2}\right\rbrace\right] \leq \frac{\epsilon \delta}{\bar{\sigma} _ {n}^{2}} \leq \epsilon
$$

which implies (9.1).

**Note (addendum).** The display writes $n\bar{\sigma} _ n^2$ where (9.1) has $\bar{\sigma} _ n^2 = \sum _ {i=1}^n \sigma _ {ni}^2$, implicitly treating $\bar{\sigma} _ n^2$ as the average variance $n^{-1}\sum _ {i=1}^n \sigma _ {ni}^2$. With $\bar{\sigma} _ n^2$ defined as the row sum in Theorem 9.1, the implication requires the average-variance lower bound $n^{-1}\bar{\sigma} _ n^2 \geq \delta \gt 0$ of (9.4) (with uniform square integrability uniformly across $1 \leq i \leq n$); under $\bar{\sigma} _ n^2 \geq \delta \gt 0$ alone, $X _ {n1} \in \lbrace-1,1\rbrace$ and $X _ {n2}=\dots=X _ {nn}=0$ has uniformly integrable squares yet fails (9.1).

**Note (addendum).** Mathematical completion (average-variance notation fix, array proof, and counterexample to converse): Notice that lines 194-199 switch $\bar{\sigma} _ {n}^{2}$ from the variance *sum* $\sum _ {i=1}^{n} \sigma _ {ni}^{2}$ of (9.1) to the *average* variance $n^{-1}\sum _ {i=1}^{n} \sigma _ {ni}^{2}$ (so the row variance sum in line 198 is written $n\bar{\sigma} _ {n}^{2}$ with $\bar{\sigma} _ {n}^{2} \ge \delta \gt 0$). Keeping Theorem 9.1's notation $\bar{\sigma} _ {n}^{2} = \sum _ {i=1}^{r _ {n}} \sigma _ {ni}^{2}$ for a centered array $\lbrace X _ {ni} : 1 \le i \le r _ {n}\rbrace$ with $r _ {n} \to \infty$ and $\liminf _ {n \to \infty} r _ {n}^{-1}\bar{\sigma} _ {n}^{2} \ge 2\delta \gt 0$ (or centering uncentered $X _ {n i}$ via `Definition (9.5 uniform square integrability)`), assume array-uniform square integrability $\lim _ {M \to \infty} \limsup _ {n \to \infty} \max _ {1 \le i \le r _ {n}} 𝔼[X _ {ni}^{2}\mathbb{1}\lbrace X _ {ni}^{2} \gt M\rbrace] = 0$ (Davidson (1994, Theorem 23.10) and Davidson (1994, Theorem 23.18); cf. `hansen_2022_econometrics :: Theorem 6.4` and `hansen_2022_econometrics :: Theorem 10.10`): given ${\epsilon, \eta \gt 0}$, choose $M \gt 0$ and $N _ {1}$ so $\max _ {1 \le i \le r _ {n}} 𝔼[X _ {ni}^{2}\mathbb{1}\lbrace X _ {ni}^{2} \gt M\rbrace] \le \eta\delta$ for $n \ge N _ {1}$, and choose $N _ {2} \ge N _ {1}$ so $r _ {n}^{-1}\bar{\sigma} _ {n}^{2} \ge \delta$ and $\epsilon\bar{\sigma} _ {n}^{2} \gt M$ for $n \ge N _ {2}$; then $\bar{\sigma} _ {n}^{-2}\sum _ {i=1}^{r _ {n}} 𝔼[X _ {ni}^{2}\mathbb{1}\lbrace X _ {ni}^{2} \ge \epsilon\bar{\sigma} _ {n}^{2}\rbrace] \le \bar{\sigma} _ {n}^{-2}r _ {n}(\eta\delta) \le \eta$ for all $n \ge N _ {2}$, proving (9.1). To see why uniform square integrability is strictly stronger than (9.1) even when $n^{-1}\bar{\sigma} _ {n}^{2} \to 1$, take independent $X _ {n1} \in \lbrace-n^{1/4}, n^{1/4}\rbrace$ with probability ${1}/2$ each and $X _ {n2}, \dots, X _ {nn} \in \lbrace-1, 1\rbrace$ with probability ${1}/2$ each: then $n^{-1}\bar{\sigma} _ {n}^{2} = (\sqrt{n} + n - 1)/n \to 1$ and for $n \gt \max(\epsilon^{-2}, \epsilon^{-1})$ the Lindeberg sum in (9.1) is identically ${0}$, yet $\max _ {1 \le i \le n} 𝔼[X _ {ni}^{2}\mathbb{1}\lbrace X _ {ni}^{2} \gt M\rbrace] = \sqrt{n} \to \infty$ for every $M \gt 0$.

**Note.** The estimate at the top of folio 183 follows the comparison sentence. Section 9.5 Uniform Integrability. Source passage: Ch_09/Ch_09.md, lines 194-194; proof lines 195-201; manuscript p. 183.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L817-L875). Also: [`result_9_5_uniform_square_integrability_rowLength`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L2175-L2253), [`result_9_5_uniform_square_integrability_ennreal`](../../../lean/Hansen_PSE/Ch09/UniformIntegrabilityAndMoments.lean#L736-L815)

---

[Previous part](part_01.md) · [Next part](part_03.md)
