[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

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
