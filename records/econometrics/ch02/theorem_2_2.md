[Econometrics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.2

**Depends on:** Definition (2.5 conditional expectation function), Definition (2.6 conditional density), Definition (2.6 conditional expectation from a density)

**Regime.** Population expectation, integrable Y and two conditioning vectors. The proof assumes a joint density.

**Delivers.** Iterated conditional expectation reduces to conditioning on the smaller information set.

**Statement.**
**Theorem 2.2 Law of Iterated Expectations**
If $𝔼\vert Y\vert\lt\infty$ then for any random vectors $X _ {1}$ and $X _ {2}$,

$$
    𝔼\left[𝔼\left[Y \mid X _ {1}, X _ {2}\right] \mid X _ {1}\right]=𝔼\left[Y \mid X _ {1}\right] .
$$

**Proof.**
Again assume that the variables have a joint density. It is useful to observe that

$$
    f\left(y \mid x _ {1}, x _ {2}\right) f\left(x _ {2} \mid x _ {1}\right)=\frac{f\left(y, x _ {1}, x _ {2}\right)}{f\left(x _ {1}, x _ {2}\right)} \frac{f\left(x _ {1}, x _ {2}\right)}{f\left(x _ {1}\right)}=f\left(y, x _ {2} \mid x _ {1}\right), \qquad (2.58)
$$

the density of $\left(Y, X _ {2}\right)$ given $X _ {1}$. Here, we have abused notation and used a single symbol $f$ to denote the various unconditional and conditional densities to reduce notational clutter.

Note that

$$
    𝔼\left[Y \mid X _ {1}=x _ {1}, X _ {2}=x _ {2}\right]=\int _ {ℝ} y f\left(y \mid x _ {1}, x _ {2}\right) d y. \qquad (2.59)
$$

Integrating (2.59) with respect to the conditional density of $X _ {2}$ given $X _ {1}$, and applying (2.58) we find that

$$
    \begin{aligned}
    𝔼\left[𝔼\left[Y \mid X _ {1}, X _ {2}\right] \mid X _ {1}=x _ {1}\right] & =\int _ {ℝ^{k _ {2}}} 𝔼\left[Y \mid X _ {1}=x _ {1}, X _ {2}=x _ {2}\right] f\left(x _ {2} \mid x _ {1}\right) d x _ {2} \cr
    & =\int _ {ℝ^{k _ {2}}}\left(\int _ {ℝ} y f\left(y \mid x _ {1}, x _ {2}\right) d y\right) f\left(x _ {2} \mid x _ {1}\right) d x _ {2} \cr
    & =\int _ {ℝ^{k _ {2}}} \int _ {ℝ} y f\left(y \mid x _ {1}, x _ {2}\right) f\left(x _ {2} \mid x _ {1}\right) d y d x _ {2} \cr
    & =\int _ {ℝ^{k _ {2}}} \int _ {ℝ} y f\left(y, x _ {2} \mid x _ {1}\right) d y d x _ {2} \cr
    & =𝔼\left[Y \mid X _ {1}=x _ {1}\right] .
    \end{aligned}
$$

This implies $𝔼\left[𝔼\left[Y \mid X _ {1}, X _ {2}\right] \mid X _ {1}\right]=𝔼\left[Y \mid X _ {1}\right]$ as stated.

**Note (addendum).** Mathematical completion (general tower-property proof without densities and $ℙ$-a.s. qualification): On $(\Omega, ℱ, ℙ)$ with $𝔼\vert Y\vert \lt \infty$ and measurable random vectors $X _ {1} : \Omega \to ℝ^{k _ {1}}$ and $X _ {2} : \Omega \to ℝ^{k _ {2}}$, the identity $𝔼[𝔼[Y \mid X _ {1}, X _ {2}] \mid X _ {1}] = 𝔼[Y \mid X _ {1}]$ holds $ℙ$-almost surely (`MeasureTheory.condExp_condExp_of_le` in `Mathlib` for nested $\text{sub-}\sigma$-algebras $𝒢 _ {1} := \sigma(X _ {1}) \subseteq 𝒢 _ {2} := \sigma(X _ {1}, X _ {2}) \subseteq ℱ$; Davidson (1994, Theorem 10.26)). (1) *General measure-theoretic proof* (dispensing with the printed joint-density assumption): Let $Z := 𝔼[Y \mid X _ {1}, X _ {2}]$ (`Theorem 2.13`). By `Result (Conditional Expectation Inequality B.29)` at $r = 1$, $𝔼\vert Z\vert \le 𝔼\vert Y\vert \lt \infty$, so $W := 𝔼[Z \mid X _ {1}] \in L^{1}(ℙ)$ exists and is $\sigma(X _ {1})$-measurable. Fix any Borel set $A \in ℬ(ℝ^{k _ {1}})$; because $\mathbb{1}\lbrace X _ {1} \in A\rbrace = \mathbb{1}\lbrace(X _ {1}, X _ {2}) \in A \times ℝ^{k _ {2}}\rbrace$ is measurable with respect to both $𝒢 _ {1}$ and $𝒢 _ {2}$, applying the defining relation (2.57) of `Theorem 2.13` first to $W = 𝔼[Z \mid X _ {1}]$ on $A \in ℬ(ℝ^{k _ {1}})$ and then to $Z = 𝔼[Y \mid X _ {1}, X _ {2}]$ on $A \times ℝ^{k _ {2}} \in ℬ(ℝ^{k _ {1} + k _ {2}})$ gives $𝔼[\mathbb{1}\lbrace X _ {1} \in A\rbrace W] = 𝔼[\mathbb{1}\lbrace X _ {1} \in A\rbrace Z] = 𝔼[\mathbb{1}\lbrace(X _ {1}, X _ {2}) \in A \times ℝ^{k _ {2}}\rbrace Z] = 𝔼[\mathbb{1}\lbrace(X _ {1}, X _ {2}) \in A \times ℝ^{k _ {2}}\rbrace Y] = 𝔼[\mathbb{1}\lbrace X _ {1} \in A\rbrace Y]$. By the almost-everywhere uniqueness clause of `Theorem 2.13`, $W = 𝔼[Y \mid X _ {1}]$ $ℙ$-almost surely. Note also that the reverse conditioning order satisfies $𝔼[𝔼[Y \mid X _ {1}] \mid X _ {1}, X _ {2}] = 𝔼[Y \mid X _ {1}]$ $ℙ$-a.s. (since $𝔼[Y \mid X _ {1}]$ is already $𝒢 _ {2}$-measurable; Davidson (1994, Theorem 10.26)), whereas for non-nested $X _ {1}, X _ {2}$ in general $𝔼[𝔼[Y \mid X _ {2}] \mid X _ {1}] \ne 𝔼[Y \mid X _ {1}]$. (2) *Printed density proof*: Restrict (2.58) to $\lbrace(x _ {1}, x _ {2}) : 0 \lt f(x _ {1}) \lt \infty,\thinspace 0 \lt f(x _ {1}, x _ {2}) \lt \infty\rbrace$ (on $\lbrace x _ {2} : f(x _ {1}, x _ {2}) = 0\rbrace$, $\int _ {ℝ} f(y, x _ {1}, x _ {2})\thinspace dy = 0$ forces $f(y, x _ {1}, x _ {2}) = 0$ $\lambda _ {1}$-a.e., so setting $f(y \mid x _ {1}, x _ {2})f(x _ {2} \mid x _ {1}) := 0$ preserves (2.58)), and apply Fubini's theorem under $\int _ {ℝ^{k _ {1}}}\int _ {ℝ^{k _ {2}}}\int _ {ℝ} \vert y\vert f(y, x _ {1}, x _ {2})\thinspace dy\thinspace dx _ {2}\thinspace dx _ {1} = 𝔼\vert Y\vert \lt \infty$.

**Note.** Section 2.7 Law of Iterated Expectations. Source passage: Ch_02/Ch_02.md, lines 342-347; proof lines 1915-1941; manuscript p. 21.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L150-L165)
