[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.9

**Depends on:** Definition (11.13 empirical quantile), Definition (11.12 empirical distribution function), Definition 11.2, Theorem 9.2

**Regime.** Univariate quantile with a density positive at the population quantile, using the i.i.d. sample setting of this section.

**Delivers.** Asymptotic normality of the sample quantile with variance F(q)(1−F(q))/f(q)².

**Statement.**
**Theorem 11.9** If $X$ has a density $f(x)$ which is positive at $q(\alpha)$ then

$$
    \sqrt{n}(\widehat{q}(\alpha)-q(\alpha)) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \frac{F(q(\alpha))(1-F(q(\alpha)))}{f(q(\alpha))^{2}}\right) .
$$

as $n \rightarrow \infty$.

**Proof.**
Fix $x$. By a Taylor expansion

$$
    \sqrt{n}\left(F\left(q(\alpha)+n^{-1 / 2} x\right)-\alpha\right)=\sqrt{n}\left(F\left(q(\alpha)+n^{-1 / 2} x\right)-F(q(\alpha))\right)=f(q(\alpha)) x+O\left(n^{-1}\right) .
$$

Consider the random variable $U _ {n i}=\mathbb{1}\left\lbrace X _ {i} \leq q(\alpha)+n^{-1 / 2} x\right\rbrace$. It is bounded and has variance

$$
    \mathop{\mathrm{var}}\nolimits\left[U _ {n i}\right]=F\left(q(\alpha)+n^{-1 / 2} x\right)-F\left(q(\alpha)+n^{-1 / 2} x\right)^{2} \rightarrow F(q(\alpha))-F(q(\alpha))^{2} .
$$

Therefore by the CLT for heterogeneous random variables (Theorem 9.2),

$$
    \sqrt{n}\left(F _ {n}\left(q(\alpha)+n^{-1 / 2} x\right)-F\left(q(\alpha)+n^{-1 / 2} x\right)\right)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} U _ {n i} \underset{d}{\longrightarrow} Z \sim \mathrm{\nobreakspace N}(0, F(q(\alpha))(1-F(q(\alpha)))) .
$$

Then

$$
    \begin{aligned}
    ℙ[\sqrt{n}(\widehat{q}(\alpha)-q(\alpha)) \leq x]
    & =ℙ\left[\widehat{q}(\alpha) \leq q(\alpha)+n^{-1 / 2} x\right] \cr
    & \leq ℙ\left[F _ {n}(\widehat{q}(\alpha)) \leq F _ {n}\left(q(\alpha)+n^{-1 / 2} x\right)\right] \cr
    & =ℙ\left[\alpha \leq F _ {n}\left(q(\alpha)+n^{-1 / 2} x\right)\right] \cr
    & =ℙ\left[\sqrt{n}\left(\alpha-F\left(q(\alpha)+n^{-1 / 2} x\right)\right) \leq \sqrt{n}\left(F _ {n}\left(q(\alpha)+n^{-1 / 2} x\right)-F\left(q(\alpha)+n^{-1 / 2} x\right)\right)\right] \cr
    & =ℙ\left[-f(q(\alpha)) x+O\left(n^{-1}\right) \leq \sqrt{n}\left(F _ {n}\left(q(\alpha)+n^{-1 / 2} x\right)-F\left(q(\alpha)+n^{-1 / 2} x\right)\right)\right] \cr
    & \rightarrow ℙ[-f(q(\alpha)) x \leq Z]
    \cr
    & =ℙ[Z / f(q(\alpha)) \leq x] .
    \end{aligned}
    \qquad (11.4)
$$

Replacing the weak inequality $\leq$ in the probability statement in (11.4) with the strict inequality $\lt$ we find that the first two lines can be replaced by

$$
    ℙ[\sqrt{n}(\hat{q}(\alpha)-q(\alpha))\lt x] \geq ℙ\left[F _ {n}(\hat{q}(\alpha)) \leq F _ {n}\left(q(\alpha)+n^{-1 / 2} x\right)\right]
$$

which also converges to $ℙ[Z / f(q(\alpha)) \leq x]$. We deduce that

$$
    ℙ[\sqrt{n}(\widehat{q}(\alpha)-q(\alpha)) \leq x] \rightarrow ℙ[Z / f(q(\alpha)) \leq x]
$$

for all $x$.

This means that $\sqrt{n}(\widehat{q}(\alpha)-q(\alpha))$ is asymptotically normal with variance $F(q(\alpha))(1-F(q(\alpha))) / f(q(\alpha))^{2}$ as stated.

**Note (printed slip).** In the opening Taylor expansion of the proof and again in the probability chain following (11.4), √n(F(q(α) + n⁻¹ᐟ²x) − F(q(α))) is printed as f(q(α))x + O(n⁻¹); multiplying the Taylor remainder by √n yields o(1) under differentiability of F at q(α) (and O(n⁻¹ᐟ²), not O(n⁻¹), even for smooth f).

**Note (printed slip).** In the CLT display of the proof, √n(Fₙ(q(α) + n⁻¹ᐟ²x) − F(q(α) + n⁻¹ᐟ²x)) is equated to (1/√n) ∑ᵢ₌₁ⁿ Uₙᵢ; since Uₙᵢ = 𝟙{Xᵢ ≤ q(α) + n⁻¹ᐟ²x} is uncentered, read (1/√n) ∑ᵢ₌₁ⁿ (Uₙᵢ − 𝔼[Uₙᵢ]).

**Note (addendum).** Mathematical completion (valid proof of Theorem 11.9 and Bahadur representation): (1) *Exact hypotheses*: Because a Lebesgue density is defined only up to null sets, assume $X _ {1}, \dots, X _ {n} \in ℝ$ are i.i.d., $\alpha \in (0, 1)$, and $F$ is differentiable at $q(\alpha)$ with strictly positive derivative $f(q(\alpha)) := F^{\prime}(q(\alpha)) \gt 0$ (satisfied whenever $X$ has a density $f$ near $q(\alpha)$ that is *continuous at* $q(\alpha)$ with $f(q(\alpha)) \gt 0$; if $f(q(\alpha)) = 0$, e.g. $f(x) = \frac{3}{2}x^{2}\mathbb{1} _ {[-1, 1]}(x)$ at $\alpha = 0.5$, $\widehat{q}(0.5)$ converges at the non-Gaussian $n^{1/6}$ rate). Differentiability implies continuity of $F$ at $q(\alpha)$, so $F(q(\alpha)) = \alpha$ and the asymptotic variance equals $\frac{\alpha(1 - \alpha)}{f(q(\alpha))^{2}}$ (matching intercept-only quantile regression in `hansen_2022_econometrics :: Theorem 24.4` and `hansen_2022_econometrics :: Result (24.7 simplified asymptotic covariance matrices)`). (2) *Repairing (11.4)*: For the Type 1 empirical quantile $\widehat{q}(\alpha) = \inf\lbrace u : F _ {n}(u) \ge \alpha\rbrace$, van der Vaart (1998, Lemma 21.1) gives the *exact* Galois identity $\lbrace\widehat{q}(\alpha) \le u _ {n}\rbrace = \lbrace\alpha \le F _ {n}(u _ {n})\rbrace$ at $u _ {n} := q(\alpha) + n^{-1/2}x$. More generally, for *any* estimator $\widetilde{q}(\alpha)$ satisfying $X _ {(j-1)} \le \widetilde{q}(\alpha) \le X _ {(j+1)}$ with $j = \lceil n\alpha \rceil$ ($n \gt \max(1/\alpha, 1/(1 - \alpha))$, covering Types 1, 2, 5, and 7), $\lbrace X _ {(r)} \le u _ {n}\rbrace = \lbrace F _ {n}(u _ {n}) \ge r/n\rbrace$ yields $\lbrace F _ {n}(u _ {n}) \ge (j+1)/n\rbrace \subseteq \lbrace\sqrt{n}(\widetilde{q}(\alpha) - q(\alpha)) \le x\rbrace \subseteq \lbrace F _ {n}(u _ {n}) \ge (j-1)/n\rbrace$. For each $r _ {n} \in \lbrace j-1, j, j+1\rbrace$, $\vert r _ {n}/n - \alpha\vert \le 2/n$, and Peano's definition of $F^{\prime}(q(\alpha)) = f(q(\alpha))$ gives $c _ {n} := \sqrt{n}(r _ {n}/n - F(u _ {n})) = -f(q(\alpha))x + o(1)$. Setting $W _ {ni} := \mathbb{1}\lbrace X _ {i} \le u _ {n}\rbrace - F(u _ {n})$, we have $𝔼[W _ {n i}] = 0$, $\vert W _ {ni}\vert \le 1$ (so $\sup _ {n,i}𝔼\vert W _ {ni}\vert^{3} \le 1$), and $\mathop{\mathrm{var}}\nolimits[W _ {ni}] = F(u _ {n})(1 - F(u _ {n})) \to \alpha(1 - \alpha) \gt 0$, so Theorem 9.2 (and Theorem 9.1) gives $Z _ {n} := \frac{1}{\sqrt{n}}\sum _ {i=1}^{n}W _ {ni} \xrightarrow{d} Z \sim \mathrm{N}(0, \alpha(1 - \alpha))$. By Theorem 8.7 and continuity of the nondegenerate Gaussian CDF (Definition 8.1) with $f(q(\alpha)) \gt 0$, both sandwich probabilities $ℙ[Z _ {n} \ge c _ {n}] = ℙ[c _ {n} - Z _ {n} \le 0]$ converge to $ℙ[-f(q(\alpha))x - Z \le 0] = ℙ[Z / f(q(\alpha)) \le x]$. (3) *Bahadur linear representation* (Ghosh (1971, Theorem 1); van der Vaart (1998, Lemma 21.3); van der Vaart (1998, Corollary 21.5)): Under the exact same minimal condition $F^{\prime}(q(\alpha)) = f(q(\alpha)) \gt 0$, $\sqrt{n}(\widetilde{q}(\alpha) - q(\alpha)) = -\frac{1}{\sqrt{n}}\sum _ {i=1}^{n}\frac{\mathbb{1}\lbrace X _ {i} \le q(\alpha)\rbrace - \alpha}{f(q(\alpha))} + o _ {p}(1)$ (proved either by the Hadamard functional delta method on $\sqrt{n}(F _ {n} - F)$ in van der Vaart (1998, Corollary 21.5), or elementarily via Ghosh (1971, Theorem 1) since $\sqrt{n}(\widetilde{q}(\alpha) - q(\alpha)) = O _ {p}(1)$ and $\mathop{\mathrm{var}}\nolimits[\sqrt{n}(F _ {n}(q(\alpha) + n^{-1/2}t) - F(q(\alpha) + n^{-1/2}t)) - \sqrt{n}(F _ {n}(q(\alpha)) - \alpha)] \le \vert F(q(\alpha) + n^{-1/2}t) - \alpha\vert \to 0$ for each $t \in ℝ$; under $F^{\prime\prime}$ bounded near $q(\alpha)$, the Bahadur-Kiefer remainder refines $o _ {p}(1)$ to $O _ {p}(n^{-1/4})$ as noted before van der Vaart (1998, Lemma 21.9)).

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 992-998; proof lines 1084-1133; manuscript p. 244.

**Note (references).** (1) Ghosh, Jayanta K. (1971): “A new proof of the Bahadur representation of quantiles and an application,” *The Annals of Mathematical Statistics*, 42, 1957-1961. · [DOI 10.1214/aoms/1177693063](https://doi.org/10.1214/aoms/1177693063) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/QuantileAsymptotics.lean#L836-L924). Also: [`theorem_11_9_sandwich`](../../../lean/Hansen_PSE/Ch11/QuantileAsymptotics.lean#L421-L834)
