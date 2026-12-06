[Econometrics: records](../README.md) / [`exercises_ch24`](README.md)

### Exercise 24.4

**Depends on:** Definition 24.1, Definition (24.2 linear median regression model), Definition (24.3 LAD estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.4** Take the model $Y=X^{\prime} \beta+e$ where the distribution of $e$ given $X$ is symmetric about zero.

(a) Find $𝔼[Y \mid X]$ and med $[Y \mid X]$.
(b) Do OLS and LAD estimate the same coefficient $\beta$ or different coefficients?
(c) Under which circumstances would you prefer LAD over OLS? Under which circumstances would you prefer OLS over LAD? Explain.

**Note (addendum).** Mathematical completion (problem hypotheses): Symmetry of $e \mid X$ about ${0}$ ($-e \mid X \stackrel{d}{=} e \mid X$) alone does not guarantee existence of $𝔼[Y \mid X]$ or uniqueness of $\mathop{\mathrm{med}}\nolimits[Y \mid X]$: assume $𝔼[\vert e\vert \mid X] \lt \infty$ $P _ {X}$-a.s. for $𝔼[Y \mid X]$ in part (a) to exist, $F _ {e \mid X}(-\varepsilon \mid X) \lt 0.5 \lt F _ {e \mid X}(\varepsilon \mid X)$ (${\forall \varepsilon \gt 0}$, $P _ {X}$-a.s.) for $\mathop{\mathrm{med}}\nolimits[Y \mid X]$ to be unique, and—for consistent estimation and asymptotic efficiency comparisons in parts (b)–(c)—i.i.d. sampling with $𝔼[XX^{\prime}] \gt 0$, $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$ (when comparing OLS), and bounded continuous $f _ {e \mid X}(\cdot \mid X)$ near ${0}$ with $𝔼[XX^{\prime}f _ {e \mid X}(0 \mid X)] \gt 0$ (`Theorem 24.3` and `Theorem 24.4`).

**Note.** Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 745-749; manuscript p. 810.
