[Econometrics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.3

**Depends on:** Theorem 2.1, Definition (2.6 conditional expectation from a density)

**Regime.** Population expectation, integrable Y, with integrable g(X) additionally specified for the unconditional identity.

**Delivers.** Factors depending on the conditioning vector can be taken outside its conditional expectation.

**Statement.**
**Theorem 2.3 Conditioning Theorem**
If $𝔼\vert Y\vert\lt\infty$ then

$$
    𝔼[g(X) Y \mid X]=g(X) 𝔼[Y \mid X] . \qquad (2.7)
$$

If in addition $𝔼\vert g(X)\vert\lt\infty$ then

$$
    𝔼[g(X) Y]=𝔼[g(X) 𝔼[Y \mid X]] . \qquad (2.8)
$$

**Proof.**


$$
    𝔼[g(X) Y \mid X=x]=\int _ {ℝ} g(x) y f _ {Y \mid X}(y \mid x) d y=g(x) \int _ {ℝ} y f _ {Y \mid X}(y \mid x) d y=g(x) 𝔼[Y \mid X=x]
$$

This implies $𝔼[g(X) Y \mid X]=g(X) 𝔼[Y \mid X]$ which is (2.7). Equation (2.8) follows by applying the simple law of iterated expectations (Theorem 2.1) to (2.7).

**Note (addendum).** The box prints the extra condition for (2.8) as E&#124;g(X)&#124; < ∞. Finite first moments of Y and of g(X) separately do not guarantee that the product g(X)Y has a finite expectation, so read (2.8) under the condition E&#124;g(X)Y&#124; < ∞ (the form of condition used in part 4 of Theorem 2.4).

**Note (addendum).** Mathematical completion (exact product-integrability hypotheses, counterexamples, and general measure-theoretic proof): Complementing the addendum on (2.8), in `Mathlib` (`MeasureTheory.condExp_mul_of_stronglyMeasurable_left`; Davidson (1994, Theorem 10.10)) *both* (2.7) (which holds $ℙ$-almost surely) and (2.8) require $g : ℝ^{k} \to ℝ$ to be Borel-measurable, $𝔼\vert Y\vert \lt \infty$, *and* $𝔼\vert g(X)Y\vert \lt \infty$ so that $g(X)Y \in L^{1}(ℙ)$ admits a Radon–Nikodym conditional expectation $𝔼[g(X)Y \mid X] \in L^{1}(ℙ)$. Neither integrability hypothesis can be omitted or weakened to $𝔼\vert g(X)\vert \lt \infty$: (i) if $X \sim \mathrm{Uniform}(0, 1)$, $Y = X^{-2/3}$, and $g(x) = x^{-2/3}$, then $𝔼\vert Y\vert = 3 \lt \infty$ and $𝔼\vert g(X)\vert = 3 \lt \infty$, yet $g(X)Y = X^{-4/3}$ has $𝔼\vert g(X)Y\vert = \infty$, so $𝔼[g(X)Y \mid X]$ (as an $L^{1}$ conditional expectation) and $𝔼[g(X)Y]$ in (2.8) do not exist; (ii) conversely, if $X \equiv 0$, $g(x) = x$, and $Y \sim \mathrm{Cauchy}(0, 1)$, then $𝔼\vert g(X)Y\vert = 0 \lt \infty$ while $𝔼[Y \mid X] = 𝔼[Y]$ on the right-hand side of (2.7) does not exist. *General measure-theoretic proof* (without assuming a conditional density $f _ {Y \mid X}$): Let $m(X) = 𝔼[Y \mid X]$ from `Theorem 2.13`. First, if $g(x) = \sum _ {j=1}^{r} c _ {j}\mathbb{1} _ {B _ {j}}(x)$ is a Borel simple function ($B _ {j} \in ℬ(ℝ^{k}){}$), then for every $A \in ℬ(ℝ^{k})$, $A \cap B _ {j} \in ℬ(ℝ^{k})$ and linearity with (2.57) give $𝔼[\mathbb{1}\lbrace X \in A\rbrace g(X)Y] = \sum _ {j=1}^{r} c _ {j}𝔼[\mathbb{1}\lbrace X \in A \cap B _ {j}\rbrace Y] = \sum _ {j=1}^{r} c _ {j}𝔼[\mathbb{1}\lbrace X \in A \cap B _ {j}\rbrace m(X)] = 𝔼[\mathbb{1}\lbrace X \in A\rbrace g(X)m(X)]$. Second, for arbitrary Borel $g \ge 0$ with $𝔼\vert g(X)Y\vert \lt \infty$, pick simple Borel functions $0 \le g _ {n} \uparrow g$ pointwise. By the simple-function case applied to $\vert Y\vert \in L^{1}(ℙ)$ and `Result (Conditional Jensen's Inequality B.28)` ($\vert m(X)\vert \le 𝔼[\vert Y\vert \mid X]$ $ℙ$-a.s.), $𝔼[g _ {n}(X)\vert m(X)\vert] \le 𝔼[g _ {n}(X)𝔼[\vert Y\vert \mid X]] = 𝔼[g _ {n}(X)\vert Y\vert] \le 𝔼\vert g(X)Y\vert \lt \infty$, so Monotone Convergence (`hansen_2022_probabilitystatistics :: Theorem A.25`) gives $𝔼\vert g(X)m(X)\vert \le 𝔼\vert g(X)Y\vert \lt \infty$. Since $\vert\mathbb{1}\lbrace X \in A\rbrace g _ {n}(X)Y\vert \le \vert g(X)Y\vert \in L^{1}(ℙ)$ and $\vert\mathbb{1}\lbrace X \in A\rbrace g _ {n}(X)m(X)\vert \le \vert g(X)m(X)\vert \in L^{1}(ℙ)$, Dominated Convergence (`hansen_2022_probabilitystatistics :: Theorem A.26`) passes $𝔼[\mathbb{1}\lbrace X \in A\rbrace g _ {n}(X)Y] = 𝔼[\mathbb{1}\lbrace X \in A\rbrace g _ {n}(X)m(X)]$ to $n \to \infty$. Finally, for general Borel $g = g^{+} - g^{-}$ ($g^{\pm} := \max(\pm g, 0) \ge 0$), $\vert g^{\pm}(X)Y\vert \le \vert g(X)Y\vert \in L^{1}(ℙ)$ yields $𝔼[\mathbb{1}\lbrace X \in A\rbrace g(X)Y] = 𝔼[\mathbb{1}\lbrace X \in A\rbrace g(X)m(X)]$ for all $A \in ℬ(ℝ^{k})$, so `Theorem 2.13` gives $𝔼[g(X)Y \mid X] = g(X)𝔼[Y \mid X]$ $ℙ$-a.s. (2.7), and applying `Theorem 2.1` to $g(X)Y \in L^{1}(ℙ)$ yields (2.8).

**Note.** Section 2.7 Law of Iterated Expectations. Source passage: Ch_02/Ch_02.md, lines 370-381; proof lines 1943-1949; manuscript p. 22.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L167-L188)
