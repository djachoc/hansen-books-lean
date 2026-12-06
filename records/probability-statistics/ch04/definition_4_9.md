[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.9

**Depends on:** Definition 4.3, Definition 4.5

**Statement.**
**Definition 4.9** For continuous $X$ and $Y$ the **conditional density** of $Y$ given $X=x$ is

$$
    f _ {Y \mid X}(y \mid x)=\frac{f(x, y)}{f _ {X}(x)}
$$

for any $x$ such that $f _ {X}(x)\gt0$.

**Note (addendum).** Mathematical completion: Assumes $(X, Y)$ admits a joint Lebesgue density $f \in L^{1}(ℝ^{2})$ ($f \ge 0$; cf. `hansen_2022_econometrics :: Definition (2.6 conditional density)`). For $y \mapsto f _ {Y \mid X}(y \mid x) = f(x, y)/f _ {X}(x)$ to be a well-defined probability density on $ℝ$, $x$ must lie in $S _ {X} := \lbrace x \in ℝ : 0 \lt f _ {X}(x) \lt \infty\rbrace$ (excluding both $f _ {X}(x) = 0$ and $f _ {X}(x) = \infty$; by Tonelli's theorem (`Theorem A.23`, Bass (2024, Theorem 11.3)), $ℙ[f _ {X}(X) = 0] = \int _ {\lbrace f _ {X} = 0\rbrace} f _ {X}(x)\thinspace dx = 0$ and $\int _ {ℝ} f _ {X}(x)\thinspace dx = 1 \lt \infty$ ensures $\lambda _ {1}(\lbrace f _ {X} = \infty\rbrace) = 0$, so $ℙ[X \in S _ {X}] = 1$). Setting $f _ {Y \mid X}(y \mid x) := f _ {0}(y)$ for an arbitrary reference density $f _ {0}$ when $x \notin S _ {X}$ defines a global *Markov kernel* (regular conditional probability $\kappa _ {Y \mid X} : ℝ \times ℬ(ℝ) \to [0, 1]$, `ProbabilityTheory.condDistrib` in `Mathlib`, which exists and is $ℙ _ {X}$-almost everywhere unique for any random variables taking values in standard Borel / Polish spaces; Davidson (1994, Theorem 10.30), Kallenberg (2021, Theorem 8.5)), characterized globally by the disintegration identity $ℙ[(X, Y) \in C] = \int _ {ℝ}\int _ {ℝ} \mathbb{1} _ {C}(x, y)\thinspace\kappa _ {Y \mid X}(x, dy)\thinspace dℙ _ {X}(x)$ for all $C \in ℬ(ℝ^{2})$. This kernel formulation resolves the *Borel–Kolmogorov paradox*: conditioning on a null event $\lbrace X = x\rbrace$ ($ℙ[X = x] = 0$) is defined only relative to the conditioning map $X$ (equivalently $\sigma(X){}$) modulo $ℙ _ {X}$-null sets, *not* from the isolated null set alone—for $(X, Y) \sim \mathrm{N}(0, 𝑰 _ {2})$ on $\lbrace X \ne 0\rbrace$, the null events $\lbrace Y - X = 0\rbrace$ and $\lbrace Y/X = 1\rbrace$ coincide as subsets of $\Omega$, yet $f _ {X \mid Y - X}(x \mid 0) = \pi^{-1/2} e^{-x^{2}}$ whereas $f _ {X \mid Y/X}(x \mid 1) = \vert x\vert e^{-x^{2}}$ because the Jacobian factor $\vert x\vert$ enters the ratio coordinate.

**Note.** After Theorem 4.1 the text derives the density ratio by differentiating the conditional distribution with respect to y. Section 4.9 Conditional Distribution for Continuous $X$. Source passage: Ch_04/Ch_04.md, lines 374-380; manuscript p. 85.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Kallenberg, Olav (2021): *Foundations of Modern Probability*, Third Edition, Springer. · [DOI 10.1007/978-3-030-61871-1](https://doi.org/10.1007/978-3-030-61871-1)
