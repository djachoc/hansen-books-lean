[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition (4.24 hierarchical distribution)

**Depends on:** Definition 4.5, Definition 4.9

**Statement.**
Often a useful way to build a probability structure for an economic model is to use a hierarchy. Each stage of the hierarchy is a random variable with a distribution whose parameters are treated as random variables. This can result in a compelling economic structure. The resulting probability distribution can in certain cases equal a known distribution, or can lead to a new distribution.

In general a two-layer hierarchical model takes the form

$$
    \begin{aligned}
    & X \mid Y \sim f(x \mid y) \cr
    & Y \sim g(y) .
    \end{aligned}
$$

The joint density of $X$ and $Y$ equals $f(x, y)=f(x \mid y) g(y)$. The marginal density of $X$ is

$$
    f(x)=\int f(x, y) d y=\int f(x \mid y) g(y) d y .
$$

More complicated structures can be built. A three-layer hierarchical model takes the form

$$
    \begin{aligned}
    & X \mid Y, Z \sim f(x \mid y, z) \cr
    & Y \mid Z \sim g(y \mid z) \cr
    & Z \sim h(z) .
    \end{aligned}
$$

The marginal density of $X$ is

$$
    f(x)=\iint f(x \mid y, z) g(y \mid z) h(z) d z d y .
$$

**Note (addendum).** Mathematical completion: Well-posedness of a continuous two-layer hierarchy requires $(x, y) \mapsto f(x \mid y) \ge 0$ to be jointly Borel-measurable with $\int f(x \mid y)\thinspace dx = 1$ for $g$-almost every $y$, and $g(y) \ge 0$ Borel-measurable with $\int g(y)\thinspace dy = 1$; Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)) then ensures $f(x, y) = f(x \mid y)g(y) \ge 0$ integrates to $\int\left(\int f(x \mid y)\thinspace dx\right)g(y)\thinspace dy = 1$ and $f(x) = \int f(x \mid y)g(y)\thinspace dy$ is a valid marginal density (and analogously for three layers via iterated Tonelli). More generally—unifying discrete-discrete, discrete-continuous, and continuous-discrete hierarchies in the examples below (`ProbabilityTheory.Kernel.comp` in `Mathlib`; Kallenberg (2021, Section 3.1))—if $Y \sim \mu$ on $(𝒴, ℬ(𝒴))$ and $\kappa : 𝒴 \times ℬ(𝒳) \to [0, 1]$ is a Markov kernel (measurable in $y$ for each $A \in ℬ(𝒳)$ and a probability measure in $A$ for each $y \in 𝒴$), then $ℙ[(X, Y) \in C] = \int _ {𝒴}\int _ {𝒳} \mathbb{1} _ {C}(x, y)\thinspace\kappa(y, dx)\thinspace\mu(dy)$ defines a unique joint probability law on $ℬ(𝒳) \otimes ℬ(𝒴)$ with marginal $ℙ[X \in A] = \int _ {𝒴} \kappa(y, A)\thinspace\mu(dy)$ (cf. `hansen_2022_econometrics :: Theorem 2.11` for hierarchical random coefficients).

**Note.** Section 4.24 Hierarchical Distributions. Source passage: Ch_04/Ch_04.md, lines 1395-1395, 1399-1428; manuscript p. 105-106.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Kallenberg, Olav (2021): *Foundations of Modern Probability*, Third Edition, Springer. · [DOI 10.1007/978-3-030-61871-1](https://doi.org/10.1007/978-3-030-61871-1)
