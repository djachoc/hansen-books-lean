[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition 4.22

**Depends on:** Definition 4.16

**Statement.**
**Definition 4.22** The **joint distribution** function of $(X, Y) \in ℝ^{m _ {X}} \times ℝ^{m _ {Y}}$ is

$$
    F(x, y)=ℙ[X \leq x, Y \leq y] .
$$

The **joint density** function of $(X, Y) \in ℝ^{m _ {X}} \times ℝ^{m _ {Y}}$ is

$$
    f(x, y)=\frac{\partial^{m _ {x}+m _ {y}}}{\partial x _ {1} \cdots \partial y _ {m _ {y}}} F(x, y) .
$$

The **marginal density** functions of $X$ and $Y$ are

$$
    \begin{aligned}
    f _ {X}(x) & =\int f(x, y) d y \cr
    f _ {Y}(y) & =\int f(x, y) d x .
    \end{aligned}
$$

The **conditional densities** of $Y$ given $X=x$ and $X$ given $Y=y$ are

$$
    \begin{aligned}
    & f _ {Y \mid X}(y \mid x)=\frac{f(x, y)}{f _ {X}(x)} \cr
    & f _ {X \mid Y}(x \mid y)=\frac{f(x, y)}{f _ {Y}(y)} .
    \end{aligned}
$$

The **conditional expectation** of $Y$ given $X=x$ is

$$
    𝔼[Y \mid X=x]=\int y f _ {Y \mid X}(y \mid x) d y .
$$

The random vectors $Y$ and $X$ are **independent** if their joint density factors as

$$
    f(x, y)=f _ {X}(x) f _ {Y}(y) .
$$

The continuous random variables $\left(X _ {1}, \ldots, X _ {m}\right)$ are **mutually independent** if their joint density factors into the products of marginal densities, thus

$$
    f\left(x _ {1}, \ldots, x _ {m}\right)=f _ {1}\left(x _ {1}\right) \cdots f _ {m}\left(x _ {m}\right) .
$$

**Note (printed slip).** The differentiation formula uses lower-case x and y as dimension subscripts, while the setup denotes the dimensions by m_X and m_Y.

**Note (addendum).** Mathematical completion: Complementing the dimension-subscript slip ($m _ {X}, m _ {Y} \ge 1$), the density formulas assume $(X, Y)$ is absolutely continuous with respect to Lebesgue measure $\lambda _ {m _ {X} + m _ {Y}}$ with joint density $f \in L^{1}(ℝ^{m _ {X} + m _ {Y}})$, $f \ge 0$ (cf. `hansen_2022_econometrics :: Definition (2.6 conditional density)`): by Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)), $f _ {X}(x) = \int _ {ℝ^{m _ {Y}}} f(x, y)\thinspace dy$ and $f _ {Y}(y) = \int _ {ℝ^{m _ {X}}} f(x, y)\thinspace dx$ are finite $\lambda _ {m _ {X}}$-a.e. and $\lambda _ {m _ {Y}}$-a.e.; $f _ {Y \mid X}(y \mid x) = f(x, y)/f _ {X}(x)$ is defined on $\lbrace x \in ℝ^{m _ {X}} : 0 \lt f _ {X}(x) \lt \infty\rbrace$ (which carries $ℙ _ {X}$-probability ${1}$), and $f _ {X \mid Y}(x \mid y)$ on $\lbrace y \in ℝ^{m _ {Y}} : 0 \lt f _ {Y}(y) \lt \infty\rbrace$; and the vector integral $𝔼[Y \mid X = x] = \int _ {ℝ^{m _ {Y}}} y f _ {Y \mid X}(y \mid x)\thinspace dy \in ℝ^{m _ {Y}}$ is evaluated componentwise and is finite for $ℙ _ {X}$-a.e. $x$ whenever $𝔼\Vert Y\Vert \lt \infty$ (`Theorem 4.23`). For general (not necessarily continuous) random vectors, $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$ (`ProbabilityTheory.IndepFun` in `Mathlib`; Davidson (1994, Theorem 10.21)) is defined by $F(x, y) = F _ {X}(x)F _ {Y}(y)$ for all $(x, y) \in ℝ^{m _ {X}} \times ℝ^{m _ {Y}}$ (equivalently $\varphi _ {X, Y}(s, t) = \varphi _ {X}(s)\varphi _ {Y}(t)$ for all $(s, t) \in ℝ^{m _ {X}} \times ℝ^{m _ {Y}}$, or $f(x, y) = f _ {X}(x)f _ {Y}(y)$ $\lambda _ {m _ {X} + m _ {Y}}$-a.e. when a joint density exists), and $(X _ {1}, \ldots, X _ {m})$ are mutually independent (`ProbabilityTheory.iIndepFun` in `Mathlib`; Bass (2024, Proposition 21.45)) iff $F(x _ {1}, \ldots, x _ {m}) = \prod _ {j=1}^{m} F _ {j}(x _ {j})$ for all $x \in ℝ^{m}$ (equivalently $\varphi _ {X}(t) = \prod _ {j=1}^{m}\varphi _ {X _ {j}}(t _ {j})$ for all $t \in ℝ^{m}$, or $f(x _ {1}, \ldots, x _ {m}) = \prod _ {j=1}^{m} f _ {j}(x _ {j})$ $\lambda _ {m}$-a.e. when a joint density exists; note for $m \ge 3$ that pairwise independence does *not* imply mutual independence, e.g., independent Rademacher ${\pm 1}$ variables $X _ {1}, X _ {2}$ with $X _ {3} := X _ {1}X _ {2}$).

**Note.** Section 4.21 takes X and Y to be continuous random vectors of dimensions m_X and m_Y. The definition collects their joint law, densities, conditional expectation and independence. Section 4.21 Pairs of Multivariate Vectors. Source passage: Ch_04/Ch_04.md, lines 1247-1293; manuscript p. 103.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
