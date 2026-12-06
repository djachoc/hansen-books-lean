[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Result (2.22 distribution and mean under censoring)

**Depends on:** Definition (2.22 censored random variable), Definition 2.7, Definition 2.9, Definition 2.11

**Regime.** Continuously distributed original random variable under upper or lower censoring, no moment condition stated.

**Delivers.** Mixed distribution and expected value under each direction of censoring.

**Statement.**
When the original random variable $X$ is continuously distributed then the censored random variable $X^{\ast}$ will have a mixed distribution, with a continuous component over the unconstrained set and a discrete mass at the constrained boundary.

The expected value of a censored random variable is

$$
    \begin{array}{ll}
    X^{\ast} \leq c: & 𝔼\left[X^{\ast}\right]=\int _ {-\infty}^{c} x f(x) d x+c(1-F(c)) \cr
    X^{\ast} \geq c: & 𝔼\left[X^{\ast}\right]=\int _ {c}^{\infty} x f(x) d x+c F(c) .
    \end{array}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of mixed Lebesgue decomposition and censored mean formulas): (1) *Mixed-distribution condition and proof*: Let $X \sim F$ be continuous (Definition 2.8). Under upper censoring $X^{\ast} = \min(X, c)$, for $x \lt c$ we have $\lbrace\min(X, c) \le x\rbrace = \lbrace X \le x\rbrace$ so $F _ {X^{\ast}}(x) = F(x)$, whereas for $x \ge c$ we have $\min(X, c) \le c \le x$ everywhere so $F _ {X^{\ast}}(x) = 1$; thus $F _ {X^{\ast}}$ is continuous on $ℝ \setminus \lbrace c\rbrace$ and has point mass $ℙ[X^{\ast} = c] = F _ {X^{\ast}}(c) - F _ {X^{\ast}}(c-) = 1 - F(c)$ at $c$. Similarly, under lower censoring $X^{\ast} = \max(X, c)$, $F _ {X^{\ast}}(x) = 0$ for $x \lt c$ and $F _ {X^{\ast}}(x) = F(x)$ for $x \ge c$, giving $ℙ[X^{\ast} = c] = F(c)$ at $c$. Hence $X^{\ast}$ is genuinely *mixed* (having both a non-zero continuous component and a strictly positive atom at $c$) if and only if $0 \lt F(c) \lt 1$ (if $F(c) \in \lbrace0, 1\rbrace$, $X^{\ast}$ reduces to either $X$ $ℙ$-a.s. or the degenerate constant $c$ $ℙ$-a.s.). When $X$ has density $f$, the law of $X^{\ast}$ has Lebesgue decomposition (Bass (2024, Theorem 13.5)) $ℙ _ {X^{\ast}}(B) = \int _ {B \cap (-\infty, c)}f(x)\thinspace dx + (1 - F(c))\delta _ {c}(B)$ (upper) and $ℙ _ {X^{\ast}}(B) = \int _ {B \cap (c, \infty)}f(x)\thinspace dx + F(c)\delta _ {c}(B)$ (lower). (2) *Expected-value proof*: Assume $X$ has density $f$ (Definition 2.9), together with $\int _ {-\infty}^{c}\vert x\vert f(x)\thinspace dx \lt \infty$ for upper censoring (respectively $\int _ {c}^{\infty}\vert x\vert f(x)\thinspace dx \lt \infty$ for lower censoring; two-sided $𝔼\vert X\vert \lt \infty$ is unnecessary). Writing $X^{\ast} = g(X)$ with Borel $g(x) = x\mathbb{1} _ {(-\infty, c]}(x) + c\mathbb{1} _ {(c, \infty)}(x)$, we have $\int _ {-\infty}^{\infty}\vert g(x)\vert f(x)\thinspace dx \le \int _ {-\infty}^{c}\vert x\vert f(x)\thinspace dx + \vert c\vert(1 - F(c)) \lt \infty$; applying Definition 2.12 (LOTUS; Bass (2024, Proposition 21.3)) and linearity of integration gives $𝔼[X^{\ast}] = \int _ {-\infty}^{c}xf(x)\thinspace dx + c\int _ {c}^{\infty}f(x)\thinspace dx = \int _ {-\infty}^{c}xf(x)\thinspace dx + c(1 - F(c))$ (which equals $F(c)𝔼[X \mid X \le c] + c(1 - F(c))$ when $F(c) \gt 0$ by `Result (2.21 means of truncated distributions)`). Identically, for $h(x) = x\mathbb{1} _ {[c, \infty)}(x) + c\mathbb{1} _ {(-\infty, c)}(x)$ under $\int _ {c}^{\infty}\vert x\vert f(x)\thinspace dx \lt \infty$, Definition 2.12 yields $𝔼[X^{\ast}] = \int _ {c}^{\infty}xf(x)\thinspace dx + c\int _ {-\infty}^{c}f(x)\thinspace dx = \int _ {c}^{\infty}xf(x)\thinspace dx + cF(c)$ (matching companion `hansen_2022_econometrics :: Result (27.3 censored and truncated conditional means)`).

**Note.** Section 2.22 Censored Distributions. Source passage: Ch_02/Ch_02.md, lines 1122-1122, 1126-1133; manuscript p. 48.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L457-L471)
