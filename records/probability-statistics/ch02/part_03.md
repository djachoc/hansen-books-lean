[Probability and Statistics: records](../README.md) / [`ch02`](../ch02.md) / part 3 of 3

### Result (2.21 means of truncated distributions)

**Depends on:** Definition (2.21 truncated distribution), Definition 2.11

**Regime.** Continuous distribution with density f truncated above or below at c, no moment condition stated.

**Delivers.** Conditional means for upper and lower truncation.

**Statement.**
The mean of the truncated distribution is

$$
    𝔼[X \mid X \leq c]=\frac{\int _ {-\infty}^{c} x f(x) d x}{F(c)} .
$$

The mean of the truncated distribution is

$$
    𝔼[X \mid X \geq c]=\frac{\int _ {c}^{\infty} x f(x) d x}{1-F(c)} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of truncated mean formulas and one-sided integrability hypotheses): Assume $X$ is absolutely continuous with density $f$ (Definition 2.9). For upper truncation ($X \le c$), assume $F(c) = \int _ {-\infty}^{c}f(x)\thinspace dx \gt 0$ and one-sided integrability $\int _ {-\infty}^{c}\vert x\vert f(x)\thinspace dx \lt \infty$; for lower truncation ($X \ge c$), assume $1 - F(c) = \int _ {c}^{\infty}f(x)\thinspace dx \gt 0$ and $\int _ {c}^{\infty}\vert x\vert f(x)\thinspace dx \lt \infty$ (full two-sided integrability $𝔼\vert X\vert \lt \infty$ is *not* required: e.g., $f(x) = x^{-2}\mathbb{1} _ {(1, \infty)}(x)$ has $𝔼[X] = \infty$, yet $\int _ {1}^{c}x\cdot x^{-2}\thinspace dx = \log c \lt \infty$ for every $c \gt 1$). Proof: Under upper truncation with $F(c) \gt 0$, for every $x \in ℝ$, $F^{\ast}(x) = ℙ[X \le x \mid X \le c] = \frac{F(\min(x, c))}{F(c)} = \int _ {-\infty}^{x}\frac{f(u)}{F(c)}\mathbb{1} _ {(-\infty, c]}(u)\thinspace du$, so the conditional distribution has PDF $f^{\ast}(u) = \frac{f(u)}{F(c)}\mathbb{1} _ {(-\infty, c]}(u)$ (`MeasureTheory.Measure.restrict` rescaled by $F(c)^{-1}$ in Mathlib). Since $\int _ {-\infty}^{\infty}\vert x\vert f^{\ast}(x)\thinspace dx = \frac{1}{F(c)}\int _ {-\infty}^{c}\vert x\vert f(x)\thinspace dx \lt \infty$, Definition 2.11 gives $𝔼[X \mid X \le c] = \int _ {-\infty}^{\infty}xf^{\ast}(x)\thinspace dx = \frac{\int _ {-\infty}^{c}xf(x)\thinspace dx}{F(c)}$. Under lower truncation with $1 - F(c) \gt 0$, continuity of $F$ gives $ℙ[X \ge c] = 1 - F(c)$ and $F^{\ast}(x) = \frac{\max(F(x) - F(c), 0)}{1 - F(c)} = \int _ {-\infty}^{x}\frac{f(u)}{1 - F(c)}\mathbb{1} _ {[c, \infty)}(u)\thinspace du$, so $f^{\ast}(u) = \frac{f(u)}{1 - F(c)}\mathbb{1} _ {[c, \infty)}(u)$ is the conditional PDF; under $\int _ {c}^{\infty}\vert x\vert f(x)\thinspace dx \lt \infty$, Definition 2.11 gives $𝔼[X \mid X \ge c] = \int _ {-\infty}^{\infty}xf^{\ast}(x)\thinspace dx = \frac{\int _ {c}^{\infty}xf(x)\thinspace dx}{1 - F(c)}$ (which in the Gaussian case yields the inverse Mills ratio formula in companion `hansen_2022_econometrics :: Definition (27.3 inverse Mills ratio)` and `hansen_2022_econometrics :: Result (27.3 censored and truncated conditional means)`).

**Note.** Section 2.21 Truncated Distributions. Source passage: Ch_02/Ch_02.md, lines 1059-1063, 1081-1085; manuscript p. 46.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L294-L306). Also: [`result_2_21_means_truncated_distributions_lower`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L308-L320), [`result_2_21_means_truncated_distributions`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L322-L333)

---

### Definition (2.22 censored random variable)

**Depends on:** Definition 2.1

**Statement.**
Sometimes a boundary constraint is forced on a random variable. For example, let $X$ be a desired level of consumption, but $X^{\ast}$ is constrained to satisfy $X^{\ast} \leq c$ (censored from above). In this case if $X\gt c$, the constrained consumption will satisfy $X^{\ast}=c$. We can write this as

$$
    X^{\ast}=\left\lbrace\begin{array}{cc}
    X, & X \leq c \cr
    c, & X\gt c .
    \end{array}\right.
$$

Similarly if $X^{\ast}$ is constrained to satisfy $X^{\ast} \geq c$ then when $X\lt c$ the constrained version will satisfy $X^{\ast}=c$. We can write this as

$$
    X^{\ast}=\left\lbrace\begin{array}{cc}
    X, & X \geq c \cr
    c, & X\lt c .
    \end{array}\right.
$$

Censoring is related to truncation but is different. Under truncation the random variables exceeding the boundary are excluded. Under censoring they are transformed to satisfy the constraint.

**Note (addendum).** Mathematical completion: Equivalently in lattice notation, upper censoring at $c \in ℝ$ is $X^{\ast} = \min(X, c) = X \wedge c$ and lower censoring at $c \in ℝ$ is $X^{\ast} = \max(X, c) = X \vee c$ (yielding the Tobit transformation $Y = \max(Y^{\ast}, 0)$ at $c = 0$ in companion `hansen_2022_econometrics :: Definition (27.2 Tobit regression model)`). Because $x \mapsto \min(x, c)$ and $x \mapsto \max(x, c)$ are continuous (${1}$-Lipschitz), hence Borel measurable on $ℝ$ (Bass (2024, Proposition 5.6) and Bass (2024, Proposition 5.7)), $X^{\ast}$ is always a well-defined random variable on $(S, ℬ, ℙ)$.

**Note.** Section 2.22 Censored Distributions. Source passage: Ch_02/Ch_02.md, lines 1102-1120; manuscript p. 47-48.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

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

---

### Definition 2.21

**Depends on:** Definition 2.13

**Statement.**
**Definition 2.21** The **moment generating function (MGF)** of $X$ is $M(t)=𝔼[\exp (t X)]$.

**Note (addendum).** Mathematical completion: Because $\exp(tX) \gt 0$ everywhere on $S$ for every $t \in ℝ$, $M(t) \in (0, \infty]$ is always well-defined in the extended sense of Definition 2.23 ($I _ {2} = 0$), with $M(0) = 𝔼[1] = 1$ (`ProbabilityTheory.mgf` in Mathlib). Moreover, the effective convergence domain $𝒟 _ {M} := \lbrace t \in ℝ : M(t) \lt \infty\rbrace$ (`ProbabilityTheory.integrableExpSet` in Mathlib) is always an *interval* containing ${0}$: if $t _ {1}, t _ {2} \in 𝒟 _ {M}$ and $t = \lambda t _ {1} + (1 - \lambda)t _ {2}$ with $\lambda \in [0, 1]$, convexity of $u \mapsto e^{u}$ implies $e^{tX} \le \lambda e^{t _ {1}X} + (1 - \lambda)e^{t _ {2}X}$, so $M(t) \le \lambda M(t _ {1}) + (1 - \lambda)M(t _ {2}) \lt \infty$ (and for $t \gt 0$, Markov's inequality yields the Chernoff tail bound $ℙ[X \ge x] \le e^{-tx}M(t)$; see companion `hansen_2022_econometrics :: Result (Markov's Inequality (strong form) B.37)` and `hansen_2022_econometrics :: Result (Gaussian Tail Inequality (Chernoff Bound) B.39)`). However, $𝒟 _ {M}$ may be the singleton ${\lbrace0\rbrace}$ (e.g., Cauchy) or a half-line $(-\infty, 0]$ (e.g., lognormal or right-Pareto); the distribution-characterization and moment-differentiation properties in Section 2.23 require ${0}$ to lie in the *interior* of $𝒟 _ {M}$, i.e., $M(t) \lt \infty$ for all $t \in (-t _ {0}, t _ {0})$ for some $t _ {0} \gt 0$.

**Note.** The section assumes the MGF is finite when it is used. Section 2.23 Moment Generating Function. Source passage: Ch_02/Ch_02.md, lines 1139-1139; manuscript p. 48.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (2.23 MGF characterizes the distribution)

**Depends on:** Definition 2.21

**Regime.** MGF used under the finiteness convention of Section 2.23.

**Delivers.** The MGF determines the distribution.

**Statement.**
The moment generating function has the important property that it completely characterizes the distribution of $X$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Curtiss MGF uniqueness on $(-t _ {0}, t _ {0})$ and Heyde lognormal moment-indeterminacy counterexample): (1) *Exact open-strip hypothesis and counterexamples*: Uniqueness requires $M _ {X}(t) = M _ {Y}(t) \lt \infty$ on a nonempty *open* interval—standardly $(-t _ {0}, t _ {0})$ for some $t _ {0} \gt 0$ (Curtiss (1942, Theorem 2)). Without finiteness on an open interval, $M _ {X} = M _ {Y}$ on $ℝ$ does *not* characterize the law: $X \sim \mathrm{Cauchy}(0, 1)$ and $Y = 2X \sim \mathrm{Cauchy}(0, 2)$ both satisfy $M(0) = 1$ and $M(t) = +\infty$ for all $t \ne 0$, yet $F _ {X} \ne F _ {Y}$. Moreover, even having finite matching moments of *all* integer orders $𝔼[X^{m}] = 𝔼[Y^{m}] \lt \infty$ ($m \ge 1$) fails to determine the distribution when $M(t) = \infty$ for $t \gt 0$ (Stieltjes moment indeterminacy, Heyde (1963); compare `Result (3.22 lognormal moments)`): for the standard lognormal density $f _ {0}(x) = (2\pi)^{-1/2}x^{-1}\exp(-(\log x)^{2}/2)$ on $x \gt 0$ and $f _ {1}(x) = f _ {0}(x)(1 + \sin(2\pi\log x)) \ge 0$, substituting $u = \log x - m$ (so $\sin(2\pi(u + m)) = \sin(2\pi u)$ for every integer $m \ge 0$) gives $\int _ {0}^{\infty}x^{m}f _ {0}(x)\sin(2\pi\log x)\thinspace dx = e^{m^{2}/2}(2\pi)^{-1/2}\int _ {-\infty}^{\infty}e^{-u^{2}/2}\sin(2\pi u)\thinspace du = 0$ by oddness, so $f _ {1}$ integrates to ${1}$ ($m = 0$) and shares every moment $e^{m^{2}/2}$ ($m \ge 1$) with $f _ {0}$ despite $f _ {1} \ne f _ {0}$. (2) *Proof under* $M _ {X}(t) = M _ {Y}(t) \lt \infty$ *on* $(-t _ {0}, t _ {0})$ ($t _ {0} \gt 0$): Define the complex Laplace transform $\Phi _ {X}(z) := 𝔼[\exp(zX)]$ on the open vertical strip $S _ {t _ {0}} := \lbrace z \in ℂ : \vert\mathop{\mathrm{Re}}\nolimits(z)\vert \lt t _ {0}\rbrace$. For any $r \in (0, t _ {0})$, $\delta := (t _ {0} - r)/2 \gt 0$, and $\vert\mathop{\mathrm{Re}}\nolimits(z)\vert \le r$, we have $\vert e^{zX}\vert = e^{\mathop{\mathrm{Re}}\nolimits(z)X} \le e^{rX} + e^{-rX} \in L^{1}(ℙ)$ and $\vert Xe^{zX}\vert \le \delta^{-1}(e^{(r+\delta)X} + e^{-(r+\delta)X}) \in L^{1}(ℙ)$ (since $\vert\delta x\vert \le e^{\vert\delta x\vert}$ and $r + \delta \lt t _ {0}$); applying dominated convergence (Theorem A.26; Bass (2024, Theorem 7.9)) to difference quotients $(e^{(z+h)X} - e^{z X})/h$ shows $\Phi _ {X}$ and $\Phi _ {Y}$ are complex-differentiable (holomorphic) with $\Phi' _ {X}(z) = 𝔼[Xe^{zX}]$ on the connected open strip $S _ {t _ {0}}$. Since $\Phi _ {X}(t) = M _ {X}(t) = M _ {Y}(t) = \Phi _ {Y}(t)$ for all $t \in (-t _ {0}, t _ {0}) \subset S _ {t _ {0}}$ and $(-t _ {0}, t _ {0})$ has accumulation points in $S _ {t _ {0}}$, the identity theorem for holomorphic functions implies $\Phi _ {X}(z) = \Phi _ {Y}(z)$ throughout $S _ {t _ {0}}$. Restricting to the imaginary axis $z = i\tau$ ($\tau \in ℝ \implies \mathop{\mathrm{Re}}\nolimits(i\tau) = 0 \in (-t _ {0}, t _ {0}){}$) yields $C _ {X}(\tau) = \Phi _ {X}(i\tau) = \Phi _ {Y}(i\tau) = C _ {Y}(\tau)$ for all $\tau \in ℝ$ (Definition 2.22), and Lévy's Fourier inversion and uniqueness theorem for characteristic functions (Bass (2024, Theorem 21.39), Bass (2024, Corollary 21.40), Davidson (1994, Theorem 11.12), and Billingsley (1995, Theorem 26.2)) concludes $ℙ _ {X} = ℙ _ {Y}$ and $F _ {X} = F _ {Y}$.

**Note.** Section 2.23 Moment Generating Function. Source passage: Ch_02/Ch_02.md, lines 1171-1171; manuscript p. 49.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Billingsley, Patrick (1995): *Probability and Measure*, Third Edition, New York: Wiley. · [ISBN 0-471-00710-2](https://openlibrary.org/isbn/0471007102) (3) Curtiss, John H. (1942): “A note on the theory of moment generating functions,” *The Annals of Mathematical Statistics*, 13, 430-433. · [DOI 10.1214/aoms/1177731541](https://doi.org/10.1214/aoms/1177731541) (4) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (5) Heyde, C. C. (1963): “On a property of the lognormal distribution,” *Journal of the Royal Statistical Society: Series B*, 25, 392-393. · [DOI 10.1111/j.2517-6161.1963.tb00521.x](https://doi.org/10.1111/j.2517-6161.1963.tb00521.x)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MGFAndCumulants.lean#L21-L76)

---

### Theorem 2.17

**Depends on:** Definition 2.21, Definition 2.18, Definition 2.12

**Regime.** MGF finite in a neighborhood of zero. The proof treats a continuously distributed random variable.

**Delivers.** The value at zero is one and the derivatives there give the raw moments.

**Statement.**
**Theorem 2.17 Moments and the MGF**. If $M(t)$ is finite for $t$ in a neighborhood of 0 then $M(0)=1$,

$$
    \begin{aligned}
    & \left.\frac{d}{d t} M(t)\right\vert _ {t=0}=𝔼[X], \cr
    & \left.\frac{d^{2}}{d t^{2}} M(t)\right\vert _ {t=0}=𝔼\left[X^{2}\right],
    \end{aligned}
$$

and

$$
    \left.\frac{d^{m}}{d t^{m}} M(t)\right\vert _ {t=0}=𝔼\left[X^{m}\right],
$$

for any moment which is finite.

**Proof.**
We use the assumption that $X$ is continuously distributed. Then

$$
    M(t)=\int _ {-\infty}^{\infty} \exp (t x) f(x) d x
$$

so

$$
    M(0)=\int _ {-\infty}^{\infty} \exp (0 x) f(x) d x=\int _ {-\infty}^{\infty} f(x) d x=1.
$$

The first derivative is

$$
    \begin{aligned}
    \frac{d}{d t} M(t) & =\frac{d}{d t} \int _ {-\infty}^{\infty} \exp (t x) f(x) d x \cr
    & =\int _ {-\infty}^{\infty} \frac{d}{d t} \exp (t x) f(x) d x \cr
    & =\int _ {-\infty}^{\infty} \exp (t x) x f(x) d x.
    \end{aligned}
$$

Evaluated at $t=0$ we find

$$
    \left.\frac{d}{d t} M(t)\right\vert _ {t=0}=\int _ {-\infty}^{\infty} \exp (0 x) x f(x) d x=\int _ {-\infty}^{\infty} x f(x) d x=𝔼[X]
$$

as claimed. Similarly

$$
    \begin{aligned}
    \frac{d^{m}}{d t^{m}} M(t) & =\int _ {-\infty}^{\infty} \frac{d^{m}}{d t^{m}} \exp (t x) f(x) d x \cr
    & =\int _ {-\infty}^{\infty} \exp (t x) x^{m} f(x) d x
    \end{aligned}
$$

so

$$
    \left.\frac{d^{m}}{d t^{m}} M(t)\right\vert _ {t=0}=\int _ {-\infty}^{\infty} \exp (0 x) x^{m} f(x) d x=\int _ {-\infty}^{\infty} x^{m} f(x) d x=𝔼\left[X^{m}\right]
$$

as claimed.

**Note (addendum).** Mathematical completion (automatic finiteness of all moments, dominated-convergence proof, and power-series analyticity): (1) *Automatic finiteness of all moments*: Explicitly interpret 'in a neighborhood of ${0}$' as an *open* interval $(-t _ {0}, t _ {0})$ with $t _ {0} \gt 0$ on which $M(t) \lt \infty$. Then the trailing proviso 'for any moment which is finite' is automatically satisfied for *every* integer $m \ge 1$: fixing $t _ {1} \in (0, t _ {0})$, the Maclaurin term $e^{t _ {1}\vert x\vert} \ge \frac{t _ {1}^{m}\vert x\vert^{m}}{m!}$ (Definition A.10) yields $\vert x\vert^{m} \le m!\thinspace t _ {1}^{-m}e^{t _ {1}\vert x\vert} \le m!\thinspace t _ {1}^{-m}(e^{t _ {1}x} + e^{-t _ {1}x})$ for all $x \in ℝ$, whence $𝔼\vert X\vert^{m} \le m!\thinspace t _ {1}^{-m}(M(t _ {1}) + M(-t _ {1})) \lt \infty$. (2) *Rigorous proof for arbitrary distributions without assuming a density*: The printed proof assumes $X$ has a density and exchanges $\frac{d^{m}}{dt^{m}}$ with $\int _ {-\infty}^{\infty}$ without justification. For any random variable $X$ with $M(t) \lt \infty$ on $(-t _ {0}, t _ {0})$ (compare Theorem A.22 and Davidson (1994, Theorem 9.31)), first $M(0) = 𝔼[e^{0}] = 1$. Fix any $r \in (0, t _ {0})$ and set $\delta := (t _ {0} - r)/2 \gt 0$, so $r + \delta = (t _ {0} + r)/2 \lt t _ {0}$. For every $m \ge 0$, $s \in [-r, r]$, and $x \in ℝ$, $\vert x\vert^{m+1}e^{sx} \le \vert x\vert^{m+1}e^{r\vert x\vert} \le (m + 1)!\thinspace\delta^{-(m+1)}e^{(r+\delta)\vert x\vert} \le (m + 1)!\thinspace\delta^{-(m+1)}(e^{(r+\delta)x} + e^{-(r+\delta)x}) =: G _ {m+1}(x)$, with $𝔼[G _ {m+1}(X)] = (m + 1)!\thinspace\delta^{-(m+1)}(M(r + \delta) + M(-(r + \delta))) \lt \infty$. By induction on $m \ge 0$, suppose $M^{(m)}(t) = 𝔼[X^{m}e^{t X}]$ on $(-r, r)$. For fixed $t \in (-r, r)$ and $0 \lt \vert h\vert \lt r - \vert t\vert$, the mean value theorem (Theorem A.14) applied to $s \mapsto X^{m}e^{sX}$ gives $\left\vert\frac{X^{m}e^{(t+h)X} - X^{m}e^{tX}}{h}\right\vert = \vert X^{m+1}e^{\xi X}\vert \le G _ {m+1}(X) \in L^{1}(ℙ)$ for some $\xi$ between $t$ and $t + h$ ($\vert\xi\vert \lt r$); since the difference quotient converges pointwise to $X^{m+1}e^{t X}$ as $h \to 0$, Lebesgue's dominated convergence theorem (Theorem A.26; Bass (2024, Theorem 7.9); `hasDerivAt_integral_of_dominated_loc_of_deriv_le` in Mathlib) gives $M^{(m+1)}(t) = 𝔼[X^{m+1}e^{t X}]$ on $(-r, r)$, and evaluating at $t = 0$ yields $M^{(m)}(0) = 𝔼[X^{m}]$ for all $m \ge 1$. Moreover, for every $\vert t\vert \lt t _ {0}$, $\sum _ {m=0}^{\infty}𝔼\left[\frac{\vert tX\vert^{m}}{m!}\right] = 𝔼[e^{\vert tX\vert}] \le M(t) + M(-t) \lt \infty$ by Tonelli's theorem, so Fubini's theorem (Theorem A.23) gives the convergent power series $M(t) = \sum _ {m=0}^{\infty}𝔼[X^{m}]\frac{t^{m}}{m!}$ on $(-t _ {0}, t _ {0})$.

**Note.** Section 2.23 Moment Generating Function. Source passage: Ch_02/Ch_02.md, lines 1174-1189; proof lines 1217-1260; manuscript p. 49.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MGFAndCumulants.lean#L78-L84)

---

### Definition (2.24 cumulant generating function)

**Depends on:** Definition 2.21

**Statement.**
The **cumulant generating function** is the natural log of the moment generating function

$$
    K(t)=\log M(t) .
$$

**Note (addendum).** Mathematical completion: Since $M(t) = 𝔼[\exp(tX)] \gt 0$ at every $t \in 𝒟 _ {M} := \lbrace t \in ℝ : M(t) \lt \infty\rbrace$, $K(t) = \log M(t) \in ℝ$ is finite and well-defined on the exact effective domain $𝒟 _ {M}$, an interval containing ${0}$ with $K(0) = 0$ (`ProbabilityTheory.cgf` in Mathlib). Two structural properties make $K$ fundamental in probability theory: (1) *Convexity*: for $t _ {1}, t _ {2} \in 𝒟 _ {M}$ and $\lambda \in (0, 1)$, Hölder's inequality (Theorem 4.15; Bass (2024, Proposition 15.1)) with conjugate exponents $p = 1/\lambda$ and $q = 1/(1 - \lambda)$ gives $M(\lambda t _ {1} + (1 - \lambda)t _ {2}) = 𝔼[(e^{t _ {1}X})^{\lambda}(e^{t _ {2}X})^{1-\lambda}] \le M(t _ {1})^{\lambda}M(t _ {2})^{1-\lambda}$, whence $K(\lambda t _ {1} + (1 - \lambda)t _ {2}) \le \lambda K(t _ {1}) + (1 - \lambda)K(t _ {2})$. (2) *Additivity under independence* (`ProbabilityTheory.IndepFun.cgf_add` in Mathlib): if $X$ and $Y$ are independent (Theorem 4.6; Bass (2024, Theorem 21.10)), then for every $t \in 𝒟 _ {M _ {X}} \cap 𝒟 _ {M _ {Y}}$, $M _ {X+Y}(t) = 𝔼[e^{tX}e^{tY}] = M _ {X}(t)M _ {Y}(t) \in (0, \infty)$, so taking logarithms yields $K _ {X+Y}(t) = K _ {X}(t) + K _ {Y}(t)$, while for affine transformations $a + b X$ ($a, b \in ℝ$), $K _ {a+b X}(t) = a t + K _ {X}(b t)$.

**Note.** Section 2.24 Cumulants. Source passage: Ch_02/Ch_02.md, lines 1264-1268; manuscript p. 50.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Definition (2.24 cumulants)

**Depends on:** Definition (2.24 cumulant generating function)

**Statement.**
Since $M(0)=1$ we see $K(0)=0$. Expanding as a power series we obtain

$$
    K(t)=\sum _ {r=1}^{\infty} \kappa _ {r} \frac{t^{r}}{r!}
$$

where

$$
    \kappa _ {r}=K^{(r)}(0)
$$

is the $r^{t h}$ derivative of $K(t)$, evaluated at $t=0$. The constants $\kappa _ {r}$ are known as the **cumulants** of the distribution. Note that $\kappa _ {0}=K(0)=0$ since $M(0)=1$.

**Note (addendum).** Mathematical completion: Defining $\kappa _ {r} = K^{(r)}(0)$ for all $r \ge 1$ via the MGF requires $M(t) \lt \infty$ on an open neighborhood $(-t _ {0}, t _ {0})$ ($t _ {0} \gt 0$), so that $M$ is $C^{\infty}$ with $M(0) = 1 \gt 0$ (hence $K = \log M$ is $C^{\infty}$ near ${0}$). Even without an MGF, whenever $𝔼\vert X\vert^{p} \lt \infty$ ($p \ge 1$), the characteristic function $C _ {X}(t) = 𝔼[e^{i t X}]$ is $p$ times differentiable with $C _ {X}(0) = 1$, so the finite-order cumulants $\kappa _ {1}, \ldots, \kappa _ {p}$ are defined via Faà di Bruno's chain rule as $\kappa _ {r} := (-i)^{r}\frac{d^{r}}{dt^{r}}\big\vert _ {t=0}\log C _ {X}(t)$ (Bobkov, Chistyakov, and Götze (2023, Proposition 4.1.1)) and satisfy Bikjalis's inequality $\vert\kappa _ {p}\vert \le (p - 1)!\thinspace 𝔼\vert X\vert^{p}$ when $𝔼[X] = 0$ (Bobkov, Chistyakov, and Götze (2023, Proposition 4.1.3)). Crucially, cumulants are *additive under independence* and *semi-invariant*: if $X$ and $Y$ are independent (Bass (2024, Theorem 21.10), Bass (2024, Proposition 21.38), and Theorem 4.6) with $M _ {X}(t), M _ {Y}(t) \lt \infty$ on $(-t _ {0}, t _ {0})$ (or $𝔼\vert X\vert^{p}, 𝔼\vert Y\vert^{p} \lt \infty$ via $\log C _ {X+Y}(t) = \log C _ {X}(t) + \log C _ {Y}(t)$ near ${0}$), differentiating $K _ {X+Y}(t) = K _ {X}(t) + K _ {Y}(t)$ $r$ times at $t = 0$ (Theorem A.11) proves $\kappa _ {r}(X + Y) = \kappa _ {r}(X) + \kappa _ {r}(Y)$ for every $r \ge 1$, while differentiating $K _ {a+b X}(t) = a t + K _ {X}(b t)$ yields $\kappa _ {1}(a + bX) = a + b\kappa _ {1}(X)$ and $\kappa _ {r}(a + bX) = b^{r}\kappa _ {r}(X)$ for all $r \ge 2$. Note finally that the Maclaurin series $K(t) = \sum _ {r=1}^{\infty}\kappa _ {r}\frac{t^{r}}{r!}$ need *not* converge on the entire real interval where $M(t) \lt \infty$: because the complex extension $\Phi _ {X}(z) = 𝔼[e^{zX}]$ can vanish off the real axis (for $X \sim \mathrm{Bernoulli}(1/2)$, $\Phi _ {X}(z) = (1 + e^{z})/2$ is entire yet vanishes at $z = \pm i\pi$), $\log\Phi _ {X}(z)$ has branch points at complex zeros of $\Phi _ {X}$, so the series converges on $\vert t\vert \lt \rho$ for $\rho := \sup\lbrace r \in (0, t _ {0}] : \Phi _ {X}(z) \ne 0 \text{ for all } \vert z\vert \lt r\rbrace \gt 0$ ($\rho = \pi$ for $\mathrm{Bernoulli}(1/2){}$).

**Note.** Section 2.24 Cumulants. Source passage: Ch_02/Ch_02.md, lines 1270-1282; manuscript p. 50.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9)

---

### Result (2.24 cumulants and central moments)

**Depends on:** Definition (2.24 cumulants), Definition 2.18, Definition 2.19, Theorem 2.17, Definition (2.17 first central moment convention)

**Regime.** Moments and derivatives of the cumulant generating function through the orders displayed.

**Delivers.** Identities through order six and inverse formulas for orders four through six.

**Statement.**
The first six cumulants are as follows.

$$
    \begin{aligned}
    & \kappa _ {1}=\mu _ {1} \cr
    & \kappa _ {2}=\mu _ {2} \cr
    & \kappa _ {3}=\mu _ {3} \cr
    & \kappa _ {4}=\mu _ {4}-3 \mu _ {2}^{2} \cr
    & \kappa _ {5}=\mu _ {5}-10 \mu _ {3} \mu _ {2} \cr
    & \kappa _ {6}=\mu _ {6}-15 \mu _ {4} \mu _ {2}-10 \mu _ {3}^{2}+30 \mu _ {2}^{3} .
    \end{aligned}
$$

We see that the first three cumulants correspond to the central moments, but higher cumulants are polynomial functions of the central moments.

Inverting, we can also express the central moments in terms of the cumulants, for example, the $4^{t h}$ through $6^{t h}$ are as follows.

$$
    \begin{aligned}
    & \mu _ {4}=\kappa _ {4}+3 \kappa _ {2}^{2} \cr
    & \mu _ {5}=\kappa _ {5}+10 \kappa _ {3} \kappa _ {2} \cr
    & \mu _ {6}=\kappa _ {6}+15 \kappa _ {4} \kappa _ {2}+10 \kappa _ {3}^{2}+15 \kappa _ {2}^{3} .
    \end{aligned}
$$

**Proof.**
The cumulants are related to the central moments. We can calculate that

$$
    \begin{aligned}
    & K^{(1)}(t)=\frac{M^{(1)}(t)}{M(t)} \cr
    & K^{(2)}(t)=\frac{M^{(2)}(t)}{M(t)}-\left(\frac{M^{(1)}(t)}{M(t)}\right)^{2}
    \end{aligned}
$$

so $\kappa _ {1}=\mu _ {1}$ and $\kappa _ {2}=\mu _ {2}^{\prime}-\mu _ {1}^{2}=\mu _ {2}$.

**Note (addendum).** Mathematical completion (complete proof of $\kappa _ {1}, \ldots, \kappa _ {6}$, inverse formulas $\mu _ {4}, \mu _ {5}, \mu _ {6}$, and contrast with non-additivity of $\mu _ {4}$): Assume $M _ {X}(t) \lt \infty$ on $(-t _ {0}, t _ {0})$ ($t _ {0} \gt 0$; or $𝔼\vert X\vert^{6} \lt \infty$, defining cumulants up to order ${6}$ from the ${6}\text{th}$-order Taylor expansion of $\log C _ {X}$ in Bobkov, Chistyakov, and Götze (2023, Proposition 4.1.1) and Bobkov, Chistyakov, and Götze (2023, Lemma 4.1.2)). The printed proof derives only $\kappa _ {1}$ and $\kappa _ {2}$. To derive all orders cleanly in terms of central moments, center $X$ by setting $\widetilde{X} := X - \mu _ {1}$ ($\mu _ {1} = 𝔼[X]$). Then $M _ {\widetilde{X}}(t) = 𝔼[e^{t(X - \mu _ {1})}] = e^{-\mu _ {1}t}M _ {X}(t)$, so $K _ {X}(t) = \mu _ {1}t + K _ {\widetilde{X}}(t)$ for $\vert t\vert$ small; differentiating at $t = 0$ immediately yields $\kappa _ {1} = \mu _ {1} + 𝔼[\widetilde{X}] = \mu _ {1}$ and shift invariance $\kappa _ {r}(X) = \kappa _ {r}(\widetilde{X})$ for every $r \ge 2$. Since $𝔼[\widetilde{X}] = 0$ and $𝔼[\widetilde{X}^{r}] = \mu _ {r}$ ($r \ge 2$), Taylor's theorem (Theorem A.15) gives $M _ {\widetilde{X}}(t) = 1 + u(t)$ where $u(t) := \frac{\mu _ {2}}{2}t^{2} + \frac{\mu _ {3}}{6}t^{3} + \frac{\mu _ {4}}{24}t^{4} + \frac{\mu _ {5}}{120}t^{5} + \frac{\mu _ {6}}{720}t^{6} + o(t^{6})$. Because $u(t) = O(t^{2})$, $u(t)^{4} = O(t^{8})$, so $\log(1 + u) = u - \frac{u^{2}}{2} + \frac{u^{3}}{3} + o(t^{6})$. Computing $u^{2} = \frac{\mu _ {2}^{2}}{4}t^{4} + \frac{\mu _ {2}\mu _ {3}}{6}t^{5} + (\frac{\mu _ {2}\mu _ {4}}{24} + \frac{\mu _ {3}^{2}}{36})t^{6} + o(t^{6})$ and $u^{3} = \frac{\mu _ {2}^{3}}{8}t^{6} + o(t^{6})$, substituting into $K _ {\widetilde{X}}(t) = u - \frac{u^{2}}{2} + \frac{u^{3}}{3} + o(t^{6})$, and multiplying the coefficient of $t^{r}$ by $r!$ yields $\kappa _ {2} = 2!(\frac{\mu _ {2}}{2}) = \mu _ {2}$, $\kappa _ {3} = 3!(\frac{\mu _ {3}}{6}) = \mu _ {3}$, $\kappa _ {4} = 24(\frac{\mu _ {4}}{24} - \frac{\mu _ {2}^{2}}{8}) = \mu _ {4} - 3\mu _ {2}^{2}$, $\kappa _ {5} = 120(\frac{\mu _ {5}}{120} - \frac{\mu _ {2}\mu _ {3}}{12}) = \mu _ {5} - 10\mu _ {3}\mu _ {2}$, and $\kappa _ {6} = 720(\frac{\mu _ {6}}{720} - \frac{\mu _ {2}\mu _ {4}}{48} - \frac{\mu _ {3}^{2}}{72} + \frac{\mu _ {2}^{3}}{24}) = \mu _ {6} - 15\mu _ {4}\mu _ {2} - 10\mu _ {3}^{2} + 30\mu _ {2}^{3}$. Conversely, writing $K _ {\widetilde{X}}(t) = w(t) + o(t^{6})$ with $w(t) := \sum _ {r=2}^{6}\kappa _ {r}\frac{t^{r}}{r!} = O(t^{2})$ in $M _ {\widetilde{X}}(t) = \exp(K _ {\widetilde{X}}(t)) = 1 + w + \frac{w^{2}}{2} + \frac{w^{3}}{6} + o(t^{6})$ gives $\mu _ {4} = 24(\frac{\kappa _ {4}}{24} + \frac{\kappa _ {2}^{2}}{8}) = \kappa _ {4} + 3\kappa _ {2}^{2}$, $\mu _ {5} = 120(\frac{\kappa _ {5}}{120} + \frac{\kappa _ {2}\kappa _ {3}}{12}) = \kappa _ {5} + 10\kappa _ {3}\kappa _ {2}$, and $\mu _ {6} = 720(\frac{\kappa _ {6}}{720} + \frac{\kappa _ {2}\kappa _ {4}}{48} + \frac{\kappa _ {3}^{2}}{72} + \frac{\kappa _ {2}^{3}}{48}) = \kappa _ {6} + 15\kappa _ {4}\kappa _ {2} + 10\kappa _ {3}^{2} + 15\kappa _ {2}^{3}$. Note how cumulant additivity (`Definition (2.24 cumulants)`) contrasts with central moments at order $r \ge 4$: for independent $X, Y$ with $𝔼\vert X\vert^{4}, 𝔼\vert Y\vert^{4} \lt \infty$, $\kappa _ {4}(X + Y) = \kappa _ {4}(X) + \kappa _ {4}(Y)$, whereas $\mu _ {4}(X + Y) = \kappa _ {4}(X + Y) + 3(\mu _ {2}(X) + \mu _ {2}(Y))^{2} = \mu _ {4}(X) + \mu _ {4}(Y) + 6\mu _ {2}(X)\mu _ {2}(Y)$.

**Note.** Before listing the identities, the text differentiates log M twice and identifies the first two cumulants. It gives the higher orders and the inverse formulas without further derivation. Section 2.24 Cumulants. Source passage: Ch_02/Ch_02.md, lines 1294-1317; proof lines 1284-1293; manuscript p. 50-51.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MGFAndCumulants.lean#L88-L103). Also: [`result_2_24_cumulants_central_moments_inv`](../../../lean/Hansen_PSE/Ch02/MGFAndCumulants.lean#L105-L120)

---

### Definition 2.22

**Depends on:** Definition 2.13

**Statement.**
**Definition 2.22** The **characteristic function (CF)** of $X$ is $C(t)=𝔼[\exp (i t X)]$ where $i=\sqrt{-1}$.

**Note (addendum).** Mathematical completion: Since Definition 2.13 and Definition 2.23 define expectation only for *real-valued* random variables, the complex expectation in `MeasureTheory.charFun` (Mathlib) is defined componentwise via Euler's identity $\exp(itX) = \cos(tX) + i\sin(tX)$ as $C(t) := 𝔼[\cos(tX)] + i𝔼[\sin(tX)] \in ℂ$. Because $\cos(tx)$ and $\sin(tx)$ are continuous (hence Borel measurable) and bounded by ${1}$ on $ℝ$, $𝔼\vert\cos(tX)\vert \le 1$, $𝔼\vert\sin(tX)\vert \le 1$, and $\vert\exp(itX)\vert = 1$ everywhere on $S$; hence $C(t)$ is finite for *every* random variable $X$ and all $t \in ℝ$, satisfies $C(0) = 1$, $\vert C(t)\vert \le 𝔼\vert e^{itX}\vert = 1$ (Davidson (1994, Theorem 11.3)), and $C(-t) = \overline{C(t)}$, is uniformly continuous on $ℝ$ (Bass (2024, Proposition 21.37)), factors under independence as $C _ {X+Y}(t) = C _ {X}(t)C _ {Y}(t)$ (Bass (2024, Proposition 21.38)), has $k$-th derivative $C^{(k)}(0) = i^{k}𝔼[X^{k}]$ whenever $𝔼\vert X\vert^{k} \lt \infty$ (Bass (2024, Proposition 21.43) and Davidson (1994, Corollary 11.5)), and—unlike the MGF—uniquely determines the Borel law $ℙ _ {X}$ without any moment condition by Lévy's inversion theorem (Bass (2024, Theorem 21.39), Bass (2024, Corollary 21.40), and Davidson (1994, Theorem 11.12)).

**Note.** The source observes that the complex exponential is bounded, so the characteristic function exists for every random variable. Section 2.25 Characteristic Function. Source passage: Ch_02/Ch_02.md, lines 1336-1336; manuscript p. 51.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Theorem 2.18

**Depends on:** Definition 2.22, Theorem 2.16, Definition (2.20 symmetric distribution)

**Regime.** Distribution symmetric about zero. No moment condition.

**Delivers.** A real characteristic function expressed as an expected cosine.

**Statement.**
**Theorem 2.18** If $X$ is symmetrically distributed about 0 its characteristic function equals $C(t)=𝔼[\cos (t X)]$.

**Proof.**
Since $\exp (i u)=\cos (u)+i \sin (u)$ is bounded, the characteristic function exists for all random variables.

If $X$ is symmetrically distributed about zero then since the sine function is odd and bounded, $𝔼[\sin (X)]=0$. It follows that for symmetrically distributed random variables the characteristic function can be written in terms of the cosine function only.

**Note (addendum).** Mathematical completion: Two points complete the printed proof: (1) The proof writes $𝔼[\sin(X)] = 0$ (which is only $t = 1$); for arbitrary $t \in ℝ$, apply oddness to $g _ {t}(x) := \sin(tx)$, which satisfies $g _ {t}(-x) = -\sin(tx) = -g _ {t}(x)$ and $\vert g _ {t}(x)\vert \le 1$. (2) Although Theorem 2.18 depends on Theorem 2.16 (which was stated for distributions with a density $f$), symmetry about ${0}$ in general means $-X \stackrel{d}{=} X$ (`Definition (2.20 symmetric distribution)`), including discrete, singular, and mixed distributions without densities; directly from $-X \stackrel{d}{=} X$ and boundedness $\vert\sin(tX)\vert \le 1$, $𝔼[\sin(tX)] = 𝔼[\sin(-tX)] = -𝔼[\sin(tX)] \implies 𝔼[\sin(tX)] = 0$ for all $t \in ℝ$, giving $C(t) = 𝔼[\cos(tX)] + i\cdot 0 = 𝔼[\cos(tX)] \in [-1, 1]$. Conversely, if $C _ {X}(t) \in ℝ$ for all $t \in ℝ$, then $C _ {-X}(t) = C _ {X}(-t) = \overline{C _ {X}(t)} = C _ {X}(t)$, so $-X \stackrel{d}{=} X$ by characteristic-function uniqueness (Bass (2024, Corollary 21.40) and Davidson (1994, Theorem 11.12)).

**Note.** The two preceding paragraphs use the complex exponential identity and the oddness and boundedness of the sine function. Section 2.25 Characteristic Function. Source passage: Ch_02/Ch_02.md, lines 1342-1342; proof lines 1338-1340; manuscript p. 51.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MGFAndCumulants.lean#L124-L163)

---

### Definition (2.26 positive and negative half-line integrals)

**Depends on:** Definition 2.7, Definition 2.13

**Statement.**
Define the Riemann-Stieltijes integrals

$$
    \begin{aligned}
    & I _ {1}=\int _ {0}^{\infty} x d F(x)  \qquad (2.8)
    \end{aligned}
$$

$$
    \begin{aligned}
    & I _ {2}=\int _ {-\infty}^{0} x d F(x). \qquad (2.9)
    \end{aligned}
$$

The integral $I _ {1}$ is the integral over the positive real line and the integral $I _ {2}$ is the integral over the negative real line. The number $I _ {1}$ can be 0, positive, or positive infinity. The number $I _ {2}$ can be 0, negative, or negative infinity.

**Note (addendum).** Mathematical completion: Writing both $\int _ {0}^{\infty}x\thinspace dF(x)$ and $\int _ {-\infty}^{0}x\thinspace dF(x)$ with closed endpoint ${0}$ avoids double-counting a point mass $ℙ[X = 0] \gt 0$ only because the integrand $x$ vanishes at ${0}$ ($0\cdot ℙ[X = 0] = 0$; for a general integrand $g(x)$ with $g(0) \ne 0$, one must split into $(0, \infty)$ and $(-\infty, 0]$). In measure theory and Mathlib, $I _ {1}$ and $I _ {2}$ are expressed without endpoint ambiguity via the Borel-measurable positive and negative parts $X^{+} := \max(X, 0) \ge 0$ and $X^{-} := \max(-X, 0) \ge 0$ (Bass (2024, Proposition 5.7), with $X = X^{+} - X^{-}$ and $\vert X\vert = X^{+} + X^{-}$) as $I _ {1} = 𝔼[X^{+}] \in [0, \infty]$ and $I _ {2} = -𝔼[X^{-}] \in [-\infty, 0]$.

**Note.** Section 2.26 Expectation: Mathematical Details. Source passage: Ch_02/Ch_02.md, lines 1363-1377; manuscript p. 52.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Definition 2.23

**Depends on:** Definition (2.26 positive and negative half-line integrals)

**Statement.**
**Definition 2.23** The **expectation** $𝔼[X]$ of a random variable $X$ is

$$
    𝔼[X]=\left\lbrace\begin{array}{cc}
    I _ {1}+I _ {2} & \text { if both } I _ {1}\lt\infty \text { and } I _ {2}\gt-\infty \cr
    \infty & \text { if } I _ {1}=\infty \text { and } I _ {2}\gt-\infty \cr
    -\infty & \text { if } I _ {1}\lt\infty \text { and } I _ {2}=-\infty \cr
    \text { undefined } & \text { if both } I _ {1}=\infty \text { and } I _ {2}=-\infty .
    \end{array}\right.
$$

**Note (addendum).** Mathematical completion: Definition 2.23 is the standard extended Lebesgue expectation $𝔼[X] = 𝔼[X^{+}] - 𝔼[X^{-}] \in [-\infty, \infty]$ whenever $\min(𝔼[X^{+}], 𝔼[X^{-}]) \lt \infty$ (compare companion `hansen_2022_econometrics :: Definition (2.2 expectation)`). For Lean 4 / Mathlib formalization, note a crucial convention difference: Mathlib's real-valued Bochner integral `MeasureTheory.integral` (`∫ ω, X ω ∂P : ℝ`) returns the junk value $0 \in ℝ$ whenever $𝔼\vert X\vert = \infty$ (`¬ MeasureTheory.Integrable X P`), rather than $\pm\infty$ or `undefined`; hence theorems asserting finite identities in Mathlib must explicitly assume `MeasureTheory.Integrable X P`, while extended $[0, \infty]$-valued calculations use `MeasureTheory.lintegral` (`∫⁻ ω, ENNReal.ofReal (X ω) ∂P` and `∫⁻ ω, ENNReal.ofReal (-X ω) ∂P`).

**Note.** Section 2.26 Expectation: Mathematical Details. Source passage: Ch_02/Ch_02.md, lines 1379-1388; manuscript p. 52.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (2.26 well-defined expectation)

**Depends on:** Definition 2.23

**Statement.**
This definition allows for an expectation to be finite, infinite, or undefined. The expectation $𝔼[X]$ is finite if and only if

$$
    𝔼\vert X\vert=\int _ {-\infty}^{\infty}\vert x\vert d F(x)\lt\infty .
$$

In this case it is common to say that $𝔼[X]$ is **well-defined**.

**Note (addendum).** Mathematical completion: Proof of the stated equivalence: since $\vert X\vert = X^{+} + X^{-}$ with $X^{+}, X^{-} \ge 0$, we have $\max(I _ {1}, -I _ {2}) \le I _ {1} + (-I _ {2}) = 𝔼\vert X\vert \le 2\max(I _ {1}, -I _ {2})$; therefore both $I _ {1} \lt \infty$ and $I _ {2} \gt -\infty$ (the exact condition in Definition 2.23 for $𝔼[X] \in ℝ$ to be finite) hold if and only if $𝔼\vert X\vert \lt \infty$ (`MeasureTheory.Integrable X P` in Mathlib; compare `hansen_2022_econometrics :: Definition (2.2 expectation)`). Note on terminology: whereas Hansen uses 'well-defined' to mean finite integrability $𝔼\vert X\vert \lt \infty$, many measure-theory texts say $𝔼[X]$ 'exists' in $[-\infty, \infty]$ whenever $\min(I _ {1}, -I _ {2}) \lt \infty$ and reserve 'integrable' for $𝔼\vert X\vert \lt \infty$.

**Note.** Section 2.26 Expectation: Mathematical Details. Source passage: Ch_02/Ch_02.md, lines 1390-1396; manuscript p. 52.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (2.26 finite absolute moment)

**Depends on:** Definition 2.23

**Statement.**
More generally, $X$ has a finite $r^{t h}$ moment if

$$
    𝔼\vert X\vert^{r}\lt\infty . \qquad (2.10)
$$

**Note (addendum).** Mathematical completion: Implicitly $r \gt 0$ (for $r = 0$ with $0^{0} := 1$, $𝔼\vert X\vert^{0} = 1 \lt \infty$ holds trivially for every random variable, while negative orders $r \lt 0$ additionally require $ℙ[X = 0] = 0$); in Mathlib, $r \gt 0$ and $𝔼\vert X\vert^{r} \lt \infty$ corresponds to `MeasureTheory.MemLp X (ENNReal.ofReal r) P`.

**Note.** Section 2.26 Expectation: Mathematical Details. Source passage: Ch_02/Ch_02.md, lines 1398-1402; manuscript p. 52.

---

### Result (2.26 finiteness of lower moments)

**Depends on:** Definition (2.26 finite absolute moment), Theorem 2.11

**Regime.** Finite absolute moment of order r and 0 ≤ s ≤ r.

**Delivers.** Finite absolute moments of all lower nonnegative orders.

**Statement.**
(2.10) implies $𝔼\vert X\vert^{s}\lt\infty$ for all $0 \leq s \leq r$. Thus, for example, if the fourth moment is finite then the first, second and third moments are also finite, and so is the $3.9^{t h}$ absolute moment.

**Referenced equations:**

$$
    𝔼\vert X\vert^{r}\lt\infty . \qquad (2.10)
$$

**Proof.**
By Lyapunov's Inequality (Theorem 2.11),

**Note (addendum).** Mathematical completion: Assume $r \gt 0$ in (2.10). Note that Theorem 2.11 requires strictly positive exponents ($0 \lt s \le r$), so the boundary case $s = 0$ included in $\text{'}0 \le s \le r$' must be checked separately: with the convention $\vert x\vert^{0} = 1$ for all $x \in ℝ$ (including $0^{0} = 1$), $𝔼\vert X\vert^{0} = 𝔼[1] = 1 \lt \infty$ holds directly by Axiom 2 of Definition 1.2; for $0 \lt s \le r$, Theorem 2.11 (Davidson (1994, Theorem 9.23) and `hansen_2022_econometrics :: Result (Lyapunov's Inequality B.35)`) gives $𝔼\vert X\vert^{s} \le (𝔼\vert X\vert^{r})^{s/r} \lt \infty$ (`MeasureTheory.MemLp.mono_exponent` in Mathlib, or directly $\vert X\vert^{s} \le 1 + \vert X\vert^{r} \implies 𝔼\vert X\vert^{s} \le 1 + 𝔼\vert X\vert^{r} \lt \infty$). For integer orders $1 \le m \le r$, $𝔼\vert X\vert^{m} \lt \infty$ in turn guarantees that the raw moment $𝔼[X^{m}]$ (Definition 2.18) and central moment $\mu _ {m}$ (for $m \ge 2$, Definition 2.19) are finite.

**Note.** The opening clause invokes Theorem 2.11. The remainder of the sentence states the implication and the next sentence illustrates it with a fourth moment. Section 2.26 Expectation: Mathematical Details. Source passage: Ch_02/Ch_02.md, lines 1405-1405; proof lines 1404-1404; manuscript p. 52.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MGFAndCumulants.lean#L167-L173)

---

[Previous part](part_02.md) · End of [`ch02`](../ch02.md)
