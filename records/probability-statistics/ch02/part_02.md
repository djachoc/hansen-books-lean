[Probability and Statistics: records](../README.md) / [`ch02`](../ch02.md) / part 2 of 3

### Theorem 2.5

**Depends on:** Definition 2.11, Definition 2.12, Theorem 2.3

**Regime.** Continuously distributed X and constants a and b. The expectation integral converges as in Definition 2.11.

**Delivers.** Linearity of expectation for an affine transformation.

**Statement.**
**Theorem 2.5 Linearity of Expectation**. For any constants $a$ and $b$,

$$
    𝔼[a+b X]=a+b 𝔼[X] .
$$

**Proof.**
Suppose $X$ is continuously distributed. Then

$$
    \begin{aligned}
    𝔼[a+b X] & =\int _ {-\infty}^{\infty}(a+b x) f(x) d x \cr
    & =a \int _ {-\infty}^{\infty} f(x) d x+b \int _ {-\infty}^{\infty} x f(x) d x \cr
    & =a+b 𝔼[X]
    \end{aligned}
$$

since $\int _ {-\infty}^{\infty} f(x) d x=1$ and $\int _ {-\infty}^{\infty} x f(x) d x=𝔼[X]$.

**Note (addendum).** Mathematical completion: Assumes $X$ has finite expectation $𝔼\vert X\vert = \int _ {-\infty}^{\infty}\vert x\vert f(x)\thinspace dx \lt \infty$ (except in the trivial case $b = 0$, where $𝔼[a + 0\cdot X] = a$ directly). Under $𝔼\vert X\vert \lt \infty$, $\vert a + bx\vert f(x) \le \vert a\vert f(x) + \vert b\vert\thinspace\vert x\vert f(x) \in L^{1}(ℝ)$, ensuring $a + b X$ is integrable and justifying splitting the Lebesgue integral into two convergent integrals (Theorem A.17; Bass (2024, Theorem 7.4)). The same linearity identity holds for *every* integrable random variable $X$ ($𝔼\vert X\vert \lt \infty$, discrete, absolutely continuous, singular, or mixed) via linearity of the Bochner/Lebesgue integral (`MeasureTheory.integral_add` and `MeasureTheory.integral_smul` in Mathlib; Bass (2024, Theorem 7.4) and Bass (2024, Proposition 7.5)).

**Note.** Section 2.13 Expectation of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 615-619; proof lines 621-631; manuscript p. 38.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L26-L33)

---

### Definition 2.13

**Depends on:** Definition 2.7, Definition A.18

**Statement.**
**Definition 2.13** For any random variable $X$ with distribution $F(x)$ the **expectation** is

$$
    𝔼[X]=\int _ {-\infty}^{\infty} x d F(x)
$$

if the integral is convergent.

**Note (addendum).** Mathematical completion: Although Section 2.15 names $\int _ {-\infty}^{\infty}g(x)\thinspace dF(x)$ a *Riemann–Stieltjes* integral (Definition A.18), a classical Riemann–Stieltjes integral $\int _ {a}^{b}g(x)\thinspace dF(x)$ fails to exist whenever $g$ and $F$ share a discontinuity point (for example, if $X \equiv 0$ so $F(x) = \mathbb{1} _ {[0, \infty)}(x)$ jumps at ${0}$ and $g(x) = \mathbb{1} _ {[0, \infty)}(x)$, upper Riemann–Stieltjes sums equal ${1}$ while lower sums equal ${0}$). To unify discrete, continuous, singular, and mixed distributions across all Borel transformations $g(X)$ (including discontinuous indicators), $\int _ {-\infty}^{\infty}g(x)\thinspace dF(x)$ must be interpreted in probability theory and Mathlib (`MeasureTheory.integral` and `StieltjesFunction.measure`) as the *Lebesgue–Stieltjes* pushforward integral $\int _ {ℝ}g\thinspace d\mu _ {F} = \int _ {S}g(X(\omega))\thinspace dℙ(\omega)$ against the unique Borel probability measure $\mu _ {F} = ℙ _ {X}$ determined by $F$ (Theorem 2.2; Bass (2024, Proposition 21.3), Davidson (1994, Theorem 9.6), and `hansen_2022_econometrics :: Definition (2.2 expectation)`), with convergence meaning absolute integrability $\int _ {ℝ}\vert g\vert\thinspace d\mu _ {F} \lt \infty$ (which coincides with Riemann–Stieltjes whenever $g$ is continuous, reduces to $\sum _ {j}g(\tau _ {j})\pi _ {j}$ for discrete $X$, and reduces to $\int _ {-\infty}^{\infty}g(x)f(x)\thinspace dx$ when $\mu _ {F}$ has density $f$).

**Note.** Section 2.15 uses Riemann–Stieltjes integration to cover both discrete and continuous random variables. Section 2.15 Unifying Notation. Source passage: Ch_02/Ch_02.md, lines 676-682; manuscript p. 39.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition 2.14

**Depends on:** Definition 2.13

**Statement.**
**Definition 2.14** The **mean** of $X$ is $\mu=𝔼[X]$.

**Note.** Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 690-690; manuscript p. 40.

---

### Definition 2.15

**Depends on:** Definition 2.14, Definition 2.13

**Statement.**
**Definition 2.15** The **variance** of $X$ is $\sigma^{2}=\mathop{\mathrm{var}}\nolimits[X]=𝔼\left[(X-𝔼[X])^{2}\right]$.

**Note (addendum).** Mathematical completion: Writing $(X - 𝔼[X])^{2}$ requires $𝔼[X] \in ℝ$ to be finite ($𝔼\vert X\vert \lt \infty$); if $𝔼[X]$ is infinite or undefined, $𝔼[X^{2}] = \infty$ as well, and one conventionally sets $\mathop{\mathrm{var}}\nolimits[X] = +\infty$ (matching $\inf _ {c \in ℝ}𝔼[(X - c)^{2}] = +\infty$ in companion `hansen_2022_econometrics :: Result (2.11 best constant predictor)`, whereas Mathlib's real-valued `ProbabilityTheory.variance` returns the junk value ${0}$ outside $L^{2}$, alongside `ProbabilityTheory.evariance` in $[0, \infty]$). Moreover, $\mathop{\mathrm{var}}\nolimits[X] \lt \infty$ holds if and only if $𝔼[X^{2}] \lt \infty$ (`MeasureTheory.MemLp X 2 P`): if $𝔼[X^{2}] \lt \infty$, Theorem 2.11 gives $𝔼\vert X\vert \le (𝔼[X^{2}])^{1/2} \lt \infty$ and Theorem 2.14 gives $(X - 𝔼[X])^{2} \le 2X^{2} + 2(𝔼[X])^{2} \in L^{1}(ℙ)$; conversely, if $𝔼\vert X\vert \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[X] \lt \infty$, then $X^{2} = ((X - 𝔼[X]) + 𝔼[X])^{2} \le 2(X - 𝔼[X])^{2} + 2(𝔼[X])^{2} \in L^{1}(ℙ)$.

**Note.** Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 694-694; manuscript p. 40.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (2.16 variance and degeneracy)

**Depends on:** Definition 2.15, Definition 2.16

**Regime.** A random variable X. No moment condition stated.

**Delivers.** Variance is nonnegative and equals zero exactly for a degenerate variable.

**Statement.**
The variance is necessarily non-negative $\sigma^{2} \geq 0$. It is either finite or infinite. It is zero only for degenerate random variables.

A degenerate random variable is essentially non-random, and has a variance of zero.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $\sigma^{2} \ge 0$ and $\sigma^{2} = 0 \iff X$ is degenerate): Assume $𝔼\vert X\vert \lt \infty$ so $\mu := 𝔼[X] \in ℝ$ is defined (if $𝔼\vert X\vert = \infty$, then $𝔼[X^{2}] = \infty$, $X$ cannot be degenerate since a degenerate variable has $𝔼\vert X\vert = \vert c\vert \lt \infty$, and $\sigma^{2} = +\infty \gt 0$). First, since $Y := (X - \mu)^{2} \ge 0$ everywhere on $S$, its negative-half integral vanishes ($I _ {2} = 0$ in Definition 2.23), so $\sigma^{2} = 𝔼[Y] \in [0, \infty]$ is always well-defined (finite or $+\infty$) and nonnegative. Second (`ProbabilityTheory.evariance_eq_zero_iff` in Mathlib), if $X$ is degenerate (Definition 2.16), i.e., $ℙ[X = c] = 1$ for some $c \in ℝ$ (so $ℙ _ {X} = \delta _ {c}$), then $\mu = \int _ {ℝ}x\thinspace d\delta _ {c}(x) = c$ and $\sigma^{2} = \int _ {ℝ}(x - c)^{2}\thinspace d\delta _ {c}(x) = 0$ (note that $X$ need only equal $c$ $ℙ$-almost surely, not for every $\omega \in S$: e.g., $X(\omega) = \mathbb{1} _ {\lbrace0\rbrace}(\omega)$ on $([0, 1], ℬ([0, 1]), \lambda)$ is non-constant pointwise yet $ℙ[X = 0] = 1$ and $\sigma^{2} = 0$). Conversely, suppose $\sigma^{2} = 𝔼[(X - \mu)^{2}] = 0$; by Bass (2024, Proposition 8.1), a nonnegative measurable function with zero integral vanishes $ℙ$-almost everywhere. Explicitly, for each integer $n \ge 1$ let $A _ {n} := \lbrace\vert X - \mu\vert \ge 1/n\rbrace = \lbrace(X - \mu)^{2} \ge n^{-2}\rbrace$; pointwise on $S$, $(X - \mu)^{2} = n^{-2}\mathbb{1} _ {A _ {n}} + ((X - \mu)^{2} - n^{-2}\mathbb{1} _ {A _ {n}})$ with both summands nonnegative, so $0 = 𝔼[(X - \mu)^{2}] \ge n^{-2}ℙ[A _ {n}] \ge 0$, forcing $ℙ[A _ {n}] = 0$ for all $n \ge 1$. Since $\lbrace X \ne \mu\rbrace = \bigcup _ {n=1}^{\infty}A _ {n}$, countable subadditivity (from Axiom 3 of Definition 1.2) yields $0 \le ℙ[X \ne \mu] \le \sum _ {n=1}^{\infty}ℙ[A _ {n}] = 0$, whence $ℙ[X = \mu] = 1$, proving $X$ is degenerate.

**Note.** Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 696-696, 700-700; manuscript p. 40.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L52-L57)

---

### Definition 2.16

**Depends on:** Definition 2.1

**Statement.**
**Definition 2.16** A random variable $X$ is **degenerate** if for some $c, ℙ[X=c]=1$.

**Note (addendum).** Mathematical completion: Definition 2.16 characterizes *almost-sure constancy* ($X = _ {\mathrm{a.e.}} c$, equivalently $ℙ _ {X} = \delta _ {c}$, the Dirac mass at $c$), allowing $X(\omega) \ne c$ on a $ℙ$-null event. Moreover, $c$ is unique: if $ℙ[X = c] = 1$ and $ℙ[X = c'] = 1$, then $ℙ[\lbrace X = c\rbrace \cap \lbrace X = c'\rbrace] = 1 \gt 0$ by part 7 of Theorem 1.2, so $\lbrace X = c\rbrace \cap \lbrace X = c'\rbrace \ne \varnothing$ and hence $c = c' = 𝔼[X]$.

**Note.** Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 698-698; manuscript p. 40.

---

### Definition 2.17

**Depends on:** Definition 2.15

**Statement.**
**Definition 2.17** The **standard deviation** of $X$ is the positive square root of the variance, $\sigma=\sqrt{\sigma^{2}}$.

**Note (addendum).** Mathematical completion: Read 'positive square root' as the *nonnegative* principal square root $\sigma = \sqrt{\sigma^{2}} \in [0, \infty]$ (finite iff $𝔼[X^{2}] \lt \infty$), since $\sigma = 0$ when $X$ is degenerate (`Result (2.16 variance and degeneracy)`). Consequently, any downstream formula dividing by $\sigma$—such as standardization $Z = (X - \mu)/\sigma$, skewness $\mu _ {3}/\sigma^{3}$ (Exercise 2.15), or kurtosis $\mu _ {4}/\sigma^{4}$—additionally requires non-degeneracy ${0 \lt \sigma \lt \infty}$.

**Note.** Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 704-704; manuscript p. 40.

---

### Theorem 2.6

**Depends on:** Definition 2.15, Theorem 2.5

**Regime.** Random variable X, no moment condition stated.

**Delivers.** Variance expressed in terms of the first two raw moments.

**Statement.**
**Theorem 2.6** $\mathop{\mathrm{var}}\nolimits[X]=𝔼\left[X^{2}\right]-(𝔼[X])^{2}$.

**Proof.**
To see this expand the quadratic

$$
    (X-𝔼[X])^{2}=X^{2}-2 X 𝔼[X]+(𝔼[X])^{2}
$$

and then take expectations to find

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[X] & =𝔼\left[(X-𝔼[X])^{2}\right] \cr
    & =𝔼\left[X^{2}\right]-2 𝔼[X 𝔼[X]]+𝔼\left[(𝔼[X])^{2}\right] \cr
    & =𝔼\left[X^{2}\right]-2 𝔼[X] 𝔼[X]+(𝔼[X])^{2} \cr
    & =𝔼\left[X^{2}\right]-(𝔼[X])^{2} .
    \end{aligned}
$$

The third equality uses the fact that $𝔼[X]$ is a constant. The fourth combines terms.

**Note (addendum).** Mathematical completion: Requires $𝔼[X^{2}] \lt \infty$ (`MeasureTheory.MemLp X 2 P` and `ProbabilityTheory.variance_eq_sub` in Mathlib, which by Theorem 2.11 implies $𝔼\vert X\vert \lt \infty$ so $\mu := 𝔼[X] \in ℝ$ is finite; if $𝔼\vert X\vert \lt \infty$ and $𝔼[X^{2}] = \infty$, the identity also holds in $[0, \infty]$ as $+\infty = +\infty - \mu^{2}$, whereas if $𝔼[X] = \pm\infty$ as for Pareto with $\alpha = 1$, $𝔼[X^{2}] - (𝔼[X])^{2} = \infty - \infty$ is undefined). Under $𝔼[X^{2}] \lt \infty$, each term $X^{2}$, $-2\mu X$, and $\mu^{2}$ is integrable, justifying finite-sum linearity of expectation (`MeasureTheory.integral_add` in Mathlib; Bass (2024, Theorem 7.4)) in line 2 of the displayed proof.

**Note.** The expansion immediately after the statement ends with the explanation of the third and fourth equalities. Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 710-710; proof lines 712-729; manuscript p. 40.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L71-L77)

---

### Theorem 2.7

**Depends on:** Definition 2.15, Theorem 2.5

**Regime.** Random variable X under an affine transformation, no moment condition stated.

**Delivers.** Variance of the affine transformation as a multiple of the original variance.

**Statement.**
**Theorem 2.7** $\mathop{\mathrm{var}}\nolimits[a+b X]=b^{2} \mathop{\mathrm{var}}\nolimits[X]$.

**Proof.**
To see this notice that by linearity

$$
    𝔼[a+b X]=a+b 𝔼[X] .
$$

Thus

$$
    \begin{aligned}
    (a+b X)-𝔼[a+b X] & =a+b X-(a+b 𝔼[X]) \cr
    & =b(X-𝔼[X]) .
    \end{aligned}
$$

Hence

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[a+b X] & =𝔼\left[((a+b X)-𝔼[a+b X])^{2}\right] \cr
    & =𝔼\left[(b(X-𝔼[X]))^{2}\right] \cr
    & =b^{2} 𝔼\left[(X-𝔼[X])^{2}\right] \cr
    & =b^{2} \mathop{\mathrm{var}}\nolimits[X] .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assumes $𝔼[X^{2}] \lt \infty$ (or $𝔼\vert X\vert \lt \infty$ in $[0, \infty]$ with $0\cdot\infty := 0$; when $b = 0$, $a + 0\cdot X = a$ is degenerate so $\mathop{\mathrm{var}}\nolimits[a + 0\cdot X] = 0 = 0^{2}\mathop{\mathrm{var}}\nolimits[X]$ directly even if $𝔼[X]$ is undefined, whereas the first line of the printed proof invokes $𝔼[a + b X] = a + b𝔼[X]$ and thus requires $𝔼\vert X\vert \lt \infty$; compare `ProbabilityTheory.variance_add_const` and `ProbabilityTheory.variance_const_mul` in Mathlib). Taking principal square roots also yields $\mathop{\mathrm{sd}}\nolimits[a + bX] = \sqrt{b^{2}\mathop{\mathrm{var}}\nolimits[X]} = \vert b\vert\mathop{\mathrm{sd}}\nolimits[X]$.

**Note.** The argument follows the statement and continues onto the next page through the variance calculation. The following paragraph gives invariance of variance to additive shifts as an implication. Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 731-731; proof lines 733-757; manuscript p. 40.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L79-L84)

---

### Definition 2.18

**Depends on:** Definition 2.13

**Statement.**
**Definition 2.18** The $m^{t h}$ **moment** of $X$ is $\mu _ {m}^{\prime}=𝔼\left[X^{m}\right]$.

**Note (addendum).** Mathematical completion: For general real-valued $X$ taking negative values, $X^{m}$ is real-valued for integer orders $m \in ℕ$ (with $\mu' _ {0} = 1$), and $\mu' _ {m} \in ℝ$ is finite iff $𝔼\vert X\vert^{m} \lt \infty$ (`Definition (2.26 finite absolute moment)`); for even integers $m \ge 2$, $X^{m} \ge 0$ so $\mu' _ {m} \in [0, \infty]$ is always defined, whereas for odd integers $m$ with $𝔼\vert X\vert^{m} = \infty$, $\mu' _ {m}$ may be $\pm\infty$ or undefined (Definition 2.23). When $ℙ[X \ge 0] = 1$ (respectively $ℙ[X \gt 0] = 1$), $X^{m}$ is defined for arbitrary real $m \gt 0$ (respectively $m \in ℝ$).

**Note.** Section 2.17 Moments. Source passage: Ch_02/Ch_02.md, lines 822-822; manuscript p. 42.

---

### Definition 2.19

**Depends on:** Definition 2.14, Definition 2.13

**Statement.**
**Definition 2.19** For $m\gt1$ the $m^{t h}$ **central moment** of $X$ is $\mu _ {m}=𝔼\left[(X-𝔼[X])^{m}\right]$.

**Note (addendum).** Mathematical completion: For a general non-degenerate real-valued random variable $X$, $X - 𝔼[X]$ takes strictly negative values with positive probability (since $X - 𝔼[X] \ge 0$ $ℙ$-a.s. with $𝔼[X - 𝔼[X]] = 0$ would force $X = 𝔼[X]$ $ℙ$-a.s. by Bass (2024, Proposition 8.1)), so $\text{'}m \gt 1$' must be restricted to *integers* $m \in \lbrace2, 3, \ldots\rbrace$ in order for $(X - 𝔼[X])^{m}$ to be real-valued! In addition, $\mu _ {m}$ requires $𝔼\vert X\vert \lt \infty$ (so $\mu _ {1} := 𝔼[X] \in ℝ$ exists) and is finite iff $𝔼\vert X\vert^{m} \lt \infty$ (by Theorem 2.14, $\vert X - \mu _ {1}\vert^{m} \le 2^{m-1}(\vert X\vert^{m} + \vert\mu _ {1}\vert^{m})$ and $\vert X\vert^{m} \le 2^{m-1}(\vert X - \mu _ {1}\vert^{m} + \vert\mu _ {1}\vert^{m}){}$), in which case Theorem 1.11 gives $\mu _ {m} = \sum _ {k=0}^{m}\binom{m}{k}(-\mu _ {1})^{m-k}\mu' _ {k}$ (in particular $\mu _ {3} = \mu' _ {3} - 3\mu' _ {2}\mu _ {1} + 2\mu _ {1}^{3}$ and $\mu _ {4} = \mu' _ {4} - 4\mu' _ {3}\mu _ {1} + 6\mu' _ {2}\mu _ {1}^{2} - 3\mu _ {1}^{4}$).

**Note.** Section 2.17 Moments. Source passage: Ch_02/Ch_02.md, lines 824-824; manuscript p. 42.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Definition (2.17 first central moment convention)

**Depends on:** Definition 2.14

**Statement.**
For ease of reference we define the first central moment as $\mu _ {1}=𝔼[X]$.

**Note (addendum).** Mathematical completion: Caution for formalization: the literal $m = 1$ central moment $𝔼[(X - 𝔼[X])^{1}]$ equals ${0}$ whenever $𝔼\vert X\vert \lt \infty$, whereas Hansen's notation sets $\mu _ {1} := 𝔼[X] = \mu' _ {1}$ (the *uncentered* mean) so that `Result (2.24 cumulants and central moments)` can write $\kappa _ {1} = \mu _ {1}$ uniformly alongside $\kappa _ {2} = \mu _ {2}$ and $\kappa _ {3} = \mu _ {3}$; this convention is also why Definition 2.19 and Theorem 2.8 restrict to $m \gt 1$ (since $\mu _ {1}(a + X) = a + \mu _ {1}(X) \ne \mu _ {1}(X)$ for $a \ne 0$).

**Note.** Section 2.17 Moments. Source passage: Ch_02/Ch_02.md, lines 828-828; manuscript p. 42.

---

### Theorem 2.8

**Depends on:** Definition 2.19

**Regime.** Random variable X and order m greater than one, no further moment condition stated.

**Delivers.** Invariance of central moments under additive shifts.

**Statement.**
**Theorem 2.8** For $m\gt1$ the central moments are invariant to additive shifts, that is $\mu _ {m}(a+X)=\mu _ {m}(X)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of shift invariance of central moments and hypotheses): Assume $m \in \lbrace2, 3, \ldots\rbrace$ is an integer, $a \in ℝ$, and $𝔼\vert X\vert^{m} \lt \infty$ (or for even integer $m \ge 2$, $𝔼\vert X\vert \lt \infty$ with equality in $[0, \infty]$). Proof: Since $m \ge 2$ and $𝔼\vert X\vert^{m} \lt \infty$, Lyapunov's inequality (Theorem 2.11 with $1 \lt m$) gives $𝔼\vert X\vert \le (𝔼\vert X\vert^{m})^{1/m} \lt \infty$. By linearity of expectation (Theorem 2.5 / Lebesgue integral linearity in Bass (2024, Theorem 7.4)), $𝔼[a + X] = a + 𝔼[X] \in ℝ$. Subtracting gives the pointwise identity $(a + X) - 𝔼[a + X] = (a + X) - (a + 𝔼[X]) = X - 𝔼[X]$ on $S$, so $((a + X) - 𝔼[a + X])^{m} = (X - 𝔼[X])^{m}$, where $𝔼\vert X - 𝔼[X]\vert^{m} \le 2^{m-1}(𝔼\vert X\vert^{m} + \vert 𝔼[X]\vert^{m}) \lt \infty$ by Theorem 2.14. Taking expectations yields $\mu _ {m}(a + X) = 𝔼[((a + X) - 𝔼[a + X])^{m}] = 𝔼[(X - 𝔼[X])^{m}] = \mu _ {m}(X)$.

**Note.** Section 2.17 Moments. Source passage: Ch_02/Ch_02.md, lines 830-830; manuscript p. 42.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L88-L98)

---

### Definition 2.20

**Depends on:** none

**Statement.**
**Definition 2.20** The function $g(x)$ is **convex** if for any $\lambda \in[0,1]$ and all $x$ and $y$

$$
    g(\lambda x+(1-\lambda) y) \leq \lambda g(x)+(1-\lambda) g(y) .
$$

The function is **concave** if

$$
    \lambda g(x)+(1-\lambda) g(y) \leq g(\lambda x+(1-\lambda) y) .
$$

**Note (addendum).** Mathematical completion: Implicitly, the domain of $g$ must be a convex subset—an interval $I \subset ℝ$, not necessarily all of $ℝ$, as in $\log x$ on $(0, \infty)$ and $x^{1/2}$ on $[0, \infty)$ in `Example (2.18 convexity and concavity)`—so that $\lambda x + (1 - \lambda)y \in I$ for all $x, y \in I$ and $\lambda \in [0, 1]$ (`ConvexOn ℝ I g` and `ConcaveOn ℝ I g` in Mathlib; see Davidson (1994, Lemma 9.13)). Moreover, every convex or concave function $g : I \to ℝ$ on an interval $I$ has finite non-decreasing left and right derivatives and is Lipschitz on compact subintervals of the interior $\mathop{\mathrm{int}}\nolimits(I)$ (hence continuous on $\mathop{\mathrm{int}}\nolimits(I){}$); since $I \setminus \mathop{\mathrm{int}}\nolimits(I)$ contains at most two endpoints, $g$ is automatically Borel measurable on $I$.

**Note.** Section 2.18 Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 836-846; manuscript p. 42.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Theorem 2.9

**Depends on:** Definition 2.20, Theorem 2.5

**Regime.** Any random variable X with a convex or concave function g, no moment condition stated.

**Delivers.** Jensen’s inequality in the convex and concave directions.

**Statement.**
**Theorem 2.9** **Jensen's Inequality**. For any random variable $X$, if $g(x)$ is a convex function then

$$
    g(𝔼[X]) \leq 𝔼[g(X)] .
$$

If $g(x)$ is a concave function then

$$
    𝔼[g(X)] \leq g(𝔼[X]) .
$$

**Proof.**
We focus on the convex case. Let $a+b x$ be the tangent line to $g(x)$ at $x=𝔼[X]$. Since $g(x)$ is convex, $g(x) \geq a+b x$. Evaluated at $x=X$ and taking expectations we find

$$
    𝔼[g(X)] \geq a+b 𝔼[X]=g(𝔼[X])
$$

as claimed.

**Note (addendum).** Mathematical completion (valid proof via subgradients and strict Jensen equality characterization): (1) *Exact hypotheses*: Let $I \subset ℝ$ be an interval, assume $ℙ[X \in I] = 1$ and $𝔼\vert X\vert \lt \infty$ (which implies $\mu := 𝔼[X] \in I$: clearly $\mu \in \overline{I}$, and if $\mu$ equaled an endpoint $e \notin I$ then $X - e$ would have constant sign on $I$ with $𝔼[X - e] = 0$, forcing $ℙ[X = e] = 1$ by Bass (2024, Proposition 8.1), contradicting $ℙ[X \in I] = 1$). Under Definition 2.23, for convex $g : I \to ℝ$ with $\mu \in \mathop{\mathrm{int}}\nolimits(I)$, a supporting affine lower bound ensures $(g(X))^{-}$ is integrable so $𝔼[g(X)] \in (-\infty, \infty]$ is always well-defined (whereas Mathlib's real-valued `ConvexOn.map_integral_le` additionally assumes $𝔼\vert g(X)\vert \lt \infty$; compare Bass (2024, Proposition 21.6), Davidson (1994, Theorem 9.12), and companion `hansen_2022_econometrics :: Result (Jensen's Inequality B.27)`). (2) *Valid proof of the convex case without differentiability*: The printed proof assumes $g$ has a tangent line at $\mu$, which fails when $g$ is non-differentiable at $\mu$ (e.g., $g(x) = \vert x\vert$ at $\mu = 0$, used in Theorem 2.10!) or when $\mu \in I \setminus \mathop{\mathrm{int}}\nolimits(I)$ is a boundary point where $g' _ {+}(\mu) = -\infty$ (e.g., $g(x) = -x^{1/2}$ on $[0, \infty)$ at $\mu = 0$). If $\mu \in I \setminus \mathop{\mathrm{int}}\nolimits(I)$, $X - \mu$ cannot change sign on $I$, so $𝔼[X - \mu] = 0$ forces $ℙ[X = \mu] = 1$ (`Result (2.16 variance and degeneracy)`) and $g(𝔼[X]) = g(\mu) = 𝔼[g(X)]$ trivially. If $\mu \in \mathop{\mathrm{int}}\nolimits(I)$ (Davidson (1994, Lemma 9.13)), for any $u \lt \mu \lt v$ in $I$, applying Definition 2.20 with $\lambda = (v - \mu)/(v - u) \in (0, 1)$ gives $g(\mu) \le \frac{v-\mu}{v-u}g(u) + \frac{\mu-u}{v-u}g(v)$, which rearranges to $\frac{g(\mu) - g(u)}{\mu - u} \le \frac{g(v) - g(\mu)}{v - \mu}$. Hence $g' _ {-}(\mu) := \sup _ {u \in I, u \lt \mu}\frac{g(\mu)-g(u)}{\mu-u} \le \inf _ {v \in I, v \gt \mu}\frac{g(v)-g(\mu)}{v-\mu} =: g' _ {+}(\mu)$ are finite real numbers; picking any subgradient $b \in [g' _ {-}(\mu), g' _ {+}(\mu)]$ and setting $a := g(\mu) - b\mu$ yields $D(x) := g(x) - (a + bx) = g(x) - g(\mu) - b(x - \mu) \ge 0$ for *all* $x \in I$. Since $ℙ[X \in I] = 1$ and $𝔼\vert a + bX\vert \lt \infty$, monotonicity and linearity of expectation give $𝔼[g(X)] \ge 𝔼[a + bX] = a + b\mu = g(𝔼[X])$. (3) *Concave case and strict equality characterization*: If $g$ is concave on $I$, $-g$ is convex on $I$, so $(-g)(𝔼[X]) \le 𝔼[-g(X)]$ gives $𝔼[g(X)] \le g(𝔼[X])$ in $[-\infty, \infty)$. When $𝔼\vert g(X)\vert \lt \infty$ and $\mu \in \mathop{\mathrm{int}}\nolimits(I)$, $𝔼[g(X)] - g(\mu) = 𝔼[D(X)]$ with $D(X) \ge 0$ $ℙ$-a.s., so by Bass (2024, Proposition 8.1) equality $𝔼[g(X)] = g(𝔼[X])$ holds if and only if $D(X) = 0$ $ℙ$-a.s., i.e., $X$ lies $ℙ$-a.s. in the interval (not necessarily closed: an endpoint of $I$ at which $g$ jumps up is excluded) $L _ {\mu} := \lbrace x \in I : g(x) = g(\mu) + b(x - \mu)\rbrace$ on which $g$ is affine. In particular, if $g$ is *strictly* convex on a neighborhood of $\mu$ (or strictly convex on $I$), the chord inequality is strict so $L _ {\mu} = \lbrace\mu\rbrace$ and $D(x) \gt 0$ for all $x \in I \setminus \lbrace\mu\rbrace$, proving $𝔼[g(X)] = g(𝔼[X])$ holds *if and only if* $ℙ[X = \mu] = 1$ ($X$ is degenerate, Definition 2.16).

**Note.** Section 2.18 Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 852-862; proof lines 864-870; manuscript p. 42.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L125-L132). Also: [`theorem_2_9_convex`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L102-L110), [`theorem_2_9_concave`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L112-L123)

---

### Theorem 2.10

**Depends on:** Theorem 2.9

**Regime.** Any random variable X, no moment condition stated.

**Delivers.** Upper bound on the absolute value of an expectation.

**Statement.**
**Theorem 2.10** **Expectation Inequality**. For any random variable $X$

$$
    \vert 𝔼[X]\vert \leq 𝔼\vert X\vert .
$$

**Proof.**
The function $g(x)=\vert x\vert$ is convex. An application of Jensen's inequality with $g(x)$ yields the result.

**Note (addendum).** Mathematical completion: Requires $𝔼\vert X\vert \lt \infty$ so that $𝔼[X] \in ℝ$ is defined (`MeasureTheory.norm_integral_le_integral_norm` in Mathlib, Davidson (1994, Theorem 11.3) for real or complex $X$, and companion `hansen_2022_econometrics :: Result (Expectation Inequality B.30)`; if $𝔼[X]$ is undefined as in Cauchy, $\vert 𝔼[X]\vert$ is meaningless, while if $𝔼[X] = \pm\infty$ in Definition 2.23 then $\vert 𝔼[X]\vert = 𝔼\vert X\vert = +\infty$). Note also that $g(x) = \vert x\vert$ is not differentiable at $x = 0$, so when $𝔼[X] = 0$ the proof relies on the subgradient version of Theorem 2.9 (any $b \in [-1, 1]$ satisfies $\vert x\vert \ge bx$), or directly on integrating $-\vert X\vert \le X \le \vert X\vert$ to get $-𝔼\vert X\vert \le 𝔼[X] \le 𝔼\vert X\vert$ (with equality $\vert 𝔼[X]\vert = 𝔼\vert X\vert$ iff either $ℙ[X \ge 0] = 1$ or $ℙ[X \le 0] = 1$).

**Note.** Section 2.19 Applications of Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 888-892; proof lines 894-894; manuscript p. 43.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L134-L138)

---

### Theorem 2.11

**Depends on:** Theorem 2.9

**Regime.** Any random variable X and positive orders r and p with r at most p, no moment condition stated.

**Delivers.** Monotonicity of absolute moment norms in the moment order.

**Statement.**
**Theorem 2.11** **Lyapunov's Inequality**. For any random variable $X$ and any $0\lt r \leq p$

$$
    \left(𝔼\vert X\vert^{r}\right)^{1 / r} \leq\left(𝔼\vert X\vert^{p}\right)^{1 / p} .
$$

**Proof.**
The function $g(x)=x^{p / r}$ is convex for $x\gt0$ since $p \geq r$. Let $Y=\vert X\vert^{r}$. By Jensen's inequality

$$
    g(𝔼[Y]) \leq 𝔼[g(Y)]
$$

or

$$
    \left(𝔼\vert X\vert^{r}\right)^{p / r} \leq 𝔼\vert X\vert^{p} .
$$

Raising both sides to the power ${1} / p$ completes the proof.

**Note (addendum).** Mathematical completion (complete Jensen and Hölder proofs, $L^{p}$ norm ordering for $1 \le r \le s$, and equality condition): (1) *Completing the Jensen proof for* $0 \lt r \le p \lt \infty$: Since $Y = \vert X\vert^{r}$ takes values in $[0, \infty)$ (including ${0}$ whenever $ℙ[X = 0] \gt 0$), extend $g(u) = u^{p/r}$ continuously to $[0, \infty)$ by $g(0) = 0$; since $p/r \ge 1$, $g$ is convex on the entire closed half-line $[0, \infty)$ (strictly convex when $r \lt p$). If $𝔼\vert X\vert^{p} = \infty$, the inequality holds trivially in $[0, \infty]$; if $𝔼\vert X\vert^{p} \lt \infty$, one must *first* verify $𝔼[Y] = 𝔼\vert X\vert^{r} \lt \infty$ before applying Theorem 2.9 to $Y$, which follows without circularity from the pointwise bound $u^{r} \le 1 + u^{p}$ for all $u \ge 0$ ($u^{r} \le 1$ on $[0, 1]$ and $u^{r} \le u^{p}$ on $(1, \infty){}$), giving $𝔼\vert X\vert^{r} \le 1 + 𝔼\vert X\vert^{p} \lt \infty$; applying Theorem 2.9 to $g(Y) = \vert X\vert^{p}$ then gives $(𝔼\vert X\vert^{r})^{p/r} \le 𝔼\vert X\vert^{p}$, and raising to $1/p \gt 0$ yields $\Vert X\Vert _ {r} := (𝔼\vert X\vert^{r})^{1/r} \le (𝔼\vert X\vert^{p})^{1/p} =: \Vert X\Vert _ {p}$ (with equality for $0 \lt r \lt p$ and $\Vert X\Vert _ {p} \lt \infty$ iff $\vert X\vert$ is degenerate $ℙ$-a.s.; see Davidson (1994, Theorem 9.23) and companion `hansen_2022_econometrics :: Result (Lyapunov's Inequality B.35)`). (2) *Hölder derivation and* $L^{p}(ℙ)$ *norm hierarchy for* $1 \le r \le s \lt \infty$: Equivalently, for $0 \lt r \lt s \lt \infty$, applying Hölder's inequality (Theorem 4.15; Bass (2024, Proposition 15.1), Davidson (1994, Theorem 9.21), and `hansen_2022_econometrics :: Result (Hölder's Inequality B.31)`) to $\vert X\vert^{r} \cdot 1$ with conjugate exponents $q _ {1} = s/r \gt 1$ and $q _ {2} = s/(s - r) \gt 1$ gives $𝔼\vert X\vert^{r} \le (𝔼[(\vert X\vert^{r})^{s/r}])^{r/s}(𝔼[1^{q _ {2}}])^{1/q _ {2}} = (𝔼\vert X\vert^{s})^{r/s}$, so $\Vert X\Vert _ {r} \le \Vert X\Vert _ {s}$ (`MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le` and `MeasureTheory.MemLp.mono_exponent` in Mathlib; the case $r = 1, s = 2$ is Cauchy–Schwarz in `hansen_2022_econometrics :: Result (Cauchy-Schwarz Inequality B.32)`). For $1 \le r \le s \lt \infty$, Minkowski's inequality (Theorem 4.16; Bass (2024, Proposition 15.3), Davidson (1994, Theorem 9.27), and `hansen_2022_econometrics :: Result (Minkowski's Inequality B.34)`) makes $\Vert\cdot\Vert _ {p}$ a genuine seminorm on $L^{p}(ℙ)$, so Lyapunov's inequality establishes the contractive Banach-space inclusion $L^{s}(ℙ) \hookrightarrow L^{r}(ℙ) \hookrightarrow L^{1}(ℙ)$.

**Note.** Section 2.19 Applications of Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 896-900; proof lines 902-914; manuscript p. 43.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L140-L146). Also: [`theorem_2_11_lintegral`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L148-L155)

---

### Theorem 2.12

**Depends on:** Definition 2.20, Definition 2.3, Definition 2.5, Theorem 2.9

**Regime.** Deterministic real inputs and nonnegative weights summing to one, with a convex real function.

**Delivers.** Jensen’s inequality for finite weighted sums.

**Statement.**
**Theorem 2.12** **Discrete Jensen's Inequality**. If $g(x): ℝ \rightarrow ℝ$ is convex, then for any non-negative weights $a _ {j}$ such that $\sum _ {j=1}^{m} a _ {j}=1$ and any real numbers $x _ {j}$

$$
    g\left(\sum _ {j=1}^{m} a _ {j} x _ {j}\right) \leq \sum _ {j=1}^{m} a _ {j} g\left(x _ {j}\right) . \qquad (2.2)
$$

**Proof.**
Let $X$ be a discrete random variable with distribution $ℙ\left[X=x _ {j}\right]=a _ {j}$. Jensen's inequality implies (2.2).

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ (implicit in $\sum _ {j=1}^{m}a _ {j} = 1$; `ConvexOn.map_sum_le` in Mathlib and companion `hansen_2022_econometrics :: Result (Jensen's Inequality B.2)`). In the proof, writing $\text{'}ℙ[X = x _ {j}] = a _ {j}$' literally requires the numbers $x _ {1}, \ldots, x _ {m}$ to be distinct (and $a _ {j} \gt 0$ for support points in Definition 2.3): if $x _ {1} = x _ {2}$ with $a _ {1} \ne a _ {2}$, no random variable satisfies $ℙ[X = x _ {1}] = a _ {1}$ and $ℙ[X = x _ {2}] = a _ {2}$. To handle repeated $x _ {j}$ and zero weights $a _ {j} = 0$ cleanly, let $J$ take values in the index set $\lbrace1, \ldots, m\rbrace$ with $ℙ[J = j] = a _ {j}$ and define $X := x _ {J}$; then Definition 2.6 gives $𝔼[X] = \sum _ {j=1}^{m}a _ {j}x _ {j}$ and $𝔼[g(X)] = \sum _ {j=1}^{m}a _ {j}g(x _ {j})$, and Theorem 2.9 yields (2.2) (also valid when $g : I \to ℝ$ is convex on an interval $I \subset ℝ$ containing $\lbrace x _ {1}, \ldots, x _ {m}\rbrace$).

**Note.** Section 2.19 Applications of Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 916-920; proof lines 922-922; manuscript p. 44.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L157-L162)

---

### Theorem 2.13

**Depends on:** Theorem 2.12

**Regime.** Deterministic nonnegative real inputs and nonnegative real weights summing to one.

**Delivers.** Weighted geometric mean bounded above by weighted arithmetic mean.

**Statement.**
**Theorem 2.13** **Geometric Mean Inequality**. For any non-negative real weights $a _ {j}$ such that $\sum _ {j=1}^{m} a _ {j}=1$, and any non-negative real numbers $x _ {j}$

$$
    x _ {1}^{a _ {1}} x _ {2}^{a _ {2}} \cdots x _ {m}^{a _ {m}} \leq \sum _ {j=1}^{m} a _ {j} x _ {j} . \qquad (2.3)
$$

**Proof.**
Since the logarithm is strictly concave, by the discrete Jensen inequality

$$
    \log \left(x _ {1}^{a _ {1}} \mkern0mu x _ {2}^{a _ {2}} \cdots x _ {m}^{a _ {m}}\right)=\sum _ {j=1}^{m} a _ {j} \log x _ {j} \leq \log \left(\sum _ {j=1}^{m} a _ {j} x _ {j}\right) .
$$

Applying the exponential yields (2.3).

**Note (addendum).** Mathematical completion: Because the statement allows $a _ {j} = 0$ and $x _ {j} = 0$ simultaneously, the left-hand side of (2.3) requires the convention $0^{0} := 1$ (`Real.geom_mean_le_arith_mean_weighted` in Mathlib; see Magnus and Neudecker (2019, Theorem 11.3), companion `hansen_2022_econometrics :: Result (Geometric Mean Inequality B.4)`, and `hansen_2022_econometrics :: Definition (2.4 geometric means)`), and the logarithm proof cannot be applied directly when any $x _ {j} = 0$ since ${\log 0}$ is undefined. To complete the proof for all $a _ {j} \ge 0$ ($\sum _ {j=1}^{m}a _ {j} = 1$) and $x _ {j} \ge 0$: let $I _ {+} := \lbrace j \in \lbrace1, \ldots, m\rbrace : a _ {j} \gt 0\rbrace \ne \varnothing$; indices outside $I _ {+}$ contribute factor $x _ {j}^{0} = 1$ on the left and $0\cdot x _ {j} = 0$ on the right. If $x _ {j} = 0$ for some $j \in I _ {+}$, then $x _ {j}^{a _ {j}} = 0$ makes the left-hand side $0 \le \sum _ {k=1}^{m}a _ {k}x _ {k}$, holding trivially. Otherwise $x _ {j} \gt 0$ for all $j \in I _ {+}$; applying Theorem 2.12 on the open interval $(0, \infty)$ to the strictly convex function $g(u) = -\log u$ with weights $\lbrace a _ {j}\rbrace _ {j \in I _ {+}}$ gives $-\log(\sum _ {j \in I _ {+}}a _ {j}x _ {j}) \le -\sum _ {j \in I _ {+}}a _ {j}\log x _ {j}$, and negating and exponentiating yields (2.3) (with equality when $x _ {j} \gt 0$ for all $j \in I _ {+}$ iff all $x _ {j}$ for $j \in I _ {+}$ are equal).

**Note.** Section 2.19 Applications of Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 924-928; proof lines 930-936; manuscript p. 44.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L164-L169)

---

### Theorem 2.14

**Depends on:** Theorem 2.12

**Regime.** Deterministic real summands and exponent r greater than zero, split at one.

**Delivers.** Upper bounds on a power of an absolute sum, including the two-term bound.

**Statement.**
**Theorem 2.14** **Loève's** $c _ {r}$ **Inequality**. For any real numbers $x _ {j}$, if $0\lt r \leq 1$

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} \qquad (2.4)
$$

and if $r \geq 1$

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq m^{r-1} \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} . \qquad (2.5)
$$

For the important special case $m=2$ we can combine these two inequalities as

$$
    \vert a+b\vert^{r} \leq C _ {r}\left(\vert a\vert^{r}+\vert b\vert^{r}\right) \qquad (2.6)
$$

where $C _ {r}=\max \left[1,2^{r-1}\right]$.

**Referenced equations:**

$$
    g\left(\sum _ {j=1}^{m} a _ {j} x _ {j}\right) \leq \sum _ {j=1}^{m} a _ {j} g\left(x _ {j}\right) . \qquad (2.2)
$$

**Proof.**
For $r \geq 1$ this is a rewriting of Jensen's inequality (2.2) with $g(u)=u^{r}$ and $a _ {j}=1 / m$. For $r\lt1$, define $b _ {j}=\left\vert x _ {j}\right\vert /\left(\sum _ {j=1}^{m}\left\vert x _ {j}\right\vert\right)$. The facts that $0 \leq b _ {j} \leq 1$ and $r\lt1$ imply $b _ {j} \leq b _ {j}^{r}$ and thus

$$
    1=\sum _ {j=1}^{m} b _ {j} \leq \sum _ {j=1}^{m} b _ {j}^{r} .
$$

This implies

$$
    \left(\sum _ {j=1}^{m} x _ {j}\right)^{r} \leq\left(\sum _ {j=1}^{m}\left\vert x _ {j}\right\vert\right)^{r} \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} .
$$

**Note (printed slip).** In the last display of the proof the first term is printed (Σ x_j)^r, a power of the signed sum. Read &#124;Σ x_j&#124;^r, the left side of (2.4).

**Note (addendum).** For r ≥ 1 the proof applies Jensen's inequality (2.2) with g(u) = u^r. For real numbers of either sign that choice does not give (2.5): u^r is not convex on the real line when r is an odd integer above 1, and it is undefined at negative u when r is fractional. Inequality (2.5) follows from (2.2) with the convex function g(u) = &#124;u&#124;^r and a_j = 1/m.

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ (see Bass (2024, Lemma 15.2) for $m = 2$, Davidson (1994, Theorem 9.28) for the expectation version $𝔼\vert\sum _ {j=1}^{m}X _ {j}\vert^{r} \le c _ {r}\sum _ {j=1}^{m}𝔼\vert X _ {j}\vert^{r}$, and companion `hansen_2022_econometrics :: Result (Loève's cr Inequality B.5)`). Complementing the existing addendum on $r \ge 1$, the proof for $0 \lt r \le 1$ also omits two steps: (1) At $r = 1$, (2.4) is the finite triangle inequality $\vert\sum _ {j=1}^{m}x _ {j}\vert \le \sum _ {j=1}^{m}\vert x _ {j}\vert$ (`hansen_2022_econometrics :: Result (Triangle Inequality B.1)`, proved by induction from $\vert a + b\vert \le \vert a\vert + \vert b\vert$), which together with monotonicity of $u \mapsto u^{r}$ on $[0, \infty)$ justifies the first inequality $\vert\sum _ {j=1}^{m}x _ {j}\vert^{r} \le (\sum _ {j=1}^{m}\vert x _ {j}\vert)^{r}$ in the final display. (2) Forming $b _ {j} = \vert x _ {j}\vert/(\sum _ {k=1}^{m}\vert x _ {k}\vert)$ divides by zero when $x _ {1} = \cdots = x _ {m} = 0$; handle $S := \sum _ {k=1}^{m}\vert x _ {k}\vert = 0$ separately first (both sides of (2.4) equal ${0}$), and for $S \gt 0$ multiply $1 \le \sum _ {j=1}^{m}b _ {j}^{r}$ by $S^{r} \gt 0$ to obtain $S^{r} \le \sum _ {j=1}^{m}\vert x _ {j}\vert^{r}$.

**Note.** Section 2.19 Applications of Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 938-956; proof lines 958-970; manuscript p. 44.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L199-L204). Also: [`theorem_2_14_le_one`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L171-L186), [`theorem_2_14_one_le`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L188-L197), [`theorem_2_14_two`](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L206-L222)

---

### Theorem 2.15

**Depends on:** Theorem 2.14

**Regime.** Deterministic real inputs and exponents satisfying 0 < t ≤ s.

**Delivers.** Monotonicity of finite sums of absolute powers raised to their reciprocal powers.

**Statement.**
**Theorem 2.15** **Norm Monotonicity**. If $0\lt t \leq s$, for any real numbers $x _ {j}$

$$
    \left\vert\sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{s}\right\vert^{1 / s} \leq\left\vert\sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{t}\right\vert^{1 / t} . \qquad (2.7)
$$

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} \qquad (2.4)
$$

**Proof.**
Set $y _ {j}=\left\vert x _ {j}\right\vert^{s}$ and $r=t / s \leq 1$. The $c _ {r}$ inequality (2.4) implies $\left\vert\sum _ {j=1}^{m} y _ {j}\right\vert^{r} \leq \sum _ {j=1}^{m}\left\vert y _ {j}\right\vert^{r}$ or

$$
    \left\vert\sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{s}\right\vert^{t / s} \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{t} .
$$

Raising both sides to the power ${1} / t$ yields (2.7).

**Note (addendum).** Mathematical completion: Applying Theorem 2.14 (with $0 \lt r := t/s \le 1$ and $c _ {r} = 1$) to $y _ {j} := \vert x _ {j}\vert^{s} \ge 0$ gives $(\sum _ {j=1}^{m}\vert x _ {j}\vert^{s})^{t/s} \le \sum _ {j=1}^{m}\vert x _ {j}\vert^{t}$, and raising both nonnegative sides to $1/t \gt 0$ yields (2.7) for all $0 \lt t \le s$ and $m \ge 1$ without dividing by $\sum _ {j=1}^{m}\vert x _ {j}\vert^{s}$ (companion `hansen_2022_econometrics :: Result (Norm Monotonicity B.8)`). Note on terminology: $\Vert x\Vert _ {p} := (\sum _ {j=1}^{m}\vert x _ {j}\vert^{p})^{1/p}$ (written with redundant outer absolute-value bars around a nonnegative sum in (2.7)) is a genuine norm on $ℝ^{m}$ only for $p \ge 1$ (`hansen_2022_econometrics :: Result (Minkowski's Inequality B.13)`), whereas for $0 \lt p \lt 1$ it is only a *quasi-norm* violating the triangle inequality (e.g., for $m = 2$ and $p = 1/2$, $\Vert(1, 0) + (0, 1)\Vert _ {1/2} = 4 \gt 2 = \Vert(1, 0)\Vert _ {1/2} + \Vert(0, 1)\Vert _ {1/2}$).

**Note.** Section 2.19 Applications of Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 972-976; proof lines 978-984; manuscript p. 45.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L224-L245)

---

### Definition (2.20 symmetric distribution)

**Depends on:** Definition 2.7, Definition 2.9

**Statement.**
We say that a distribution of a random variable is **symmetric** about 0 if the distribution function satisfies

$$
    F(x)=1-F(-x) .
$$

If $X$ has a density $f(x), X$ is symmetric about 0 if

$$
    f(x)=f(-x) .
$$

**Note (addendum).** The criterion F(x) = 1 − F(−x) holds at every x only for a distribution with no point masses. A symmetric distribution with atoms fails it at the atoms: for X = 1 or −1 with probability 1/2 each, F(1) = 1 while 1 − F(−1) = 1/2. For a general distribution, symmetry about 0 means that X and −X have the same distribution, that is F(x) = 1 − F(−x) + P[X = −x] for every x.

**Note (addendum).** Mathematical completion: Complementing the existing addendum on CDF symmetry ($F(x) = 1 - F(-x) + ℙ[X = -x] = 1 - F((-x)-)$ for all $x \in ℝ$, i.e., $-X \stackrel{d}{=} X$), for an absolutely continuous random variable $X$ with density $f$, symmetry of the distribution about ${0}$ is equivalent to $f(x) = f(-x)$ for *Lebesgue-almost every* $x \in ℝ$: changing $f$ on a Lebesgue-null set—such as a single point $x _ {0} \ne 0$—breaks pointwise $f(x) = f(-x)$ without changing $ℙ _ {X}$, while if $f(x) = f(-x)$ $\lambda$-a.e. then $F _ {-X}(x) = ℙ[X \ge -x] = \int _ {-x}^{\infty}f(u)\thinspace du = \int _ {-\infty}^{x}f(-t)\thinspace dt = \int _ {-\infty}^{x}f(t)\thinspace dt = F _ {X}(x)$ for all $x \in ℝ$ (and conversely $F _ {-X} = F _ {X}$ implies $\int _ {-\infty}^{x}(f(-t) - f(t))\thinspace dt = 0$ for all $x$, whence $f(-x) = f(x)$ $\lambda$-a.e. by Bass (2024, Corollary 8.3)).

**Note.** Section 2.20 Symmetric Distributions. Source passage: Ch_02/Ch_02.md, lines 988-998; manuscript p. 45.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Result (2.20 odd moments under symmetry)

**Depends on:** Definition (2.20 symmetric distribution), Definition 2.18, Definition 2.12

**Regime.** Distribution symmetric about zero with a finite odd moment.

**Delivers.** The odd moment equals zero.

**Statement.**
If a distribution is symmetric about zero then all finite odd moments are zero (if the moment is finite).

**Proof.**
To see this let $m$ be odd. Then

$$
    𝔼\left[X^{m}\right]=\int _ {-\infty}^{\infty} x^{m} f(x) d x=\int _ {0}^{\infty} x^{m} f(x) d x+\int _ {-\infty}^{0} x^{m} f(x) d x .
$$

For the integral from $-\infty$ to 0 make the change-of-variables $x=-t$. Then the right hand side equals

$$
    \int _ {0}^{\infty} x^{m} f(x) d x+\int _ {0}^{\infty}(-t)^{m} f(-t) d t=\int _ {0}^{\infty} x^{m} f(x) d x-\int _ {0}^{\infty} t^{m} f(t) d t=0
$$

where the first equality uses the symmetry property. The second equality holds if the moment is finite. This last step is subtle and easy to miss. If $𝔼\vert X\vert^{m}=\infty$ then the last step is

$$
    𝔼\left[X^{m}\right]=\infty-\infty \neq 0 .
$$

In this case $𝔼\left[X^{m}\right]$ is undefined.

**Note (addendum).** Mathematical completion: Although the statement applies to *any* distribution symmetric about zero ($-X \stackrel{d}{=} X$, including discrete, singular, and mixed laws), the printed proof assumes $X$ has a density $f(x)$. A one-line proof valid for every symmetric distribution with $𝔼\vert X\vert^{m} \lt \infty$ ($m \ge 1$ an odd integer) uses equality in distribution (`Measure.map` invariance in Mathlib; Bass (2024, Proposition 21.3)) and linearity of expectation: since $(-x)^{m} = -x^{m}$, $𝔼[X^{m}] = 𝔼[(-X)^{m}] = 𝔼[-X^{m}] = -𝔼[X^{m}]$, and since $𝔼[X^{m}] \in ℝ$ is finite, $2𝔼[X^{m}] = 0$ yields $𝔼[X^{m}] = 0$ (which also forces $\mu _ {m} = 𝔼[(X - 𝔼[X])^{m}] = 𝔼[X^{m}] = 0$ since $𝔼[X] = 0$ from the $m = 1$ case).

**Note.** The source splits the expectation into two integrals and concludes by discussing the case in which the moment is undefined. Section 2.20 Symmetric Distributions. Source passage: Ch_02/Ch_02.md, lines 1002-1002; proof lines 1003-1021; manuscript p. 45.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L262-L276)

---

### Definition (2.20 odd function)

**Depends on:** none

**Statement.**
An odd function satisfies $g(-x)=-g(x)$. For example, $g(x)=x^{3}$ and $g(x)=\sin (x)$ are odd functions.

**Note.** Section 2.20 Symmetric Distributions. Source passage: Ch_02/Ch_02.md, lines 1024-1024; manuscript p. 46.

---

### Theorem 2.16

**Depends on:** Definition (2.20 symmetric distribution), Definition (2.20 odd function), Definition 2.12

**Regime.** Density symmetric about zero, odd function g with finite absolute integral on the positive half-line.

**Delivers.** Zero expectation for the odd function.

**Statement.**
**Theorem 2.16** If $f(x)$ is symmetric about zero, $g(x)$ is odd, and $\int _ {0}^{\infty}\vert g(x)\vert f(x) d x\lt\infty$, then $𝔼[g(X)]=0$.

**Proof.**
To see this let $g(x)$ be an odd function and without loss of generality assume $𝔼[X]=0$. Then making a change-of-variables $x=-t$

$$
    \int _ {-\infty}^{0} g(x) f(x) d x=\int _ {0}^{\infty} g(-t) f(-t) d t=-\int _ {0}^{\infty} g(t) f(t) d t
$$

where the second equality uses the assumptions that $g(x)$ is odd and $f(x)$ is symmetric about zero. Then

$$
    𝔼[g(X)]=\int _ {0}^{\infty} g(x) f(x) d x+\int _ {-\infty}^{0} g(x) f(x) d x=\int _ {0}^{\infty} g(x) f(x) d x-\int _ {0}^{\infty} g(t) f(t) d t=0 .
$$

**Note (addendum).** Mathematical completion: (1) Assume $g : ℝ \to ℝ$ is Borel measurable (and $f(x) = f(-x)$ $\lambda$-a.e.). (2) The opening sentence of the printed proof writes 'without loss of generality assume $𝔼[X] = 0$', which is invalid because Theorem 2.16 imposes *no* moment condition on $X$ (for instance, Theorem 2.18 applies Theorem 2.16 with $g(x) = \sin(tx)$ to arbitrary symmetric distributions such as Cauchy, for which $𝔼[X]$ does not exist!); fortunately, $𝔼[X] = 0$ is never used in the proof and should simply be omitted. (3) Note why the half-line integrability hypothesis $\int _ {0}^{\infty}\vert g(x)\vert f(x)\thinspace dx \lt \infty$ suffices for full integrability $𝔼\vert g(X)\vert \lt \infty$: $g(0) = -g(0) \implies g(0) = 0$, and substituting $x = -t$ gives $\int _ {-\infty}^{0}\vert g(x)\vert f(x)\thinspace dx = \int _ {0}^{\infty}\vert g(-t)\vert f(-t)\thinspace dt = \int _ {0}^{\infty}\vert g(t)\vert f(t)\thinspace dt \lt \infty$, so $𝔼\vert g(X)\vert = 2\int _ {0}^{\infty}\vert g(x)\vert f(x)\thinspace dx \lt \infty$, justifying splitting $𝔼[g(X)]$ into $\int _ {0}^{\infty} + \int _ {-\infty}^{0}$ (Bass (2024, Theorem 7.4)). (4) More generally, for *any* distribution symmetric about ${0}$ ($-X \stackrel{d}{=} X$, without requiring a density), if Borel $g$ is odd and $𝔼[\vert g(X)\vert\mathbb{1} _ {\lbrace X \gt 0\rbrace}] \lt \infty$, then $𝔼\vert g(X)\vert = 2𝔼[\vert g(X)\vert\mathbb{1} _ {\lbrace X \gt 0\rbrace}] \lt \infty$ and $𝔼[g(X)] = 𝔼[g(-X)] = -𝔼[g(X)] \implies 𝔼[g(X)] = 0$.

**Note.** The change of variables and cancellation appear immediately before the theorem. Section 2.20 Symmetric Distributions. Source passage: Ch_02/Ch_02.md, lines 1037-1037; proof lines 1025-1035; manuscript p. 46.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L278-L290)

---

### Definition (2.21 truncated distribution)

**Depends on:** Definition 2.7, Definition 2.9

**Statement.**
If $X$ is a random variable with distribution $F(x)$ and $X$ is truncated to satisfy $X \leq c$ (truncated from above) then the truncated distribution function is

$$
    F^{\ast}(x)=ℙ[X \leq x \mid X \leq c]=\left\lbrace\begin{array}{cl}
    \frac{F(x)}{F(c)}, & x\lt c \cr
    1, & x \geq c .
    \end{array}\right.
$$

If $F(x)$ is continuous then the density of the truncated distribution is

$$
    f^{\ast}(x)=f(x \mid X \leq c)=\frac{f(x)}{F(c)}
$$

for $x \leq c$.

If $X$ is truncated to satisfy $X \geq c$ (truncated from below) then the truncated distribution and density functions are

$$
    F^{\ast}(x)=ℙ[X \leq x \mid X \geq c]=\left\lbrace\begin{array}{cl}
    0, & x\lt c \cr
    \frac{F(x)-F(c)}{1-F(c)}, & x \geq c
    \end{array}\right.
$$

and

$$
    f^{\ast}(x)=f(x \mid X \geq c)=\frac{f(x)}{1-F(c)}
$$

for $x \geq c$.

**Note (addendum).** Mathematical completion: (1) *Conditioning-event positivity*: Upper truncation ($X \le c$) requires $F(c) = ℙ[X \le c] \gt 0$, and lower truncation ($X \ge c$) requires $ℙ[X \ge c] = 1 - F(c-) \gt 0$ (which reduces to $F(c) \lt 1$ when $F$ is continuous at $c$), so conditional probabilities (Definition 1.3) do not divide by zero. (2) *Atoms at* $c$ *in lower truncation*: For a general (possibly discrete or mixed) CDF $F$ with $ℙ[X = c] \gt 0$, $\lbrace X \le x\rbrace \cap \lbrace X \ge c\rbrace = \lbrace c \le X \le x\rbrace$ for $x \ge c$, so $ℙ[X \le x \mid X \ge c] = \frac{F(x) - F(c-)}{1 - F(c-)}$ (whereas the printed ratio $\frac{F(x) - F(c)}{1 - F(c)}$ equals $ℙ[X \le x \mid X \gt c]$ when $F(c) \lt 1$, and agrees with $ℙ[X \le x \mid X \ge c]$ iff $ℙ[X = c] = 0$). (3) *Truncated densities*: Existence of $f^{\ast}(x)$ requires $X$ to be *absolutely continuous* with density $f$ (not merely continuous $F$ as written), with $f^{\ast}(x) = \frac{f(x)}{F(c)}\mathbb{1} _ {(-\infty, c]}(x)$ for upper truncation and $f^{\ast}(x) = \frac{f(x)}{1 - F(c)}\mathbb{1} _ {[c, \infty)}(x)$ for lower truncation; compare companion `hansen_2022_econometrics :: Definition (27.2 truncated distribution)`.

**Note.** Section 2.21 Truncated Distributions. Source passage: Ch_02/Ch_02.md, lines 1043-1058, 1065-1080; manuscript p. 46.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

[Previous part](part_01.md) · [Next part](part_03.md)
