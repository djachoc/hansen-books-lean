[Econometrics: records](../README.md) / [`ch02`](../ch02.md) / part 1 of 4

### Definition (2.1 regression terminology)

**Depends on:** none

**Statement.**
The most commonly applied econometric tool is least squares estimation, also known as **regression**. Least squares is a tool to estimate the conditional mean of one variable (the **dependent variable**) given another set of variables (the **regressors**, **conditioning variables**, or **covariates**).

**Note.** Section 2.1 Introduction. Source passage: Ch_02/Ch_02.md, lines 7-7; manuscript p. 12.

---

### Definition (2.2 probability distribution)

**Depends on:** none

**Statement.**
Suppose that we are interested in wage rates in the United States. Since wage rates vary across workers we cannot describe wage rates by a single number. Instead, we can describe wages using a probability distribution. Formally, we view the wage of an individual worker as a random variable *wage* with the **probability distribution**

$$
    F(y)=ℙ[\mathit{wage} \leq y] .
$$

When we say that a person's wage is random we mean that we do not know their wage before it is measured, and we treat observed wage rates as realizations from the distribution $F$. Treating unobserved wages as random variables and observed wages as realizations is a powerful mathematical abstraction which allows us to use the tools of mathematical probability.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$, viewing *wage* as a random variable requires measurability $\mathit{wage} : (\Omega, ℱ) \to (ℝ, ℬ(ℝ))$ (`Measurable` in `Mathlib`), which guarantees $\lbrace\mathit{wage} \le y\rbrace \in ℱ$ for every $y \in ℝ$. A function $F : ℝ \to [0, 1]$ is the cumulative distribution function of a real-valued random variable if and only if it is weakly increasing, right-continuous ($\lim _ {u \downarrow y} F(u) = F(y){}$), and satisfies $\lim _ {y \to -\infty} F(y) = 0$ and $\lim _ {y \to +\infty} F(y) = 1$ (`hansen_2022_probabilitystatistics :: Theorem 2.2` for the "only if" direction; conversely, $\inf\lbrace y : F(y) \ge U\rbrace$ with $U \sim \mathrm{U}[0, 1]$ has CDF $F$, since $\inf\lbrace y : F(y) \ge u\rbrace \le y \iff u \le F(y)$ by right-continuity); because $\lbrace(-\infty, y] : y \in ℝ\rbrace$ is a $\pi$-system generating $ℬ(ℝ)$, Dynkin's $\pi\text{-}\lambda$ theorem ensures $F$ uniquely determines the Borel probability law $ℙ _ {Y}(B) := ℙ[\mathit{wage} \in B]$ for all $B \in ℬ(ℝ)$.

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 13-19; manuscript p. 12.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (2.2 probability density function)

**Depends on:** Definition (2.2 probability distribution)

**Statement.**
When a distribution function $F$ is differentiable we define the **probability density function**

$$
    f(y)=\frac{d}{d y} F(y) .
$$

The density contains the same information as the distribution function, but the density is typically easier to visually interpret.

**Note (addendum).** Mathematical completion: The statement that $f(y) = \frac{d}{dy}F(y)$ "contains the same information as the distribution function" ($F(y) = \int _ {-\infty}^{y} f(u)\thinspace du$ for all $y \in ℝ$) requires $F$ to be *absolutely continuous* with respect to Lebesgue measure $\lambda _ {1}$ on $ℝ$ (`MeasureTheory.Measure.AbsolutelyContinuous` in `Mathlib`; `hansen_2022_probabilitystatistics :: Definition 2.9` and Bass (2024, Theorem 14.16)), meaning there exists a Borel-measurable $f \in L^{1}(ℝ)$ with $f \ge 0$ and $\int _ {-\infty}^{\infty} f(u)\thinspace du = 1$ whose indefinite integral equals $F$ (in which case $F'(y) = f(y)$ holds $\lambda _ {1}$-almost everywhere, even if $F$ fails to be differentiable at boundary points such as $y \in \lbrace0, 1\rbrace$ for $\mathrm{Uniform}(0, 1){}$). Mere almost-everywhere differentiability or continuity of $F$ does not suffice: the Cantor–Lebesgue singular distribution function is continuous on $ℝ$ and differentiable $\lambda _ {1}$-a.e. with $F'(y) = 0$ $\lambda _ {1}$-a.e., yet $\int _ {-\infty}^{\infty} F'(u)\thinspace du = 0 \ne 1$ fails to recover $F$ (Bass (2024, Remark 14.9)).

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 23-29; manuscript p. 12.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (2.2 median)

**Depends on:** Definition (2.2 probability distribution)

**Statement.**
Important measures of central tendency are the median and the mean. The **median** $m$ of a continuous distribution $F$ is the unique solution to

$$
    F(m)=\frac{1}{2} .
$$

The median U.S. wage is ${\char"24} 19.23$. The median is a robust ${ }^{2}$ measure of central tendency, but it is tricky to use for many calculations as it is not a linear operator.

${ }^{2}$ The median is not sensitive to pertubations in the tails of the distribution.

**Note (addendum).** Mathematical completion: Continuity of $F : ℝ \to [0, 1]$ together with $\lim _ {y \to -\infty} F(y) = 0$ and $\lim _ {y \to +\infty} F(y) = 1$ guarantees *existence* of at least one solution to $F(m) = 1/2$ by the Intermediate Value Theorem, whereas *uniqueness* additionally requires $F$ to be strictly increasing across the ${1}/2$ level, i.e., $\lbrace y \in ℝ : F(y) = 1/2\rbrace$ is a singleton (counterexample: if $Y$ has continuous piecewise-constant CDF with density $\frac{1}{2}\mathbb{1} _ {(-1, 0) \cup (1, 2)}(y)$, then $F$ is continuous everywhere yet $F(m) = 1/2$ for every $m \in [0, 1]$). For arbitrary right-continuous CDFs $F$, the canonical lower median $q _ {0.5} := \inf\lbrace y \in ℝ : F(y) \ge 1/2\rbrace$ always exists uniquely in $ℝ$ (`hansen_2022_probabilitystatistics :: Definition (2.9 quantiles and percentiles)`), and non-linearity is immediate: for independent $Y _ {1}, Y _ {2}$ with $ℙ[Y _ {j} = 0] = 2/3$ and $ℙ[Y _ {j} = 3] = 1/3$, $\mathop{\mathrm{med}}\nolimits(Y _ {1}) + \mathop{\mathrm{med}}\nolimits(Y _ {2}) = 0 + 0 = 0 \ne 3 = \mathop{\mathrm{med}}\nolimits(Y _ {1} + Y _ {2})$.

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 38-44, 2158-2158; manuscript p. 13.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (2.2 expectation)

**Depends on:** Definition (2.2 probability distribution), Definition (2.2 probability density function)

**Statement.**
The **mean** or **expectation** of a random variable $Y$ with discrete support is

$$
    \mu=𝔼[Y]=\sum _ {j=1}^{\infty} \tau _ {j} ℙ\left[Y=\tau _ {j}\right] .
$$

For a continuous random variable with density $f(y)$ the expectation is

$$
    \mu=𝔼[Y]=\int _ {-\infty}^{\infty} y f(y) d y.
$$

Here we have used the common and convenient convention of using the single character $Y$ to denote a random variable, rather than the more cumbersome label *wage*. An alternative notation which includes both discrete and continuous random variables as special cases is to write the integral as $\int _ {-\infty}^{\infty} y d F(y)$.

**Note (addendum).** Mathematical completion: Well-posedness of $\mu = 𝔼[Y] \in ℝ$ (`MeasureTheory.integral` under `MeasureTheory.Integrable` in `Mathlib`; `hansen_2022_probabilitystatistics :: Definition 2.12`) requires finite first absolute moment $𝔼\vert Y\vert \lt \infty$: in the discrete case, $\sum _ {j=1}^{\infty} \vert\tau _ {j}\vert ℙ[Y = \tau _ {j}] \lt \infty$ ensures unconditional convergence independent of index ordering, and in the density case, $\int _ {-\infty}^{\infty} \vert y\vert f(y)\thinspace dy \lt \infty$ ensures both $\int _ {0}^{\infty} yf(y)\thinspace dy \lt \infty$ and $\int _ {-\infty}^{0} \vert y\vert f(y)\thinspace dy \lt \infty$ (without absolute integrability, $Y \sim \mathrm{Cauchy}(0, 1)$ with $f(y) = [\pi(1 + y^{2})]^{-1}$ has symmetric principal value $\lim _ {M \to \infty}\int _ {-M}^{M} yf(y)\thinspace dy = 0$ yet $𝔼\vert Y\vert = \infty$, so $𝔼[Y]$ does not exist). The unifying expression $\int _ {-\infty}^{\infty} y\thinspace dF(y) = \int _ {ℝ} y\thinspace dℙ _ {Y}(y) = \int _ {\Omega} Y\thinspace dℙ$ is the Lebesgue–Stieltjes integral, which simultaneously encompasses discrete, absolutely continuous, mixed (e.g., top-coded wages), and singular distributions.

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 46-58; manuscript p. 13.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (2.2 quantiles and percentiles)

**Depends on:** Definition (2.2 probability distribution), Definition (2.2 median)

**Statement.**
Another useful way to summarize the probability distribution $F(y)$ is in terms of its **quantiles**. For any $\alpha \in(0,1)$, the $\alpha^{th}$ quantile of the continuous ${ }^{6}$ distribution $F$ is the real number $q _ {\alpha}$ which satisfies $F\left(q _ {\alpha}\right)=\alpha$. The quantile function $q _ {\alpha}$, viewed as a function of $\alpha$, is the inverse of the distribution function $F$. The most commonly used quantile is the median, that is, $q _ {0.5}=m$. We sometimes refer to quantiles by the percentile representation of $\alpha$ and in this case they are called **percentiles**. E.g. the median is the $50^{t h}$ percentile.

${ }^{6}$ If $F$ is not continuous the definition is $q _ {\alpha}=\inf \lbrace y: F(y) \geq \alpha\rbrace$

**Note (addendum).** Mathematical completion: For $\alpha \in (0, 1)$, the equation $F(q _ {\alpha}) = \alpha$ admits a unique solution $q _ {\alpha} \in ℝ$ and defines a true two-sided inverse $q _ {\alpha} = F^{-1}(\alpha)$ on $(0, 1)$ if and only if $F$ is both continuous on $ℝ$ and strictly increasing on $\lbrace y \in ℝ : 0 \lt F(y) \lt 1\rbrace$. For a general right-continuous CDF $F$, the generalized inverse $q _ {\alpha} := \inf\lbrace y \in ℝ : F(y) \ge \alpha\rbrace$ in Footnote 6 is finite for every $\alpha \in (0, 1)$ (since $\lim _ {y \to -\infty} F(y) = 0 \lt \alpha \lt 1 = \lim _ {y \to +\infty} F(y)$ makes the set nonempty and bounded below), weakly increasing and left-continuous on $(0, 1)$, and characterized by the Galois equivalence $q _ {\alpha} \le y \iff \alpha \le F(y)$ for all $\alpha \in (0, 1)$ and $y \in ℝ$ (taking $y = q _ {\alpha}$ by right-continuity of $F$ gives $F(q _ {\alpha}) \ge \alpha$, with strict inequality possible at jump atoms of $F$).

**Note.** Section 2.2 The Distribution of Wages. Source passage: Ch_02/Ch_02.md, lines 70-70, 2166-2166; manuscript p. 14.

---

### Result (2.4 logarithmic approximation)

**Depends on:** none

**Regime.** Deterministic expansion of the natural logarithm near zero.

**Delivers.** First-order approximation to log(1+x).

**Statement.**
A useful approximation for small $x$ is

$$
    \log (1+x) \simeq x . \qquad (2.3)
$$

**Proof.**
This can be derived from the infinite series expansion of $\log (1+x)$ :

$$
    \log (1+x)=x-\frac{x^{2}}{2}+\frac{x^{3}}{3}-\frac{x^{4}}{4}+\cdots=x+O\left(x^{2}\right) .
$$

The symbol $O\left(x^{2}\right)$ means that the remainder is bounded by $A x^{2}$ as $x \rightarrow 0$ for some $A\lt\infty$. Numerically, the approximation $\log (1+x) \simeq x$ is within 0.001 for $\vert x\vert \leq 0.1$, and the approximation error increases with $\vert x\vert$.

**Note (addendum).** The text says the approximation log(1 + x) ≃ x “is within 0.001 for &#124;x&#124; ≤ 0.1”. That bound does not hold: the error is about 0.0047 at x = 0.1 and 0.0054 at x = −0.1, and it stays below 0.001 only for &#124;x&#124; up to about 0.044.

**Note (addendum).** Mathematical completion: Complementing the addendum on the numerical bound at $\vert x\vert = 0.1$, make the analytic domain, series convergence, and exact remainder explicit (`Real.hasSum_pow_div_log_of_abs_lt_one` in `Mathlib`): $\log(1 + x)$ is real-valued if and only if $x \in (-1, \infty)$, whereas the Mercator power series $\sum _ {n=1}^{\infty} (-1)^{n-1}x^{n}/n$ converges absolutely for $\vert x\vert \lt 1$, converges conditionally at $x = 1$ to ${\log 2}$, and diverges for $\vert x\vert \gt 1$ and at $x = -1$. For *every* $x \gt -1$, the exact integral Taylor remainder gives $\log(1 + x) - x = -\int _ {0}^{x} \frac{x - t}{(1 + t)^{2}}\thinspace dt = -\frac{x^{2}}{2(1 + \xi)^{2}} \le 0$ for some $\xi$ strictly between ${0}$ and $x$, proving global concavity $\log(1 + x) \le x$ on $(-1, \infty)$ (equality iff $x = 0$), exact error monotonicity on $[0, \infty)$ and $(-1, 0]$ separately since $\frac{d}{dx}(x - \log(1 + x)) = \frac{x}{1 + x}$, and the explicit two-sided bounds $\frac{x^{2}}{2(1 + x)^{2}} \le x - \log(1 + x) \le \frac{x^{2}}{2}$ for $x \ge 0$ and $\frac{x^{2}}{2} \le x - \log(1 + x) \le \frac{x^{2}}{2(1 + x)^{2}}$ for $-1 \lt x \le 0$ (hence $\vert\log(1 + x) - x\vert \le \frac{x^{2}}{2(1 - \delta)^{2}}$ whenever $\vert x\vert \le \delta \lt 1$).

**Note.** The series expansion immediately follows the displayed approximation. Section 2.4 Logs and Percentages. Source passage: Ch_02/Ch_02.md, lines 158-162; proof lines 164-170; manuscript p. 16.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L42-L73). Also: [`result_2_4_logarithmic_approximation_lower_bound`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L637-L665)

---

### Result (2.4 percentage differences and logarithms)

**Depends on:** Result (2.4 logarithmic approximation)

**Regime.** Deterministic, positive inputs and a small percentage difference.

**Delivers.** Percentage difference approximated by one hundred times the log difference.

**Statement.**
This shows that 100 multiplied by the difference in logarithms is approximately the percentage difference. Numerically, the approximation error is less than 0.1 percentage points for $\vert p\vert \leq 10$.

**Referenced equations:**

$$
    \log (1+x) \simeq x . \qquad (2.3)
$$

**Proof.**
Take two positive numbers $a$ and $b$. The percentage difference between $a$ and $b$ is

$$
    p=100\left(\frac{a-b}{b}\right) .
$$

Rewriting,

$$
    \frac{a}{b}=1+\frac{p}{100} .
$$

Taking natural logarithms,

$$
    \log a-\log b=\log \left(1+\frac{p}{100}\right) . \qquad (2.2)
$$

Applying (2.3) to (2.2) and multiplying by 100 we find

$$
    p \simeq 100(\log a)-\log b) .
$$

**Note (printed slip).** The display that follows “Applying (2.3) to (2.2) and multiplying by 100” is printed as p ≃ 100(log a) − log b), with a stray closing parenthesis after log a. Read p ≃ 100(log a − log b).

**Note (addendum).** The text says the approximation error of p ≃ 100(log a − log b) “is less than 0.1 percentage points for &#124;p&#124; ≤ 10”. That bound does not hold: at p = 10 the exact value is 100 log(1.1) = 9.53, an error of about 0.47 percentage points (0.54 at p = −10). The error stays below 0.1 percentage points only for &#124;p&#124; up to about 4.4.

**Note (addendum).** Mathematical completion: Complementing the printed-slip and numerical-bound notes, well-posedness of (2.2) over $ℝ$ requires $a \gt 0$ and $b \gt 0$, which restricts $p = 100(a - b)/b \in (-100, \infty)$. Writing $\Delta := \log a - \log b \in ℝ$, exponentiating (2.2) yields the exact semi-log conversion formula $p = 100(e^{\Delta} - 1)$ (Halvorsen and Palmquist (1980)), with exact convex remainder $p - 100\Delta = 100(e^{\Delta} - 1 - \Delta) = 100\int _ {0}^{\Delta} (\Delta - t)e^{t}\thinspace dt \ge 0$ strictly positive for every ${\Delta \ne 0}$: thus $100(\log a - \log b)$ always strictly understates $p = 100(a - b)/b$ whether $a \gt b$ (${\Delta \gt 0}$, e.g. $\Delta = 0.24$ gives exact $p = 100(e^{0.24} - 1) \approx 27.12{\char"25} \gt 24{\char"25}$) or $0 \lt a \lt b$ (${\Delta \lt 0}$, e.g. $\Delta = -0.24$ gives exact $p = 100(e^{-0.24} - 1) \approx -21.34{\char"25} \gt -24{\char"25}$), whereas ${100\Delta}$ equals ${100}(a - b)/L(a, b)$ identically relative to the logarithmic mean $L(a, b) := (a - b)/(\log a - \log b) \in (\min(a, b), \max(a, b))$ for $a \ne b$.

**Note.** The preceding paragraphs define the percentage difference and apply the logarithm expansion. Section 2.4 Logs and Percentages. Source passage: Ch_02/Ch_02.md, lines 178-178; proof lines 140-156, 172-176; manuscript p. 17.

**Note (references).** (1) Halvorsen, Robert and Raymond Palmquist (1980): “The interpretation of dummy variables in semilogarithmic equations,” *American Economic Review*, 70, 474-475. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L75-L107). Also: [`result_2_4_percentage_differences_logarithms_printed_bound_false`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L667-L685)

---

### Definition (2.4 geometric means)

**Depends on:** Definition (2.2 expectation)

**Statement.**
Now consider the difference in the expectation of log transformed random variables. Take two random variables $X _ {1}, X _ {2}\gt0$. Define their geometric means $\theta _ {1}=\exp \left(𝔼\left[\log X _ {1}\right]\right)$ and $\theta _ {2}=\exp \left(𝔼\left[\log X _ {2}\right]\right)$ and their percentage difference

$$
    p=100\left(\frac{\theta _ {2}-\theta _ {1}}{\theta _ {1}}\right) .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\theta _ {j} = \exp(𝔼[\log X _ {j}]) \in (0, \infty)$ ($j = 1, 2$) and $p = 100(\theta _ {2} - \theta _ {1})/\theta _ {1} \in (-100, \infty)$ requires $X _ {j} \gt 0$ $ℙ$-almost surely ($ℙ[X _ {j} \le 0] = 0$, since a positive probability of $X _ {j} = 0$ sends $𝔼[\log X _ {j}] \to -\infty$ and $\theta _ {j} \to 0$) together with integrability $𝔼\vert\log X _ {j}\vert \lt \infty$ for $j = 1, 2$, which guarantees $\theta _ {1} \gt 0$ and avoids division by zero.

**Note.** Section 2.4 Logs and Percentages. Source passage: Ch_02/Ch_02.md, lines 180-184; manuscript p. 17.

---

### Result (2.4 geometric mean comparison)

**Depends on:** Definition (2.4 geometric means), Result (2.4 percentage differences and logarithms)

**Regime.** Positive random variables with defined expected logarithms, using the small-difference approximation.

**Delivers.** A difference of expected logarithms approximates the relative difference in geometric means.

**Statement.**
Let's summarize this analysis. It is common to take logarithms of variables and make comparisons between conditional means. We have shown that these differences are measures of the percentage difference in the geometric mean. Thus the common description that the difference between expected log transforms (such as the 0.24 difference between those for men and women's wages) is an approximate percentage difference (e.g. a 24\% difference in men's wages relative to women's) is correct, so long as we realize that we are implicitly comparing geometric means.

**Proof.**
The difference in the expectation of the log transforms (multiplied by 100) is

$$
    100\left(𝔼\left[\log X _ {2}\right]-𝔼\left[\log X _ {1}\right]\right)=100\left(\log \theta _ {2}-\log \theta _ {1}\right) \simeq p
$$

the percentage difference between $\theta _ {2}$ and $\theta _ {1}$. In words, the difference between the average of the log transformed variables is (approximately) the percentage difference in the geometric means.

**Note (addendum).** Mathematical completion: Assume $X _ {1} \gt 0$ and $X _ {2} \gt 0$ $ℙ$-almost surely with $𝔼\vert\log X _ {1}\vert \lt \infty$ and $𝔼\vert\log X _ {2}\vert \lt \infty$, so $\theta _ {j} = \exp(𝔼[\log X _ {j}]) \in (0, \infty)$ satisfies $\log\theta _ {2} - \log\theta _ {1} = 𝔼[\log X _ {2}] - 𝔼[\log X _ {1}]$ identically and $(\theta _ {2} - \theta _ {1})/\theta _ {1} = \exp(𝔼[\log X _ {2}] - 𝔼[\log X _ {1}]) - 1$ exactly. Note carefully that when conditional dispersion differs across groups, the geometric-mean ranking $\theta _ {2} \gtrless \theta _ {1}$ need not even share the same sign as the arithmetic-mean ranking $𝔼[X _ {2}] \gtrless 𝔼[X _ {1}]$: if $\log X _ {j} \sim \mathrm{N}(\mu _ {j}, \sigma _ {j}^{2})$, then $\log(\theta _ {2}/\theta _ {1}) = \mu _ {2} - \mu _ {1}$ whereas $\log(𝔼[X _ {2}]/𝔼[X _ {1}]) = (\mu _ {2} - \mu _ {1}) + \frac{1}{2}(\sigma _ {2}^{2} - \sigma _ {1}^{2})$ (`hansen_2022_probabilitystatistics :: Theorem 5.3`), so $(\mu _ {1}, \sigma _ {1}^{2}) = (0.1, 0)$ and $(\mu _ {2}, \sigma _ {2}^{2}) = (0, 1)$ give $𝔼[\log X _ {2}] - 𝔼[\log X _ {1}] = -0.1 \lt 0$ ($\theta _ {2} \lt \theta _ {1}$) while $𝔼[X _ {2}] = e^{0.5} \gt e^{0.1} = 𝔼[X _ {1}]$.

**Note.** The chapter compares the expected logarithms immediately after defining the two geometric means. Section 2.4 Logs and Percentages. Source passage: Ch_02/Ch_02.md, lines 207-207; proof lines 186-192; manuscript p. 17.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L109-L136)

---

### Definition (2.5 conditional expectation function)

**Depends on:** Definition (2.2 expectation)

**Statement.**
In many cases it is convenient to simplify the notation by writing variables using single characters, typically $Y, X$, and/or $Z$. It is conventional in econometrics to denote the dependent variable (e.g. $\log(\mathit{wage}){}$) by the letter $Y$, a conditioning variable (such as *gender*) by the letter $X$, and multiple conditioning variables (such as *race*, *education* and *gender*) by the subscripted letters $X _ {1}, X _ {2}, \ldots, X _ {k}$.

Conditional expectations can be written with the generic notation

$$
    𝔼\left[Y \mid X _ {1}=x _ {1}, X _ {2}=x _ {2}, \ldots, X _ {k}=x _ {k}\right]=m\left(x _ {1}, x _ {2}, \ldots, x _ {k}\right) .
$$

We call this the **conditional expectation function** (CEF). The CEF is a function of $\left(x _ {1}, x _ {2}, \ldots, x _ {k}\right)$ as it varies with the variables. For example, the conditional expectation of $Y=\log(\mathit{wage})$ given $\left(X _ {1}, X _ {2}\right)=(\mathit{gender},\mathit{race})$ is given by the six entries of Table 2.1.

For greater compactness we typically write the conditioning variables as a vector in $ℝ^{k}$ :

$$
    X=\left(\begin{array}{c}
    X _ {1} \cr
    X _ {2} \cr
    \vdots \cr
    X _ {k}
    \end{array}\right) . \qquad (2.4)
$$

Given this notation, the CEF can be compactly written as

$$
    𝔼[Y \mid X=x]=m(x) .
$$

The CEF $m(x)=𝔼[Y \mid X=x]$ is a function of $x \in ℝ^{k}$. It says: "When $X$ takes the value $x$ then the average value of $Y$ is $m(x)$." Sometimes it is useful to view the CEF as a function of the random variable $X$. In this case we evaluate the function $m(x)$ at $X$, and write $m(X)$ or $𝔼[Y \mid X]$. This is random as it is a function of the random variable $X$.

**Note (addendum).** Mathematical completion: On $(\Omega, ℱ, ℙ)$ with integrable $Y \in L^{1}(ℙ)$ ($𝔼\vert Y\vert \lt \infty$) and measurable random vector $X : (\Omega, ℱ) \to (ℝ^{k}, ℬ(ℝ^{k}))$, `Mathlib` defines $𝔼[Y \mid \sigma(X)]$ (`MeasureTheory.condExp`) as an integrable $\sigma(X)$-measurable random variable unique up to $ℙ$-null sets, and the Doob–Dynkin factorization theorem (`Theorem 2.13`; `hansen_2022_probabilitystatistics :: Definition (4.15 conditional expectation as a random variable)` and Kallenberg (2021, Lemma 1.14)) identifies $𝔼[Y \mid \sigma(X)] = m(X)$ $ℙ$-almost surely for a Borel-measurable function $m : ℝ^{k} \to ℝ$ unique $ℙ _ {X}$-almost everywhere. At any discrete atom $x$ with $ℙ[X = x] \gt 0$, $m(x) = 𝔼[Y\mathbb{1}\lbrace X = x\rbrace]/ℙ[X = x]$ is uniquely determined pointwise, whereas at points $x$ with $ℙ[X = x] = 0$, $m(x)$ is defined only modulo $ℙ _ {X}$-null sets.

**Note.** Section 2.5 Conditional Expectation Function. Source passage: Ch_02/Ch_02.md, lines 233-260; manuscript p. 19.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Kallenberg, Olav (2021): *Foundations of Modern Probability*, Third Edition, Springer. · [DOI 10.1007/978-3-030-61871-1](https://doi.org/10.1007/978-3-030-61871-1)

---

### Definition (2.6 conditional density)

**Depends on:** Definition (2.2 probability density function)

**Statement.**
In the previous sections we implicitly assumed that the conditioning variables are discrete. However, many conditioning variables are continuous. In this section, we take up this case and assume that the variables $(Y, X)$ are continuously distributed with a joint density function $f(y, x)$.

Given the joint density $f(y, x)$ the variable $x$ has the marginal density

$$
    f _ {X}(x)=\int _ {-\infty}^{\infty} f(y, x) d y.
$$

For any $x$ such that $f _ {X}(x)\gt0$ the conditional density of $Y$ given $X$ is defined as

$$
    f _ {Y \mid X}(y \mid x)=\frac{f(y, x)}{f _ {X}(x)} . \qquad (2.5)
$$

The conditional density is a renormalized slice of the joint density $f(y, x)$ holding $x$ fixed. The slice is renormalized (divided by $f _ {X}(x)$ so that it integrates to one) and is thus a density. We can visualize this by slicing the joint density function at a specific value of $x$ parallel with the $y$-axis.

**Note (addendum).** Mathematical completion: Assume $(Y, X)$ is absolutely continuous with respect to Lebesgue measure $\lambda _ {1+k}$ on $ℝ \times ℝ^{k}$ with nonnegative Borel joint density $f \in L^{1}(ℝ \times ℝ^{k})$ satisfying $\int _ {ℝ^{k}}\int _ {ℝ} f(y, x)\thinspace dy\thinspace dx = 1$ (`hansen_2022_probabilitystatistics :: Definition 4.9`). By Tonelli's theorem (`hansen_2022_probabilitystatistics :: Theorem A.23`), $f _ {X}(x) = \int _ {-\infty}^{\infty} f(y, x)\thinspace dy \in [0, \infty]$ is Borel-measurable with $\int _ {ℝ^{k}} f _ {X}(x)\thinspace dx = 1$, so $\lambda _ {k}(\lbrace f _ {X} = \infty\rbrace) = 0$ and $ℙ[f _ {X}(X) = 0] = \int _ {\lbrace f _ {X} = 0\rbrace} f _ {X}(x)\thinspace dx = 0$. For $y \mapsto f _ {Y \mid X}(y \mid x) = f(y, x)/f _ {X}(x)$ to be a valid probability density integrating to ${1}$, $x$ must belong to $S _ {X} := \lbrace x \in ℝ^{k} : 0 \lt f _ {X}(x) \lt \infty\rbrace$ (excluding both $f _ {X}(x) = 0$ and $f _ {X}(x) = \infty$, with $ℙ[X \in S _ {X}] = 1$; setting $f _ {Y \mid X}(\cdot \mid x)$ to an arbitrary reference density outside $S _ {X}$ yields a global Markov kernel). Note also the Borel–Kolmogorov paradox: conditioning on a probability-zero slice $\lbrace X = x\rbrace$ depends on the random map $X$, not on the null event $\lbrace X = x\rbrace$ alone.

**Note.** Section 2.6 Continuous Variables. Source passage: Ch_02/Ch_02.md, lines 264-264, 268-278, 280-280; manuscript p. 19.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (2.6 conditional expectation from a density)

**Depends on:** Definition (2.6 conditional density), Definition (2.5 conditional expectation function)

**Statement.**
The CEF of $Y$ given $X=x$ is the expectation of the conditional density (2.5)

$$
    m(x)=𝔼[Y \mid X=x]=\int _ {-\infty}^{\infty} y f _ {Y \mid X}(y \mid x) d y. \qquad (2.6)
$$

Intuitively, $m(x)$ is the expectation of $Y$ for the idealized subpopulation where the conditioning variables are fixed at $x$. When $X$ is continuously distributed this subpopulation is infinitely small.

This definition (2.6) is appropriate when the conditional density (2.5) is well defined. However, Theorem 2.13 in Section 2.31 will show that $m(x)$ can be defined for any random variables ( $Y, X$ ) so long as $𝔼\vert Y\vert\lt\infty$.

**Referenced equations:**

$$
    f _ {Y \mid X}(y \mid x)=\frac{f(y, x)}{f _ {X}(x)} . \qquad (2.5)
$$

**Note (addendum).** Mathematical completion: For (2.6) to define a finite real number at $x \in ℝ^{k}$, $x$ must lie in $S _ {X}^{\circ} := \lbrace x \in ℝ^{k} : 0 \lt f _ {X}(x) \lt \infty \text{ and } \int _ {-\infty}^{\infty} \vert y\vert f(y, x)\thinspace dy \lt \infty\rbrace$. Whenever $𝔼\vert Y\vert = \int _ {ℝ^{k}}\int _ {ℝ} \vert y\vert f(y, x)\thinspace dy\thinspace dx \lt \infty$, Tonelli's theorem (`hansen_2022_probabilitystatistics :: Theorem A.23`) implies $\int _ {ℝ} \vert y\vert f(y, x)\thinspace dy \lt \infty$ for $\lambda _ {k}$-almost every $x$ and hence $ℙ[X \in S _ {X}^{\circ}] = 1$; setting $m(x) := 0$ for $x \notin S _ {X}^{\circ}$ defines a Borel-measurable function on all of $ℝ^{k}$ that satisfies (2.57) in `Theorem 2.13` by Fubini's theorem: for every $A \in ℬ(ℝ^{k})$, $𝔼[\mathbb{1}\lbrace X \in A\rbrace m(X)] = \int _ {A \cap S _ {X}^{\circ}}\bigl(\int _ {ℝ} y\frac{f(y, x)}{f _ {X}(x)}\thinspace dy\bigr)f _ {X}(x)\thinspace dx = \int _ {A}\int _ {ℝ} yf(y, x)\thinspace dy\thinspace dx = 𝔼[\mathbb{1}\lbrace X \in A\rbrace Y]$.

**Note.** Section 2.6 Continuous Variables. Source passage: Ch_02/Ch_02.md, lines 289-297; manuscript p. 20.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 2.1

**Depends on:** Definition (2.5 conditional expectation function), Definition (2.6 conditional density), Definition (2.6 conditional expectation from a density)

**Regime.** Population expectation, integrable Y and any random vector X. The proof assumes a joint density.

**Delivers.** Unconditional expectation from averaging the conditional expectation.

**Statement.**
**Theorem 2.1 Simple Law of Iterated Expectations**
If $𝔼\vert Y\vert\lt\infty$ then for any random vector $X$,

$$
    𝔼[𝔼[Y \mid X]]=𝔼[Y] .
$$

**Referenced equations:**

$$
    m(x)=𝔼[Y \mid X=x]=\int _ {-\infty}^{\infty} y f _ {Y \mid X}(y \mid x) d y. \qquad (2.6)
$$

**Proof.**
For convenience, assume that the variables have a joint density $f(y, x)$. Since $𝔼[Y \mid X]$ is a function of the random vector $X$ only, to calculate its expectation we integrate with respect to the density $f _ {X}(x)$ of $X$, that is

$$
    𝔼[𝔼[Y \mid X]]=\int _ {ℝ^{k}} 𝔼[Y \mid X] f _ {X}(x) d x.
$$

Substituting in (2.6) and noting that $f _ {Y \mid X}(y \mid x) f _ {X}(x)=f(y, x)$, we find that the above expression equals

$$
    \int _ {ℝ^{k}}\left(\int _ {ℝ} y f _ {Y \mid X}(y \mid x) d y\right) f _ {X}(x) d x=\int _ {ℝ^{k}} \int _ {ℝ} y f(y, x) d y d x=𝔼[Y]
$$

the unconditional expectation of $Y$.

**Note (addendum).** Mathematical completion (general measure-theoretic proof and Fubini completion of printed density proof): On $(\Omega, ℱ, ℙ)$, assume $Y \in L^{1}(\Omega, ℱ, ℙ)$ ($𝔼\vert Y\vert \lt \infty$) and $X : (\Omega, ℱ) \to (ℝ^{k}, ℬ(ℝ^{k}))$ is any measurable random vector (or $𝒢 \subseteq ℱ$ any $\text{sub-}\sigma$-algebra; `MeasureTheory.integral_condExp` in `Mathlib`, `hansen_2022_probabilitystatistics :: Theorem 4.13`, and Davidson (1994, Theorem 10.8)). Note that $𝔼\vert Y\vert \lt \infty$ is essential: if $X \sim \mathrm{Cauchy}(0, 1)$ and $Y = X$, then $𝔼[Y \mid X = x] = x$ is finite for every $x \in ℝ$, yet neither $𝔼[Y]$ nor $𝔼[𝔼[Y \mid X]]$ exists ($𝔼\vert X\vert = \infty$). (1) *General measure-theoretic proof* (covering discrete, continuous, mixed, and singular laws without assuming a joint density): By `Theorem 2.13` (Ash (1972, Theorem 6.3.3)), $m(X) = 𝔼[Y \mid X]$ is $\sigma(X)$-measurable and satisfies $𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace Y] = 𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace m(X)]$ for every $𝒳 \in ℬ(ℝ^{k})$. Evaluating first at $𝒳 _ {+} = \lbrace x \in ℝ^{k} : m(x) \ge 0\rbrace$ and $𝒳 _ {-} = \lbrace x \in ℝ^{k} : m(x) \lt 0\rbrace$ proves $m(X) \in L^{1}(ℙ)$ via $𝔼\vert m(X)\vert = 𝔼[\mathbb{1}\lbrace X \in 𝒳 _ {+}\rbrace Y] - 𝔼[\mathbb{1}\lbrace X \in 𝒳 _ {-}\rbrace Y] \le 𝔼\vert Y\vert \lt \infty$; evaluating at $𝒳 = ℝ^{k}$ ($\mathbb{1}\lbrace X \in ℝ^{k}\rbrace \equiv 1$) then yields $𝔼[𝔼[Y \mid X]] = 𝔼[m(X)] = 𝔼[Y]$. (2) *Completion of printed density proof*: Restrict the outer integral to $S _ {X}^{\circ} = \lbrace x \in ℝ^{k} : 0 \lt f _ {X}(x) \lt \infty \text{ and } \int _ {ℝ} \vert y\vert f(y, x)\thinspace dy \lt \infty\rbrace$ (since $\int _ {ℝ^{k} \setminus S _ {X}^{\circ}} f _ {X}(x)\thinspace dx = 0$); under $𝔼\vert Y\vert = \int _ {ℝ^{k}}\int _ {ℝ} \vert y\vert f(y, x)\thinspace dy\thinspace dx \lt \infty$, Tonelli's and Fubini's theorems (`hansen_2022_probabilitystatistics :: Theorem A.23`) justify $\int _ {S _ {X}^{\circ}}\bigl(\int _ {ℝ} y\frac{f(y, x)}{f _ {X}(x)}\thinspace dy\bigr)f _ {X}(x)\thinspace dx = \int _ {ℝ^{k}}\int _ {ℝ} yf(y, x)\thinspace dy\thinspace dx = 𝔼[Y]$.

**Note.** Section 2.7 Law of Iterated Expectations. Source passage: Ch_02/Ch_02.md, lines 305-310; proof lines 1901-1913; manuscript p. 21.

**Note (references).** (1) Ash, Robert B. (1972): *Real Analysis and Probability*, Academic Press. · [DOI 10.1016/C2013-0-06164-6](https://doi.org/10.1016/C2013-0-06164-6) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L140-L148)

---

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

---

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

---

### Definition (2.8 CEF error)

**Depends on:** Definition (2.5 conditional expectation function)

**Statement.**
The CEF error $e$ is defined as the difference between $Y$ and the CEF evaluated at $X$ :

$$
    e=Y-m(X) .
$$

By construction, this yields the formula

$$
    Y=m(X)+e . \qquad (2.9)
$$

In (2.9) it is useful to understand that the error $e$ is derived from the joint distribution of $(Y, X)$, and so its properties are derived from this construction.

**Note (addendum).** Mathematical completion: Requires $𝔼\vert Y\vert \lt \infty$ so that $m(X) = 𝔼[Y \mid X] \in L^{1}(ℙ)$ exists and is unique up to $ℙ$-null sets (`Theorem 2.13`), making $e = Y - m(X) \in L^{1}(ℙ)$ well-defined up to $ℙ$-almost sure equality and intrinsically indexed by the conditioning $\text{sub-}\sigma$-algebra $\sigma(X)$.

**Note.** Section 2.8 CEF Error. Source passage: Ch_02/Ch_02.md, lines 387-399; manuscript p. 22.

---

### Theorem 2.4

**Depends on:** Definition (2.8 CEF error), Theorem 2.1, Theorem 2.3, Exercise 2.3, Result (Minkowski's Inequality B.34), Result (Conditional Expectation Inequality B.29)

**Regime.** Population CEF error of integrable Y, an r-th absolute moment for the moment bound (r ≥ 1), and an integrable product for orthogonality.

**Delivers.** Zero conditional and unconditional means, inheritance of the absolute moment, and orthogonality to functions of the regressors.

**Statement.**
**Theorem 2.4 Properties of the CEF error**
If $𝔼\vert Y\vert\lt\infty$ then

1. $𝔼[e \mid X]=0$.
2. $𝔼[e]=0$.
3. If $𝔼\vert Y\vert^{r}\lt\infty$ for $r \geq 1$ then $𝔼\vert e\vert^{r}\lt\infty$.
4. For any function $h(x)$ such that $𝔼\vert h(X) e\vert\lt\infty$ then $𝔼[h(X) e]=0$.

**Referenced equations:**

$$
    \left(𝔼\Vert X+Y\Vert^{p}\right)^{1 / p} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}+\left(𝔼\Vert Y\Vert^{p}\right)^{1 / p} . \qquad (\text{B.34})
$$

$$
    𝔼\vert 𝔼(Y \mid X)\vert^{r} \leq 𝔼\vert Y\vert^{r}\lt\infty . \qquad (\text{B.29})
$$

**Proof.**
A key property of the CEF error is that it has a conditional expectation of zero. To see this, by the linearity of expectations, the definition $m(X)=𝔼[Y \mid X]$, and the Conditioning Theorem

$$
    \begin{aligned}
    𝔼[e \mid X] & =𝔼[(Y-m(X)) \mid X] \cr
    & =𝔼[Y \mid X]-𝔼[m(X) \mid X] \cr
    & =m(X)-m(X)=0 .
    \end{aligned}
$$

This fact can be combined with the law of iterated expectations to show that the unconditional expectation is also zero.

$$
    𝔼[e]=𝔼[𝔼[e \mid X]]=𝔼[0]=0 .
$$

**Proof of Theorem 2.4** Applying Minkowski's inequality (B.34) to $e=Y-m(X)$,

$$
    \left(𝔼\vert e\vert^{r}\right)^{1 / r}=\left(𝔼\vert Y-m(X)\vert^{r}\right)^{1 / r} \leq\left(𝔼\vert Y\vert^{r}\right)^{1 / r}+\left(𝔼\vert m(X)\vert^{r}\right)^{1 / r}\lt\infty,
$$

where the two parts on the right-hand-side are finite because $𝔼\vert Y\vert^{r}\lt\infty$ by assumption and $𝔼\vert m(X)\vert^{r}\lt$ $\infty$ by the conditional expectation inequality (B.29). The fact that $\left(𝔼\vert e\vert^{r}\right)^{1 / r}\lt\infty$ implies $𝔼\vert e\vert^{r}\lt\infty$.

**Note (addendum).** Mathematical completion (measure-theoretic rigor and omitted proof of part 4): Assume $Y \in L^{1}(\Omega, ℱ, ℙ)$ ($𝔼\vert Y\vert \lt \infty$) and $X : \Omega \to ℝ^{k}$ is measurable: (1) Because $𝔼\vert m(X)\vert \le 𝔼\vert Y\vert \lt \infty$ (`Result (Conditional Expectation Inequality B.29)` at $r = 1$), $e = Y - m(X) \in L^{1}(ℙ)$, and applying `Theorem 2.3` with $g(X) = m(X)$ and constant $1 \in L^{1}(ℙ)$ ($𝔼\vert m(X) \cdot 1\vert \lt \infty$) gives $𝔼[m(X) \mid X] = m(X)$ $ℙ$-a.s. (Davidson (1994, Theorem 10.9)), so part 1 holds $ℙ$-almost surely: $𝔼[e \mid X] = 𝔼[Y \mid X] - 𝔼[m(X) \mid X] = 0$ $ℙ$-a.s. (2) Applying `Theorem 2.1` to $e \in L^{1}(ℙ)$ gives $𝔼[e] = 𝔼[𝔼[e \mid X]] = 0$. (3) In part 3 ($r \ge 1$), $(𝔼\vert e\vert^{r})^{1/r} \le (𝔼\vert Y\vert^{r})^{1/r} + (𝔼\vert m(X)\vert^{r})^{1/r} \le 2(𝔼\vert Y\vert^{r})^{1/r} \lt \infty$, giving the explicit norm bound $𝔼\vert e\vert^{r} \le 2^{r}𝔼\vert Y\vert^{r}$ (note $r \ge 1$ is required for `Result (Minkowski's Inequality B.34)` and `Result (Conditional Expectation Inequality B.29)`). (4) *Self-contained proof of part 4* (avoiding `Exercise 2.3`): Assume $h : ℝ^{k} \to ℝ$ is Borel-measurable with $𝔼\vert h(X)e\vert \lt \infty$. Since $𝔼\vert e\vert \le 2𝔼\vert Y\vert \lt \infty$ and $𝔼\vert h(X)e\vert \lt \infty$, the general measure-theoretic Conditioning Theorem (`Theorem 2.3` applied to $(e, h(X)){}$) yields $𝔼[h(X)e \mid X] = h(X)𝔼[e \mid X] = h(X) \cdot 0 = 0$ $ℙ$-almost surely, and applying `Theorem 2.1` to $h(X)e \in L^{1}(ℙ)$ gives $𝔼[h(X)e] = 𝔼[𝔼[h(X)e \mid X]] = 0$ (extending componentwise to vector-valued Borel $h : ℝ^{k} \to ℝ^{m}$ with $𝔼\Vert h(X)e\Vert \lt \infty$). Notice the sharp contrast with linear projection error $e _ {\mathrm{proj}} = Y - X^{\prime}\beta$ (`Theorem 2.9` part 4): CEF error orthogonality holds for *every* Borel transformation $h(X)$ with $h(X)e \in L^{1}(ℙ)$, whereas linear projection error satisfies $𝔼[Xe _ {\mathrm{proj}}] = 0$ only on the finite-dimensional linear span of $X$.

**Note.** Section 2.8 establishes parts 1 and 2 before the box. The proof in Section 2.33 establishes part 3. The book defers part 4 to Exercise 2.3, which is marked UNVERIFIED (an exercise posed without a solution). Section 2.8 CEF Error. Source passage: Ch_02/Ch_02.md, lines 421-427; proof lines 403-417, 1951-1957; manuscript p. 22.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L190-L237). Also: [`theorem_2_4_eLpNorm_le`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L689-L703)

---

### Definition (2.8 mean independence)

**Depends on:** Definition (2.8 CEF error), Definition (2.5 conditional expectation function)

**Statement.**
The equations

$$
    \begin{aligned}
    Y & =m(X)+e \cr
    𝔼[e \mid X] & =0
    \end{aligned}
$$

together imply that $m(X)$ is the CEF of $Y$ given $X$. It is important to understand that this is not a restriction. These equations hold true by definition.

The condition $𝔼[e \mid X]=0$ is implied by the definition of $e$ as the difference between $Y$ and the CEF $m(X)$. The equation $𝔼[e \mid X]=0$ is sometimes called a conditional mean restriction, because the conditional mean of the error $e$ is restricted to equal zero. The property is also sometimes called **mean independence**, for the conditional mean of $e$ is 0 and thus independent of $X$. However, it does not imply that the distribution of $e$ is independent of $X$. Sometimes the assumption " $e$ is independent of $X$ " is added as a convenient simplification, but it is not generic feature of the conditional mean. Typically and generally, $e$ and $X$ are jointly dependent even though the conditional mean of $e$ is zero.

**Note (addendum).** Mathematical completion: First, prove the converse characterization asserted in the opening sentence: if $Y = \tilde{m}(X) + \tilde{e}$ for a Borel function $\tilde{m} : ℝ^{k} \to ℝ$ with $𝔼\vert Y\vert \lt \infty$, $𝔼\vert\tilde{e}\vert \lt \infty$, and $𝔼[\tilde{e} \mid X] = 0$ $ℙ$-a.s., then $𝔼\vert\tilde{m}(X)\vert \le 𝔼\vert Y\vert + 𝔼\vert\tilde{e}\vert \lt \infty$, so linearity and `Theorem 2.3` give $𝔼[Y \mid X] = 𝔼[\tilde{m}(X) \mid X] + 𝔼[\tilde{e} \mid X] = \tilde{m}(X) + 0 = \tilde{m}(X)$ $ℙ$-a.s. Second, record the strict three-tier hierarchy for centered errors ($𝔼[e] = 0$, assuming second moments for covariance): full independence ($e {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} X$) $\implies$ mean independence ($𝔼[e \mid X] = 0$ $ℙ$-a.s.) $\implies$ zero covariance ($𝔼[X e] = 0$), with both reverse implications strictly false: $e = X u$ for independent $X, u \sim \mathrm{N}(0, 1)$ satisfies $𝔼[e \mid X] = 0$ but $e {\mkern5mu\mathrlap{\mkern7mu\text{/}}\mathrlap{\bot}\mkern5mu\bot\mkern5mu} X$, while $e = X^{2} - 1$ for $X \sim \mathrm{N}(0, 1)$ satisfies $𝔼[e] = 𝔼[X e] = 0$ yet $𝔼[e \mid X] = X^{2} - 1 \ne 0$.

**Note.** Section 2.8 CEF Error. Source passage: Ch_02/Ch_02.md, lines 431-442; manuscript p. 23.

---

### Definition (2.9 intercept-only model)

**Depends on:** Definition (2.2 expectation), Definition (2.8 CEF error)

**Statement.**
A special case of the regression model is when there are no regressors $X$. In this case $m(X)=𝔼[Y]=\mu$, the unconditional expectation of $Y$. We can still write an equation for $Y$ in the regression format:

$$
    \begin{aligned}
    Y & =\mu+e \cr
    𝔼[e] & =0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Requires $𝔼\vert Y\vert \lt \infty$ so $\mu = 𝔼[Y] \in ℝ$ exists; in `Mathlib`'s $\text{sub-}\sigma$-algebra framework (`MeasureTheory.condExp_bot`), this is the exact specialization of $Y = 𝔼[Y \mid 𝒢] + e$ to the trivial $\sigma$-algebra $𝒢 = \lbrace\emptyset, \Omega\rbrace$ (generated by a constant regressor $X \equiv 1$), on which $𝔼[Y \mid \lbrace\emptyset, \Omega\rbrace] = 𝔼[Y] = \mu$ and $𝔼[e \mid \lbrace\emptyset, \Omega\rbrace] = 𝔼[e] = 0$.

**Note.** Section 2.9 Intercept-Only Model. Source passage: Ch_02/Ch_02.md, lines 453-460; manuscript p. 24.

---

### Definition (2.10 regression variance)

**Depends on:** Definition (2.8 CEF error)

**Statement.**
An important measure of the dispersion about the CEF function is the unconditional variance of the CEF error $e$. We write this as

$$
    \sigma^{2}=\mathop{\mathrm{var}}\nolimits[e]=𝔼\left[(e-𝔼[e])^{2}\right]=𝔼\left[e^{2}\right] .
$$

We can call $\sigma^{2}$ the **regression variance** or the variance of the regression error. The magnitude of $\sigma^{2}$ measures the amount of variation in $Y$ which is not "explained" or accounted for in the conditional expectation $𝔼[Y \mid X]$.

**Note (addendum).** Mathematical completion: Assumes $𝔼\vert Y\vert \lt \infty$ so $e = Y - m(X)$ exists with $𝔼[e] = 0$ (`Theorem 2.4` part 2, justifying $(e - 𝔼[e])^{2} = e^{2}$), and $\sigma^{2} = 𝔼[e^{2}] \in [0, \infty)$ is finite whenever $𝔼[Y^{2}] \lt \infty$ (`Theorem 2.5`), with $\sigma^{2} = 0$ if and only if $Y = m(X)$ $ℙ$-almost surely (`hansen_2022_probabilitystatistics :: Result (2.16 variance and degeneracy)`).

**Note.** Section 2.10 Regression Variance. Source passage: Ch_02/Ch_02.md, lines 466-470, 476-476; manuscript p. 24.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 2.5

**Depends on:** Definition (2.10 regression variance), Theorem 2.4

**Regime.** Population CEF error and finite second moment of Y.

**Delivers.** Finiteness of the regression variance.

**Statement.**
**Theorem 2.5** If $𝔼\left[Y^{2}\right]\lt\infty$ then $\sigma^{2}\lt\infty$.

**Proof.**
Theorem 2.4.3 implies the following simple but useful result.

**Note (addendum).** Mathematical completion: Explicitly, $𝔼[Y^{2}] \lt \infty$ first implies $𝔼\vert Y\vert \le (𝔼[Y^{2}])^{1/2} \lt \infty$ by `Result (Lyapunov's Inequality B.35)` so that $m(X) = 𝔼[Y \mid X]$ and $e = Y - m(X)$ exist (`Theorem 2.13`), after which `Theorem 2.4` part 3 at $r = 2$ gives $\sigma^{2} = 𝔼[e^{2}] \lt \infty$. Moreover, because $𝔼[m(X)^{2}] \le 𝔼[Y^{2}] \lt \infty$ (`Result (Conditional Expectation Inequality B.29)`) implies $𝔼\vert m(X)e\vert \le (𝔼[m(X)^{2}])^{1/2}(𝔼[e^{2}])^{1/2} \lt \infty$ (`Result (Cauchy-Schwarz Inequality B.32)`), `Theorem 2.4` part 4 gives $𝔼[m(X)e] = 0$ and hence the $L^{2}$-orthogonal contraction bound $\sigma^{2} = 𝔼[Y^{2}] - 𝔼[m(X)^{2}] = \mathop{\mathrm{var}}\nolimits[Y] - \mathop{\mathrm{var}}\nolimits[m(X)] \le \mathop{\mathrm{var}}\nolimits[Y] \le 𝔼[Y^{2}] \lt \infty$.

**Note.** The sentence immediately before the box invokes part 3 of the CEF error theorem. The printed reference “Theorem 2.4.3” denotes part 3 of Theorem 2.4. Section 2.10 Regression Variance. Source passage: Ch_02/Ch_02.md, lines 474-474; proof lines 472-472; manuscript p. 24.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L239-L247)

---

### Theorem 2.6

**Depends on:** Definition (2.10 regression variance), Theorem 2.2, Theorem 2.3, Theorem 2.1, Result (Conditional Jensen's Inequality B.28)

**Regime.** Population conditional expectations given nested conditioning sets (X1, then X1 and X2), with finite second moment of Y.

**Delivers.** Weak decrease of the unconditional CEF error variance as the conditioning information increases.

**Statement.**
**Theorem 2.6** If $𝔼\left[Y^{2}\right]\lt\infty$ then

$$
    \mathop{\mathrm{var}}\nolimits[Y] \geq \mathop{\mathrm{var}}\nolimits\left[Y-𝔼\left[Y \mid X _ {1}\right]\right] \geq \mathop{\mathrm{var}}\nolimits\left[Y-𝔼\left[Y \mid X _ {1}, X _ {2}\right]\right] .
$$

**Referenced equations:**

$$
    g(𝔼[Y \mid X]) \leq 𝔼[g(Y) \mid X] . \qquad (\text{B.28})
$$

**Proof.**
The assumption that $𝔼\left[Y^{2}\right]\lt\infty$ implies that all the conditional expectations below exist.

Using the law of iterated expectations (Theorem 2.2) $𝔼\left[Y \mid X _ {1}\right]=𝔼\left(𝔼\left[Y \mid X _ {1}, X _ {2}\right] \mid X _ {1}\right)$ and the conditional Jensen's inequality (B.28),

$$
    \left(𝔼\left[Y \mid X _ {1}\right]\right)^{2}=\left(𝔼\left(𝔼\left[Y \mid X _ {1}, X _ {2}\right] \mid X _ {1}\right)\right)^{2} \leq 𝔼\left[\left(𝔼\left[Y \mid X _ {1}, X _ {2}\right]\right)^{2} \mid X _ {1}\right] .
$$

Taking unconditional expectations, this implies

$$
    𝔼\left[\left(𝔼\left[Y \mid X _ {1}\right]\right)^{2}\right] \leq 𝔼\left[\left(𝔼\left[Y \mid X _ {1}, X _ {2}\right]\right)^{2}\right] .
$$

Similarly,

$$
    (𝔼[Y])^{2} \leq 𝔼\left[\left(𝔼\left[Y \mid X _ {1}\right]\right)^{2}\right] \leq 𝔼\left[\left(𝔼\left[Y \mid X _ {1}, X _ {2}\right]\right)^{2}\right] . \qquad (2.60)
$$

The variables $Y, 𝔼\left[Y \mid X _ {1}\right]$, and $𝔼\left[Y \mid X _ {1}, X _ {2}\right]$ all have the same expectation $𝔼[Y]$, so the inequality (2.60) implies that the variances are ranked monotonically:

$$
    0 \leq \mathop{\mathrm{var}}\nolimits\left(𝔼\left[Y \mid X _ {1}\right]\right) \leq \mathop{\mathrm{var}}\nolimits\left(𝔼\left[Y \mid X _ {1}, X _ {2}\right]\right) . \qquad (2.61)
$$

Define $e=Y-𝔼[Y \mid X]$ and $u=𝔼[Y \mid X]-\mu$ so that we have the decomposition $Y-\mu=e+u$. Notice $𝔼[e \mid X]=0$ and $u$ is a function of $X$. Thus by the conditioning theorem (Theorem 2.3), $𝔼[e u]=0$ so $e$ and $u$ are uncorrelated. It follows that

$$
    \mathop{\mathrm{var}}\nolimits[Y]=\mathop{\mathrm{var}}\nolimits[e]+\mathop{\mathrm{var}}\nolimits[u]=\mathop{\mathrm{var}}\nolimits[Y-𝔼[Y \mid X]]+\mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]] . \qquad (2.62)
$$

The monotonicity of the variances of the conditional expectation (2.61) applied to the variance decomposition (2.62) implies the reverse monotonicity of the variances of the differences, completing the proof.

**Note (addendum).** Mathematical completion: Three analytical verifications make the Section 2.33 proof completely rigorous in `Mathlib` (cf. Davidson (1994, Theorem 10.27)): (1) *Moment prerequisites*: $𝔼[Y^{2}] \lt \infty$ implies $𝔼\vert Y\vert \le (𝔼[Y^{2}])^{1/2} \lt \infty$ (`Result (Lyapunov's Inequality B.35)`), and `Result (Conditional Expectation Inequality B.29)` at $r = 2$ gives $𝔼[(𝔼[Y \mid X _ {1}])^{2}] \le 𝔼[Y^{2}] \lt \infty$ and $𝔼[(𝔼[Y \mid X _ {1}, X _ {2}])^{2}] \le 𝔼[Y^{2}] \lt \infty$, verifying both integrability hypotheses $𝔼\vert Z\vert \lt \infty$ and $𝔼[Z^{2}] \lt \infty$ required to apply `Result (Conditional Jensen's Inequality B.28)` with convex $g(z) = z^{2}$ to $Z := 𝔼[Y \mid X _ {1}, X _ {2}]$ (and unconditional Jensen `Result (Jensen's Inequality B.27)` for $(𝔼[Y])^{2} = (𝔼[𝔼[Y \mid X _ {1}]])^{2} \le 𝔼[(𝔼[Y \mid X _ {1}])^{2}]$). (2) *Product integrability in (2.62)*: For $e = Y - 𝔼[Y \mid X]$ and $u = 𝔼[Y \mid X] - \mu$, `Theorem 2.5` gives $𝔼[e^{2}] \lt \infty$ and $𝔼[u^{2}] = \mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]] \le 𝔼[Y^{2}] \lt \infty$, so `Result (Cauchy-Schwarz Inequality B.32)` yields $𝔼\vert eu\vert \le (𝔼[e^{2}])^{1/2}(𝔼[u^{2}])^{1/2} \lt \infty$, legitimizing `Theorem 2.4` part 4 (or the general `Theorem 2.3`) to obtain $𝔼[e u] = 0$; also $𝔼[Y - 𝔼[Y \mid X]] = 0$ implies $\mathop{\mathrm{var}}\nolimits[Y - 𝔼[Y \mid X]] = 𝔼[e^{2}]$. (3) *Equality conditions*: By $L^{2}$ orthogonality on nested $\text{sub-}\sigma$-algebras $\lbrace\emptyset, \Omega\rbrace \subseteq \sigma(X _ {1}) \subseteq \sigma(X _ {1}, X _ {2})$, $\mathop{\mathrm{var}}\nolimits[Y - 𝔼[Y \mid X _ {1}]] - \mathop{\mathrm{var}}\nolimits[Y - 𝔼[Y \mid X _ {1}, X _ {2}]] = 𝔼[(𝔼[Y \mid X _ {1}, X _ {2}] - 𝔼[Y \mid X _ {1}])^{2}] \ge 0$, so the second inequality holds with equality if and only if $𝔼[Y \mid X _ {1}, X _ {2}] = 𝔼[Y \mid X _ {1}]$ $ℙ$-almost surely, and the first holds with equality if and only if $𝔼[Y \mid X _ {1}] = 𝔼[Y]$ $ℙ$-almost surely.

**Note.** Section 2.10 Regression Variance. Source passage: Ch_02/Ch_02.md, lines 493-497; proof lines 1959-1991; manuscript p. 24.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L290-L307). Also: [`theorem_2_6_subalgebra_variance_decomp`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L707-L715), [`theorem_2_6_subalgebra_eq_iff`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L717-L756), [`theorem_2_6_eq_iff`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L758-L778)

---

### Definition (2.11 mean squared prediction error)

**Depends on:** none

**Statement.**
Suppose that given a random vector $X$ we want to predict or forecast $Y$. We can write any predictor as a function $g(X)$ of $X$. The (ex-post) prediction error is the realized difference $Y-g(X)$. A non-stochastic measure of the magnitude of the prediction error is the expectation of its square

$$
    𝔼\left[(Y-g(X))^{2}\right] . \qquad (2.10)
$$

We can define the best predictor as the function $g(X)$ which minimizes (2.10).

**Note (addendum).** Mathematical completion: Well-posedness of $𝔼[(Y - g(X))^{2}] \in [0, \infty]$ requires $g : ℝ^{k} \to ℝ$ to be Borel-measurable so that $Y - g(X)$ is an $ℱ$-measurable random variable and $(Y - g(X))^{2} \ge 0$ has a well-defined Lebesgue integral in $[0, \infty]$ (finite if and only if $Y - g(X) \in L^{2}(\Omega, ℱ, ℙ)$; under $𝔼[Y^{2}] \lt \infty$, `Result (Minkowski's Inequality B.34)` implies $𝔼[(Y - g(X))^{2}] \lt \infty \iff 𝔼[g(X)^{2}] \lt \infty$).

**Note.** Section 2.11 Best Predictor. Source passage: Ch_02/Ch_02.md, lines 505-511; manuscript p. 25.

---

### Theorem 2.7

**Depends on:** Definition (2.11 mean squared prediction error), Definition (2.5 conditional expectation function), Definition (2.8 CEF error), Theorem 2.4, Theorem 2.5

**Regime.** Population prediction given a random vector X, with finite second moment of Y.

**Delivers.** Minimum mean squared prediction error over predictors that are functions of X.

**Statement.**
**Theorem 2.7 Conditional Expectation as Best Predictor**
If $𝔼\left[Y^{2}\right]\lt\infty$, then for any predictor $g(X)$,

$$
    𝔼\left[(Y-g(X))^{2}\right] \geq 𝔼\left[(Y-m(X))^{2}\right]
$$

where $m(X)=𝔼[Y \mid X]$.

**Proof.**
To see this, note that the mean squared error of a predictor $g(X)$ is

$$
    \begin{aligned}
    𝔼\left[(Y-g(X))^{2}\right] & =𝔼\left[(e+m(X)-g(X))^{2}\right] \cr
    & =𝔼\left[e^{2}\right]+2 𝔼[e(m(X)-g(X))]+𝔼\left[(m(X)-g(X))^{2}\right] \cr
    & =𝔼\left[e^{2}\right]+𝔼\left[(m(X)-g(X))^{2}\right] \cr
    & \geq 𝔼\left[e^{2}\right] \cr
    & =𝔼\left[(Y-m(X))^{2}\right] .
    \end{aligned}
$$

The first equality makes the substitution $Y=m(X)+e$ and the third equality uses Theorem 2.4.4. The right-hand-side after the third equality is minimized by setting $g(X)=m(X)$, yielding the inequality in the fourth line. The minimum is finite under the assumption $𝔼\left[Y^{2}\right]\lt\infty$ as shown by Theorem 2.5.

**Note (addendum).** Mathematical completion (measurability, $L^{2}$-integrability guard in printed expansion, and uniqueness): Assume $𝔼[Y^{2}] \lt \infty$ (without finite second moment, e.g. $Y = X + \varepsilon$ with $\varepsilon \sim \mathrm{Cauchy}(0, 1)$ independent of $X$, $𝔼[(Y - g(X))^{2}] = +\infty$ for every Borel $g$ and $m(X)$ does not exist) and restrict "any predictor $g(X)$" to Borel-measurable $g : ℝ^{k} \to ℝ$ (`MeasureTheory.condExpL2` orthogonal projection onto $L^{2}(\Omega, \sigma(X), ℙ)$ in `Mathlib`; Bass (2024, Proposition 19.9 and Remark 19.11), Davidson (1994, Theorem 10.12)). Note a crucial integrability split in the printed proof: (1) If $𝔼[g(X)^{2}] = \infty$, then $𝔼[(Y - g(X))^{2}] = \infty$ (since $𝔼[Y^{2}] \lt \infty$ and $𝔼[(Y - g(X))^{2}] \lt \infty$ would imply $(𝔼[g(X)^{2}])^{1/2} \le (𝔼[Y^{2}])^{1/2} + (𝔼[(Y - g(X))^{2}])^{1/2} \lt \infty$ by `Result (Minkowski's Inequality B.34)`), so $𝔼[(Y - g(X))^{2}] = \infty \ge 𝔼[(Y - m(X))^{2}]$ holds immediately in $[0, \infty]$—whereas the printed algebraic expansion cannot be applied when $𝔼[g(X)^{2}] = \infty$ because $𝔼\vert e(m(X) - g(X))\vert$ need not be finite (violating the hypothesis of `Theorem 2.4` part 4). (2) If $𝔼[g(X)^{2}] \lt \infty$, then since $𝔼[m(X)^{2}] \le 𝔼[Y^{2}] \lt \infty$ (`Result (Conditional Expectation Inequality B.29)`) and $𝔼[e^{2}] \lt \infty$ (`Theorem 2.5`), we have $m(X) - g(X) \in L^{2}(ℙ)$ and `Result (Cauchy-Schwarz Inequality B.32)` gives $𝔼\vert e(m(X) - g(X))\vert \le (𝔼[e^{2}])^{1/2}(𝔼[(m(X) - g(X))^{2}])^{1/2} \lt \infty$, legitimizing `Theorem 2.4` part 4 to obtain $𝔼[e(m(X) - g(X))] = 0$ and the exact Pythagorean decomposition $𝔼[(Y - g(X))^{2}] = 𝔼[e^{2}] + 𝔼[(m(X) - g(X))^{2}] \ge 𝔼[e^{2}]$. Furthermore, equality $𝔼[(Y - g(X))^{2}] = 𝔼[(Y - m(X))^{2}]$ holds if and only if $𝔼[(m(X) - g(X))^{2}] = 0$, i.e., $g(X) = m(X)$ $ℙ$-almost surely.

**Note.** Section 2.11 expands the prediction loss immediately before the boxed theorem. The printed reference “Theorem 2.4.4” in the argument denotes part 4 of Theorem 2.4. Section 2.11 Best Predictor. Source passage: Ch_02/Ch_02.md, lines 530-537; proof lines 514-526; manuscript p. 25.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L311-L377). Also: [`theorem_2_7_pythagoras`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L782-L831), [`theorem_2_7_eq_iff`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L833-L882)

---

### Result (2.11 best constant predictor)

**Depends on:** Theorem 2.7, Definition (2.9 intercept-only model)

**Regime.** Population prediction by a constant, inherited: Theorem 2.7.

**Delivers.** The unconditional mean minimizes squared prediction loss in expectation.

**Statement.**
Theorem 2.7 shows that the best predictor for $Y$ (in the class of constants) is the unconditional mean $\mu=𝔼[Y]$ in the sense that the mean minimizes the mean squared prediction error.

**Proof.**
It may be helpful to consider this result in the context of the intercept-only model

$$
    \begin{aligned}
    Y & =\mu+e \cr
    𝔼[e] & =0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Requires $𝔼[Y^{2}] \lt \infty$ (inherited from `Theorem 2.7`; if $𝔼\vert Y\vert \lt \infty$ with $𝔼[Y^{2}] = \infty$, then $𝔼[(Y - c)^{2}] = +\infty$ for *every* $c \in ℝ$, so $\mu$ does not uniquely minimize $𝔼[(Y - c)^{2}]$). Under $𝔼[Y^{2}] \lt \infty$, either apply `Theorem 2.7` with constant conditioning variable $X \equiv 1$ (where Borel functions $g(1) = c \in ℝ$ are constants and $m(1) = 𝔼[Y] = \mu$), or expand directly for any $c \in ℝ$: $𝔼[(Y - c)^{2}] = 𝔼[((Y - \mu) + (\mu - c))^{2}] = \mathop{\mathrm{var}}\nolimits[Y] + 2(\mu - c)𝔼[Y - \mu] + (\mu - c)^{2} = \mathop{\mathrm{var}}\nolimits[Y] + (\mu - c)^{2} \ge \mathop{\mathrm{var}}\nolimits[Y]$, with equality if and only if $c = \mu$.

**Note.** Section 2.11 specializes Theorem 2.7 to its displayed intercept-only model and states the consequence immediately afterward. Section 2.11 Best Predictor. Source passage: Ch_02/Ch_02.md, lines 548-548; proof lines 539-546; manuscript p. 25.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L379-L413)

---

[Next part](part_02.md)
