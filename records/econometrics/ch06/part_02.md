[Econometrics: records](../README.md) / [`ch06`](../ch06.md) / part 2 of 2

### Theorem 6.8

**Depends on:** Definition 6.2

**Regime.** A distributional limit for the square-root-n estimation error and continuous differentiability near the parameter. No moment condition.

**Delivers.** First-order distributional limit for the transformed estimator and its covariance when the input limit is normal.

**Statement.**
**Theorem 6.8 Delta Method**. Let $\mu \in ℝ^{k}$ and $g(u): ℝ^{k} \rightarrow ℝ^{q}$. If $\sqrt{n}(\widehat{\mu}-\mu) \xrightarrow[d]{ } \xi$, where $g(u)$ is continuously differentiable in a neighborhood of $\mu$, then as $n \rightarrow$ $\infty$

$$
    \sqrt{n}(g(\widehat{\mu})-g(\mu)) \underset{d}{\longrightarrow} 𝑮^{\prime} \xi \qquad (6.4)
$$

where $𝑮(u)=\frac{\partial}{\partial u} g(u)^{\prime}$ and $𝑮=𝑮(\mu)$. In particular, if $\xi \sim \mathrm{N}(0, 𝑽)$ then as $n \rightarrow \infty$

$$
    \sqrt{n}(g(\widehat{\mu})-g(\mu)) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑮^{\prime} 𝑽 𝑮\right) . \qquad (6.5)
$$

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (sharp differentiability and omitted proof of Delta Method): Let $\mu \in U \subseteq ℝ^{k}$ ($U$ open, $k, q \ge 1$), let $\widehat{\mu} = \widehat{\mu} _ {n}$ and $\xi$ be $ℝ^{k}$-valued random vectors, and let $g : U \to ℝ^{q}$ (extended Borel-measurably outside $U$ if $U \subsetneq ℝ^{k}$) have transposed Jacobian $𝑮(u) = \frac{\partial}{\partial u}g(u)^{\prime} \in ℝ^{k \times q}$ with $(a, j)$ entry $\partial g _ {j}(u)/\partial u _ {a}$, so $𝑮^{\prime} = Dg(\mu) \in ℝ^{q \times k}$. Continuous differentiability on an open neighborhood $U$ of $\mu$ can be weakened to total (Fréchet) differentiability of $g$ at the single point $\mu$, i.e., $g(\mu + h) - g(\mu) - 𝑮^{\prime}h = o(\Vert h\Vert)$ as $h \to 0$ (van der Vaart (1998, Theorem 3.1), which holds whenever partial derivatives exist near $\mu$ and are continuous at $\mu$ alone), whereas existence of partial derivatives at $\mu$ alone fails: for $g(u _ {1}, u _ {2}) = u _ {1}^{2}u _ {2}/(u _ {1}^{2} + u _ {2}^{2})$ ($g(0) = 0$) and $\sqrt{n}\widehat{\mu} _ {n} = \xi \sim \mathrm{N}(0, 𝑰 _ {2})$, $𝑮(0) = 𝟎$ yet $\sqrt{n}g(\widehat{\mu} _ {n}) = \xi _ {1}^{2}\xi _ {2}/(\xi _ {1}^{2} + \xi _ {2}^{2}) \overset{d\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 0$. *Proof* (cf. `hansen_2022_probabilitystatistics :: Theorem 8.8`): Since $\sqrt{n}(\widehat{\mu} _ {n} - \mu) \xrightarrow{d} \xi$ and $n^{-1/2} \to 0$, Slutsky's lemma (`hansen_2022_probabilitystatistics :: Theorem 8.7`) gives $\widehat{\mu} _ {n} - \mu = n^{-1/2}\sqrt{n}(\widehat{\mu} _ {n} - \mu) \xrightarrow{p} 0$, so $ℙ[\widehat{\mu} _ {n} \in B(\mu, r _ {0})] \to 1$ for any open ball $B(\mu, r _ {0}) \subseteq U$. Under $g \in C^{1}(B(\mu, r _ {0}))$, applying the scalar Mean Value Theorem row-by-row on $\lbrace\widehat{\mu} _ {n} \in B(\mu, r _ {0})\rbrace$ gives $g _ {j}(\widehat{\mu} _ {n}) - g _ {j}(\mu) = \nabla g _ {j}(\mu _ {n,j}^{\ast})^{\prime}(\widehat{\mu} _ {n} - \mu)$ at distinct segment points $\mu _ {n,j}^{\ast}$ ($1 \le j \le q$) with $\Vert\mu _ {n,j}^{\ast} - \mu\Vert \le \Vert\widehat{\mu} _ {n} - \mu\Vert \xrightarrow{p} 0$, stacking to $\sqrt{n}(g(\widehat{\mu} _ {n}) - g(\mu)) = (𝑮 + 𝑨 _ {n})^{\prime}\sqrt{n}(\widehat{\mu} _ {n} - \mu)$ where $\Vert 𝑨 _ {n}\Vert \le \sum _ {j=1}^{q}\sup _ {\Vert v-\mu\Vert \le \Vert\widehat{\mu} _ {n}-\mu\Vert}\Vert\nabla g _ {j}(v) - \nabla g _ {j}(\mu)\Vert \xrightarrow{p} 0$ by `Theorem 6.6`. Equivalently and measurably under Fréchet differentiability at $\mu$ alone, define $R : ℝ^{k} \to ℝ^{q}$ by $R(0) = 0$, $R(h) = \Vert h\Vert^{-1}(g(\mu + h) - g(\mu) - 𝑮^{\prime}h)$ for $h \in (U - \mu) \setminus \lbrace0\rbrace$, and $R(h) = 0$ otherwise; $R$ is continuous at ${0}$, so `Theorem 6.6` gives $R(\widehat{\mu} _ {n} - \mu) \xrightarrow{p} 0$, and on $\lbrace\widehat{\mu} _ {n} \in U\rbrace$ (probability ${1} - o(1){}$), $\sqrt{n}(g(\widehat{\mu} _ {n}) - g(\mu)) = 𝑮^{\prime}\sqrt{n}(\widehat{\mu} _ {n} - \mu) + \Vert\sqrt{n}(\widehat{\mu} _ {n} - \mu)\Vert\thinspace R(\widehat{\mu} _ {n} - \mu) \xrightarrow{d} 𝑮^{\prime}\xi + \Vert\xi\Vert \cdot 0 = 𝑮^{\prime}\xi$ by `Theorem 6.7` and Slutsky's lemma, proving (6.4). When $\xi \sim \mathrm{N}(0, 𝑽)$ ($𝑽 \ge 0$), `hansen_2022_probabilitystatistics :: Theorem 5.15` gives $𝑮^{\prime}\xi \sim \mathrm{N}(0, 𝑮^{\prime}𝑽𝑮)$, proving (6.5) (including singular or zero $𝑮^{\prime}𝑽𝑮$).

**Note.** Section 6.5 Continuous Mapping Theorem and Delta Method. Source passage: Ch_06/Ch_06.md, lines 95-105; manuscript p. 159.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L390-L413)

---

### Definition (6.6 smooth function model)

**Depends on:** none

**Statement.**
The smooth function model is $\theta=g(\mu)$ where $\mu=𝔼[h(Y)]$ and $g(\mu)$ is smooth in a suitable sense.

**Note.** Section 6.6 Smooth Function Model. Source passage: Ch_06/Ch_06.md, lines 109-109; manuscript p. 159.

---

### Definition (6.6 plug-in estimator)

**Depends on:** Definition (6.6 smooth function model)

**Statement.**
The parameter $\theta=g(\mu)$ is not a population moment so it does not have a direct moment estimator. Instead, it is common to use a **plug-in estimator** formed by replacing the unknown $\mu$ with its point estimator $\widehat{\mu}$ and then “plugging” this into the expression for $\theta$. The first step is the sample mean $\widehat{\mu}=n^{-1} \sum _ {i=1}^{n} h\left(Y _ {i}\right)$. The second step is the transformation $\widehat{\theta}=g(\widehat{\mu})$. The hat “^” indicates that $\widehat{\theta}$ is a sample estimator of $\theta$.

**Note (addendum).** Mathematical completion: Finite-sample well-posedness and measurability of $\widehat{\mu} = n^{-1}\sum _ {i=1}^{n} h(Y _ {i})$ and $\widehat{\theta} = g(\widehat{\mu})$ require $h : ℝ^{m} \to ℝ^{k}$ to be Borel measurable (with $𝔼\Vert h(Y)\Vert \lt \infty$ so $\mu = 𝔼[h(Y)]$ exists) and require specifying $g$ outside its natural domain when $g : U \to ℝ^{q}$ is defined only on an open subset $U \subsetneq ℝ^{k}$ containing $\mu$: for example, in least squares $\widehat{\beta} = (\frac{1}{n}\sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime})^{-1}(\frac{1}{n}\sum _ {i=1}^{n} X _ {i}Y _ {i})$, the sample design average can be singular with positive probability at finite $n$, so in Lean 4 / `Mathlib` one extends $g$ Borel-measurably to $ℝ^{k}$ (matching `Matrix.inv` returning ${0}$ on singular matrices), leaving asymptotic limits in `Theorem 6.9` and `Theorem 6.10` unchanged because $ℙ[\widehat{\mu} \in U] \to 1$ whenever $\widehat{\mu} \xrightarrow{p} \mu \in U$.

**Note.** The same paragraph gives sample variances and least squares as applications of the model. Section 6.6 Smooth Function Model. Source passage: Ch_06/Ch_06.md, lines 111-111; manuscript p. 159.

---

### Theorem 6.9

**Depends on:** Definition (6.6 plug-in estimator), Definition 6.3, Definition 6.1

**Regime.** i.i.d. random vectors, integrable norm of h(Y) and continuity of g at the population moment.

**Delivers.** Consistency of the smooth-function plug-in estimator.

**Statement.**
**Theorem 6.9** If $Y _ {i} \in ℝ^{m}$ are i.i.d., $h(u): ℝ^{m} \rightarrow ℝ^{k}, 𝔼\Vert h(Y)\Vert\lt\infty$, and $g(u)$ : $ℝ^{k} \rightarrow ℝ^{q}$ is continuous at $\mu$, then $\widehat{\theta} \xrightarrow[p]{ } \theta$ as $n \rightarrow \infty$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (regularity conditions and omitted proof): Assume $(Y _ {i}) _ {i \ge 1}$ are i.i.d. Borel-measurable $ℝ^{m}$-valued random vectors ($m, k, q \ge 1$), $h : ℝ^{m} \to ℝ^{k}$ is Borel measurable with $𝔼\Vert h(Y)\Vert \lt \infty$, and $g : ℝ^{k} \to ℝ^{q}$ is Borel measurable and continuous at $\mu := 𝔼[h(Y)]$ (if $g$ is initially defined on an open neighborhood $U \subseteq ℝ^{k}$ of $\mu$, extend $g$ Borel-measurably outside $U$; continuity at $\mu$ cannot be omitted, since for $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $h(y) = y$, and $g(u) = \mathbb{1}\lbrace u \gt 0\rbrace$, $\widehat{\theta} = \mathbb{1}\lbrace\bar{Y} \gt 0\rbrace \sim \mathrm{Bernoulli}(1/2) \overset{p\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 0 = \theta$). *Proof* (cf. `hansen_2022_probabilitystatistics :: Theorem 7.8`): By `Theorem 6.2`, $\widehat{\mu} = n^{-1}\sum _ {i=1}^{n} h(Y _ {i}) \xrightarrow{p} \mu = 𝔼[h(Y)]$ as $n \to \infty$. Since $\mu \in ℝ^{k}$ is deterministic and $g$ is Borel measurable and continuous at $\mu$, `Theorem 6.6` applied to $\widehat{\mu} \xrightarrow{p} \mu$ yields $\widehat{\theta} = g(\widehat{\mu}) \xrightarrow{p} g(\mu) = \theta$, establishing consistency under `Definition 6.3`.

**Note.** Section 6.6 Smooth Function Model. Source passage: Ch_06/Ch_06.md, lines 114-114; manuscript p. 159.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L415-L429)

---

### Theorem 6.10

**Depends on:** Definition (6.6 plug-in estimator), Definition 6.2

**Regime.** i.i.d. random vectors, finite second moment of h(Y) and a derivative of g continuous in a neighborhood of the population moment.

**Delivers.** Asymptotic normality of the plug-in estimator with the covariance matrix given in the statement.

**Statement.**
**Theorem 6.10** If $Y _ {i} \in ℝ^{m}$ are i.i.d., $h(u): ℝ^{m} \rightarrow ℝ^{k}, 𝔼\Vert h(Y)\Vert^{2}\lt\infty, g(u): ℝ^{k} \rightarrow$ $ℝ^{q}$, and $𝑮(u)=\frac{\partial}{\partial u} g(u)^{\prime}$ is continuous in a neighborhood of $\mu$, then as $n \rightarrow \infty$

$$
    \sqrt{n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right)
$$

where $𝑽 _ {\theta}=𝑮^{\prime} 𝑽 𝑮, 𝑽=𝔼\left[(h(Y)-\mu)(h(Y)-\mu)^{\prime}\right]$, and $𝑮=𝑮(\mu)$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (regularity conditions and omitted proof): Assume $(Y _ {i}) _ {i \ge 1}$ are i.i.d. Borel-measurable $ℝ^{m}$-valued random vectors ($m, k, q \ge 1$), $h : ℝ^{m} \to ℝ^{k}$ is Borel measurable with $𝔼\Vert h(Y)\Vert^{2} \lt \infty$, and $g : U \to ℝ^{q}$ (extended Borel-measurably outside the open neighborhood $U \subseteq ℝ^{k}$ of $\mu := 𝔼[h(Y)]$) has continuous transposed Jacobian $𝑮(u) = \frac{\partial}{\partial u}g(u)^{\prime} \in ℝ^{k \times q}$ on $U$—or, more generally, is Fréchet differentiable at $\mu \in U$ (differentiability at $\mu$ cannot be weakened to Lipschitz continuity: for $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $h(y) = y$ so $\mu = 0$, and $g(u) = \vert u\vert$, $\sqrt{n}(\widehat{\theta} - \theta) = \vert\sqrt{n}\bar{Y}\vert \sim \vert\mathrm{N}(0, 1)\vert$ is folded normal rather than centered Gaussian). *Proof* (cf. `hansen_2022_probabilitystatistics :: Theorem 8.9`): Set $W _ {i} := h(Y _ {i}) \in ℝ^{k}$ ($i \ge 1$). Because $h$ is Borel measurable and $(Y _ {i}) _ {i \ge 1}$ are i.i.d., $(W _ {i}) _ {i \ge 1}$ are i.i.d. in $ℝ^{k}$ with $𝔼\Vert W _ {1}\Vert^{2} = 𝔼\Vert h(Y)\Vert^{2} \lt \infty$, so $\mu = 𝔼[W _ {1}] \in ℝ^{k}$ and $𝑽 = 𝔼[(W _ {1} - \mu)(W _ {1} - \mu)^{\prime}] \in ℝ^{k \times k}$ are finite ($𝑽 \ge 0$). By `Theorem 6.3`, $\sqrt{n}(\widehat{\mu} - \mu) = \sqrt{n}(\bar{W} - \mu) \xrightarrow{d} \xi \sim \mathrm{N}(0, 𝑽)$. Applying `Theorem 6.8` (equation (6.5)) to $g$ at $\mu$ yields $\sqrt{n}(\widehat{\theta} - \theta) = \sqrt{n}(g(\widehat{\mu}) - g(\mu)) \xrightarrow{d} \mathrm{N}(0, 𝑮^{\prime}𝑽𝑮) = \mathrm{N}(0, 𝑽 _ {\theta})$, where $𝑽 _ {\theta} \ge 0$ is symmetric positive semidefinite (and strictly positive definite iff $\mathop{\mathrm{rank}}\nolimits(𝑽^{1/2}𝑮) = q$).

**Note.** Section 6.6 Smooth Function Model. Source passage: Ch_06/Ch_06.md, lines 116-122; manuscript p. 159.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L431-L457)

---

### Definition (6.7 little o in probability)

**Depends on:** Definition 6.1

**Statement.**
Let $Z _ {n}$ and $a _ {n}, n=1,2, \ldots$ be sequences of random variables and constants. The notation

$$
    Z _ {n}=o _ {p}(1)
$$

(“small oh-P-one”) means that $Z _ {n} \xrightarrow[p]{ } 0$ as $n \rightarrow \infty$. We also write

$$
    Z _ {n}=o _ {p}\left(a _ {n}\right)
$$

if $a _ {n}^{-1} Z _ {n}=o _ {p}(1)$.

**Note (addendum).** Mathematical completion: Defining $Z _ {n} = o _ {p}(a _ {n})$ via the ratio $a _ {n}^{-1}Z _ {n} = o _ {p}(1)$ implicitly requires the deterministic rate sequence to satisfy $a _ {n} \ne 0$ (customarily $a _ {n} \gt 0$) for all $n \ge 1$ (or for all $n \ge N _ {0}$); in `Mathlib`, the division-free formulation $\forall \delta \gt 0,\thinspace \lim _ {n \to \infty} ℙ[\Vert Z _ {n}\Vert \gt \delta \vert a _ {n}\vert] = 0$ avoids dividing by $a _ {n}$ and extends simultaneously to random vectors or matrices $Z _ {n} \in ℝ^{k}$ via the Euclidean/Frobenius norm $\Vert Z _ {n}\Vert$ (cf. `hansen_2022_probabilitystatistics :: Definition (8.14 little o in probability)`). Note also that the `=` sign in $Z _ {n} = o _ {p}(a _ {n})$ is asymmetric set-membership notation ($Z _ {n} \in o _ {p}(a _ {n}){}$).

**Note.** Section 6.7 Stochastic Order Symbols. Source passage: Ch_06/Ch_06.md, lines 130-142; manuscript p. 160.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (6.7 big O in probability)

**Depends on:** none

**Statement.**
Similarly, the notation $Z _ {n}=O _ {p}(1)$ (“big oh-P-one”) means that $Z _ {n}$ is bounded in probability. Precisely, for any ${\epsilon\gt0}$ there is a constant $M _ {\epsilon}\lt\infty$ such that

$$
    \limsup _ {n \rightarrow \infty} ℙ\left[\left\vert Z _ {n}\right\vert\gt M _ {\epsilon}\right] \leq \epsilon .
$$

Furthermore, we write

$$
    Z _ {n}=O _ {p}\left(a _ {n}\right)
$$

if $a _ {n}^{-1} Z _ {n}=O _ {p}(1)$.

**Note (addendum).** Mathematical completion: Defining $Z _ {n} = O _ {p}(a _ {n})$ via $a _ {n}^{-1}Z _ {n} = O _ {p}(1)$ requires $a _ {n} \ne 0$ (customarily $a _ {n} \gt 0$) for all sufficiently large $n$ (or, without division, $\forall \epsilon \gt 0,\thinspace \exists M _ {\epsilon} \lt \infty,\thinspace \limsup _ {n \to \infty} ℙ[\Vert Z _ {n}\Vert \gt M _ {\epsilon}\vert a _ {n}\vert] \le \epsilon$), and when $Z _ {n} \in ℝ^{k}$ is a random vector or matrix (as in `Theorem 6.11`), $\vert Z _ {n}\vert$ is replaced by the Euclidean/Frobenius norm $\Vert Z _ {n}\Vert$. When every $Z _ {n}$ is finite almost surely ($ℙ[\Vert Z _ {n}\Vert \lt \infty] = 1$ for all $n \ge 1$), this $\limsup _ {n \to \infty}$ definition is equivalent to uniform tightness ($\forall \epsilon \gt 0,\thinspace \exists M _ {\epsilon}^{\ast} \lt \infty,\thinspace \sup _ {n \ge 1} ℙ[\Vert Z _ {n}\Vert \gt M _ {\epsilon}^{\ast}] \le \epsilon$), because any finitely many initial indices $1 \le n \lt N _ {\epsilon}$ are controlled via $\lim _ {M \to \infty} ℙ[\Vert Z _ {n}\Vert \gt M] = 0$; in particular, every distributionally convergent sequence $Z _ {n} \xrightarrow{d} Z$ in $ℝ^{k}$ satisfies $Z _ {n} = O _ {p}(1)$ (`hansen_2022_probabilitystatistics :: Definition (8.14 boundedness in probability)` and `hansen_2022_probabilitystatistics :: Result (8.14 distributional convergence implies stochastic boundedness)`; Prokhorov's Theorem in Billingsley (1999, Theorem 5.2)).

**Note.** At the start of Section 6.7, Hansen specifies that Zₙ are random variables and aₙ are constants. Section 6.7 Stochastic Order Symbols. Source passage: Ch_06/Ch_06.md, lines 144-156; manuscript p. 160.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (6.7 comparison of stochastic orders)

**Depends on:** Definition (6.7 little o in probability), Definition (6.7 big O in probability)

**Regime.** Sequences of random variables with deterministic rates. For the change of rate, aₙ/bₙ tends to zero. No moment condition.

**Delivers.** Stochastic small o of one implies stochastic big O of one, and a larger comparison rate converts big O into small o.

**Statement.**
$O _ {p}(1)$ is weaker than $o _ {p}(1)$ in the sense that $Z _ {n}=o _ {p}(1)$ implies $Z _ {n}=O _ {p}(1)$ but not the reverse. However, if $Z _ {n}=O _ {p}\left(a _ {n}\right)$ then $Z _ {n}=o _ {p}\left(b _ {n}\right)$ for any $b _ {n}$ such that $a _ {n} / b _ {n} \rightarrow 0$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (rate guards and omitted proofs): Let $(Z _ {n}) _ {n \ge 1}$ take values in $ℝ^{k}$ ($k \ge 1$, with norm $\Vert Z _ {n}\Vert$), and in the rate-change assertion assume the deterministic sequences satisfy $a _ {n} \ne 0$ and $b _ {n} \ne 0$ for all sufficiently large $n$ so that $a _ {n}^{-1}Z _ {n}$, $b _ {n}^{-1}Z _ {n}$, and $a _ {n}/b _ {n}$ are well-defined (cf. `hansen_2022_probabilitystatistics :: Result (8.14 comparison of stochastic orders)`). (1) $Z _ {n} = o _ {p}(1) \implies Z _ {n} = O _ {p}(1)$: If $\lim _ {n \to \infty} ℙ[\Vert Z _ {n}\Vert \gt \delta] = 0$ for all ${\delta \gt 0}$, then for any ${\epsilon \gt 0}$ setting $M _ {\epsilon} := 1$ gives $\limsup _ {n \to \infty} ℙ[\Vert Z _ {n}\Vert \gt M _ {\epsilon}] = \lim _ {n \to \infty} ℙ[\Vert Z _ {n}\Vert \gt 1] = 0 \le \epsilon$. (2) *Failure of converse*: Deterministic $Z _ {n} \equiv 1$ satisfies $ℙ[\vert Z _ {n}\vert \gt 1] = 0$ ($Z _ {n} = O _ {p}(1){}$), yet $ℙ[\vert Z _ {n}\vert \gt 1/2] = 1 \not\to 0$ ($Z _ {n} \ne o _ {p}(1){}$). (3) $Z _ {n} = O _ {p}(a _ {n})$ *and* $a _ {n}/b _ {n} \to 0 \implies Z _ {n} = o _ {p}(b _ {n})$: Fix ${\delta \gt 0}$ and ${\epsilon \gt 0}$. Choose $M _ {\epsilon} \in (0, \infty)$ such that $\limsup _ {n \to \infty} ℙ[\Vert a _ {n}^{-1}Z _ {n}\Vert \gt M _ {\epsilon}] \le \epsilon$, and choose $N \in ℕ$ such that $a _ {n} \ne 0$, $b _ {n} \ne 0$, and $M _ {\epsilon}\vert a _ {n}/b _ {n}\vert \le \delta$ for all $n \ge N$. Then for all $n \ge N$, $\lbrace\Vert b _ {n}^{-1}Z _ {n}\Vert \gt \delta\rbrace = \lbrace\vert a _ {n}/b _ {n}\vert\thinspace\Vert a _ {n}^{-1}Z _ {n}\Vert \gt \delta\rbrace \subseteq \lbrace\Vert a _ {n}^{-1}Z _ {n}\Vert \gt M _ {\epsilon}\rbrace$, so $\limsup _ {n \to \infty} ℙ[\Vert b _ {n}^{-1}Z _ {n}\Vert \gt \delta] \le \epsilon$; since ${\epsilon \gt 0}$ is arbitrary, $\lim _ {n \to \infty} ℙ[\Vert b _ {n}^{-1}Z _ {n}\Vert \gt \delta] = 0$ for every ${\delta \gt 0}$, proving $Z _ {n} = o _ {p}(b _ {n})$.

**Note.** Section 6.7 Stochastic Order Symbols. Source passage: Ch_06/Ch_06.md, lines 158-158; manuscript p. 160.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L461-L474). Also: [`result_6_7_comparison_stochastic_orders_ne`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L476-L487), [`result_6_7_comparison_stochastic_orders_converse_false`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L489-L496)

---

### Theorem 6.11

**Depends on:** Definition (6.7 little o in probability), Definition (6.7 big O in probability)

**Regime.** Random vectors with a moment of positive order δ satisfying the stated deterministic big O or little o rate.

**Delivers.** A stochastic big O or little o bound at the corresponding rate raised to the power 1/δ.

**Statement.**
**Theorem 6.11** If $Z _ {n}$ is a random vector which satisfies $𝔼\left\Vert Z _ {n}\right\Vert^{\delta}=O\left(a _ {n}\right)$ for some sequence $a _ {n}$ and ${\delta\gt0}$, then $Z _ {n}=O _ {p}\left(a _ {n}^{1 / \delta}\right)$. Similarly, $𝔼\left\Vert Z _ {n}\right\Vert^{\delta}=o\left(a _ {n}\right)$ implies $Z _ {n}=o _ {p}\left(a _ {n}^{1 / \delta}\right)$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (positivity guard and omitted Markov-inequality proof): Let $(Z _ {n}) _ {n \ge 1}$ be Borel-measurable $ℝ^{k}$-valued random vectors ($k \ge 1$), ${\delta \gt 0}$, and $(a _ {n}) _ {n \ge 1}$ a deterministic real sequence satisfying $a _ {n} \gt 0$ for all $n \ge 1$ (or for all $n \ge N _ {0}$) so that $a _ {n}^{1/\delta} \gt 0$ and $a _ {n}^{-1/\delta} \gt 0$ are well-defined real powers for arbitrary ${\delta \gt 0}$ (where deterministic $x _ {n} = O(a _ {n})$ means $\limsup _ {n \to \infty} a _ {n}^{-1}\vert x _ {n}\vert \lt \infty$ and $x _ {n} = o(a _ {n})$ means $\lim _ {n \to \infty} a _ {n}^{-1}x _ {n} = 0$, as in `hansen_2022_probabilitystatistics :: Definition (8.14 deterministic order symbols)`; note that ${\delta \gt 0}$ cannot be relaxed to $\delta = 0$, where $𝔼\Vert Z _ {n}\Vert^{0} = 1$ gives no tail bound and $1/\delta$ is undefined). For any $t \gt 0$, strict monotonicity of $u \mapsto u^{\delta}$ on $[0, \infty)$ gives $\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt t\rbrace = \mathbb{1}\lbrace\Vert Z _ {n}\Vert^{\delta} \gt t^{\delta}\rbrace \le t^{-\delta}\Vert Z _ {n}\Vert^{\delta}$, whence taking expectations yields Markov's bound $ℙ[\Vert Z _ {n}\Vert \gt t] \le t^{-\delta}𝔼\Vert Z _ {n}\Vert^{\delta}$ (`hansen_2022_probabilitystatistics :: Theorem 7.3`). (1) *Big-*$O$ *claim* (`hansen_2022_probabilitystatistics :: Theorem 8.12`): If $𝔼\Vert Z _ {n}\Vert^{\delta} = O(a _ {n})$, there exist $C \in (0, \infty)$ and $N _ {0} \in ℕ$ such that $a _ {n} \gt 0$ and $𝔼\Vert Z _ {n}\Vert^{\delta} \le Ca _ {n}$ for all $n \ge N _ {0}$. Given ${\epsilon \gt 0}$, set $M _ {\epsilon} := (C/\epsilon)^{1/\delta} \gt 0$; for $n \ge N _ {0}$, Markov's bound at $t = M _ {\epsilon}a _ {n}^{1/\delta} \gt 0$ gives $ℙ[\Vert a _ {n}^{-1/\delta}Z _ {n}\Vert \gt M _ {\epsilon}] = ℙ[\Vert Z _ {n}\Vert \gt M _ {\epsilon}a _ {n}^{1/\delta}] \le (M _ {\epsilon}^{\delta}a _ {n})^{-1}𝔼\Vert Z _ {n}\Vert^{\delta} \le \epsilon$, so $\limsup _ {n \to \infty} ℙ[\Vert a _ {n}^{-1/\delta}Z _ {n}\Vert \gt M _ {\epsilon}] \le \epsilon$ and $Z _ {n} = O _ {p}(a _ {n}^{1/\delta})$. (2) *Little-*$o$ *claim*: If $𝔼\Vert Z _ {n}\Vert^{\delta} = o(a _ {n})$, then for any ${\eta \gt 0}$ and $n \ge N _ {0}$, Markov's bound at $t = \eta a _ {n}^{1/\delta} \gt 0$ gives $0 \le ℙ[\Vert a _ {n}^{-1/\delta}Z _ {n}\Vert \gt \eta] \le \eta^{-\delta}a _ {n}^{-1}𝔼\Vert Z _ {n}\Vert^{\delta} \to 0$, proving $Z _ {n} = o _ {p}(a _ {n}^{1/\delta})$.

**Note.** Section 6.7 Stochastic Order Symbols. Source passage: Ch_06/Ch_06.md, lines 162-162; manuscript p. 160.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L498-L513)

---

### Result (6.7 stochastic order arithmetic)

**Depends on:** Definition (6.7 little o in probability), Definition (6.7 big O in probability), Theorem 6.6

**Regime.** Random sequences of the indicated stochastic orders. No moment condition.

**Delivers.** Six order rules for sums and products of terms that vanish in probability or are bounded in probability.

**Statement.**

$$
    \begin{aligned}
    o _ {p}(1)+o _ {p}(1) & =o _ {p}(1) \cr
    o _ {p}(1)+O _ {p}(1) & =O _ {p}(1) \cr
    O _ {p}(1)+O _ {p}(1) & =O _ {p}(1) \cr
    o _ {p}(1) o _ {p}(1) & =o _ {p}(1) \cr
    o _ {p}(1) O _ {p}(1) & =o _ {p}(1) \cr
    O _ {p}(1) O _ {p}(1) & =O _ {p}(1) .
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "There are many simple rules for manipulating $o _ {p}(1)$ and $O _ {p}(1)$ sequences which can be deduced from the continuous mapping theorem."

**Note (addendum).** Mathematical completion (valid union-bound proofs of all six rules): Assume for each $n \ge 1$ that the paired random sequences $X _ {n}, Y _ {n}$ live on a common probability space $(\Omega _ {n}, ℱ _ {n}, ℙ _ {n})$ with conformable dimensions and submultiplicative norms ($\Vert X _ {n} + Y _ {n}\Vert \le \Vert X _ {n}\Vert + \Vert Y _ {n}\Vert$, $\Vert X _ {n}Y _ {n}\Vert \le \Vert X _ {n}\Vert\thinspace\Vert Y _ {n}\Vert$). Contrary to the preceding prose remark, the four rules involving $O _ {p}(1)$ cannot be deduced directly from `Theorem 6.6` or `Theorem 6.7` because an $O _ {p}(1)$ sequence need not converge in probability or in distribution (e.g., $Y _ {n} = (-1)^{n}$). Instead, all six follow directly from union bounds (cf. `hansen_2022_probabilitystatistics :: Result (8.14 sums and products of stochastic orders)`): (1) *Sums and products of* $O _ {p}(1)$: Given $X _ {n} = O _ {p}(1)$, $Y _ {n} = O _ {p}(1)$, and ${\epsilon \gt 0}$, pick $M _ {1}, M _ {2} \in (0, \infty)$ with $\limsup _ {n \to \infty} ℙ[\Vert X _ {n}\Vert \gt M _ {1}] \le \epsilon/2$ and $\limsup _ {n \to \infty} ℙ[\Vert Y _ {n}\Vert \gt M _ {2}] \le \epsilon/2$; since $\lbrace\Vert X _ {n} + Y _ {n}\Vert \gt M _ {1} + M _ {2}\rbrace$ and $\lbrace\Vert X _ {n}Y _ {n}\Vert \gt M _ {1}M _ {2}\rbrace$ are subsets of $\lbrace\Vert X _ {n}\Vert \gt M _ {1}\rbrace \cup \lbrace\Vert Y _ {n}\Vert \gt M _ {2}\rbrace$, subadditivity gives $\limsup _ {n \to \infty} ℙ[\Vert X _ {n} + Y _ {n}\Vert \gt M _ {1} + M _ {2}] \le \epsilon$ and $\limsup _ {n \to \infty} ℙ[\Vert X _ {n}Y _ {n}\Vert \gt M _ {1}M _ {2}] \le \epsilon$, proving $O _ {p}(1) + O _ {p}(1) = O _ {p}(1)$ and $O _ {p}(1)O _ {p}(1) = O _ {p}(1)$. (2) $o _ {p}(1) + O _ {p}(1) = O _ {p}(1)$: Immediate from $o _ {p}(1) \subseteq O _ {p}(1)$ (`Result (6.7 comparison of stochastic orders)`) and $O _ {p}(1) + O _ {p}(1) = O _ {p}(1)$. (3) $o _ {p}(1)O _ {p}(1) = o _ {p}(1)$: Given $X _ {n} = o _ {p}(1)$, $Y _ {n} = O _ {p}(1)$, and ${\delta, \epsilon \gt 0}$, pick $M _ {\epsilon} \in (0, \infty)$ with $\limsup _ {n \to \infty} ℙ[\Vert Y _ {n}\Vert \gt M _ {\epsilon}] \le \epsilon$; from $\lbrace\Vert X _ {n}Y _ {n}\Vert \gt \delta\rbrace \subseteq \lbrace\Vert X _ {n}\Vert \gt \delta/M _ {\epsilon}\rbrace \cup \lbrace\Vert Y _ {n}\Vert \gt M _ {\epsilon}\rbrace$ we get $\limsup _ {n \to \infty} ℙ[\Vert X _ {n}Y _ {n}\Vert \gt \delta] \le 0 + \epsilon = \epsilon$ for all ${\epsilon \gt 0}$, hence $X _ {n}Y _ {n} = o _ {p}(1)$. (4) $o _ {p}(1) + o _ {p}(1) = o _ {p}(1)$ *and* $o _ {p}(1)o _ {p}(1) = o _ {p}(1)$: Follow from $\lbrace\Vert X _ {n} + Y _ {n}\Vert \gt \delta\rbrace \subseteq \lbrace\Vert X _ {n}\Vert \gt \delta/2\rbrace \cup \lbrace\Vert Y _ {n}\Vert \gt \delta/2\rbrace$ and $o _ {p}(1) \subseteq O _ {p}(1)$ in (3) (or from `Theorem 6.6` applied to $(X _ {n}, Y _ {n}) \xrightarrow{p} (0, 0){}$).

**Note.** The text points to continuous mapping. The probability form applies directly to the rules for two terms tending to zero. The individual rules are displayed together. Section 6.7 Stochastic Order Symbols. Source passage: Ch_06/Ch_06.md, lines 166-175; manuscript p. 160.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L515-L541). Also: [`result_6_7_stochastic_order_arithmetic_add`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L543-L561)

---

### Theorem 6.12

**Depends on:** Definition 6.2

**Regime.** Convergence in distribution and a common upper bound on the expected norms.

**Delivers.** The limit vector satisfies the same first absolute moment bound.

**Statement.**
**Theorem 6.12** If $Z _ {n} \xrightarrow[d]{ } Z$ and $𝔼\left\Vert Z _ {n}\right\Vert \leq C$ then $𝔼\Vert Z\Vert \leq C$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (omitted proof of weak-limit moment bound): Let $Z _ {n} : (\Omega _ {n}, ℱ _ {n}, ℙ _ {n}) \to ℝ^{k}$ and $Z : (\Omega, ℱ, ℙ) \to ℝ^{k}$ ($k \ge 1$) satisfy $Z _ {n} \xrightarrow{d} Z$ and $𝔼\Vert Z _ {n}\Vert \le C$ for all $n \ge 1$—more generally, $\liminf _ {n \to \infty} 𝔼\Vert Z _ {n}\Vert \le C$ with $C \in [0, \infty)$ (strict inequality $𝔼\Vert Z\Vert \lt \lim _ {n \to \infty} 𝔼\Vert Z _ {n}\Vert$ can occur without uniform integrability: for scalar $ℙ[Z _ {n} = n] = 1/n$ and $ℙ[Z _ {n} = 0] = 1 - 1/n$, $Z _ {n} \xrightarrow{d} 0 = Z$ and $𝔼\vert Z _ {n}\vert = 1$ while $𝔼\vert Z\vert = 0 \lt 1$). *Proof* (Billingsley (1999, Theorem 3.4); van der Vaart (1998, Lemma 2.2); cf. `hansen_2022_probabilitystatistics :: Theorem 9.8`): Fix any truncation threshold $M \in (0, \infty)$ and define $f _ {M} : ℝ^{k} \to [0, M]$ by $f _ {M}(z) := \Vert z\Vert \wedge M = \min(\Vert z\Vert, M)$. Because $z \mapsto \Vert z\Vert$ and $u \mapsto \min(u, M)$ are continuous, $f _ {M}$ is continuous and bounded ($0 \le f _ {M}(z) \le M$). By the Portmanteau characterization of `Definition 6.2`, $Z _ {n} \xrightarrow{d} Z$ implies $𝔼[\Vert Z\Vert \wedge M] = \lim _ {n \to \infty} 𝔼[\Vert Z _ {n}\Vert \wedge M]$. Since $\Vert Z _ {n}\Vert \wedge M \le \Vert Z _ {n}\Vert$ pointwise, $𝔼[\Vert Z _ {n}\Vert \wedge M] \le 𝔼\Vert Z _ {n}\Vert$ for every $n$, yielding $𝔼[\Vert Z\Vert \wedge M] \le \liminf _ {n \to \infty} 𝔼\Vert Z _ {n}\Vert \le C$ for every $M \gt 0$. Letting $m \to \infty$ along $ℕ _ {\gt0}$, we have $0 \le \Vert Z\Vert \wedge m \uparrow \Vert Z\Vert$ pointwise on $\Omega$, so the Monotone Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.25`) gives $𝔼\Vert Z\Vert = \lim _ {m \to \infty} 𝔼[\Vert Z\Vert \wedge m] \le C$.

**Note.** Section 6.8 Convergence of Moments. Source passage: Ch_06/Ch_06.md, lines 181-181; manuscript p. 161.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L565-L577). Also: [`theorem_6_12_liminf`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L579-L591)

---

### Definition 6.4

**Depends on:** none

**Statement.**
**Definition 6.4** The random vector $Z _ {n}$ is **uniformly integrable** as $n \rightarrow \infty$ if

$$
    \lim _ {M \rightarrow \infty} \limsup _ {n \rightarrow \infty} 𝔼\left[\left\Vert Z _ {n}\right\Vert \mathbb{1}\left\lbrace\left\Vert Z _ {n}\right\Vert\gt M\right\rbrace\right]=0 .
$$

**Note (addendum).** Mathematical completion: Because `Definition 6.4` writes $\limsup _ {n \to \infty}$ rather than $\sup _ {n \ge 1}$, one must implicitly require every $Z _ {n} \in ℝ^{k}$ ($k \ge 1$) to be integrable ($𝔼\Vert Z _ {n}\Vert \lt \infty$ for all $n \ge 1$) to match standard uniform integrability (`MeasureTheory.UniformIntegrable` in `Mathlib`), $\lim _ {M \to \infty} \sup _ {n \ge 1} 𝔼[\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace] = 0$ (cf. `hansen_2022_probabilitystatistics :: Definition 9.1`): without individual integrability, $Z _ {1} \sim \mathrm{Cauchy}(0, 1)$ and $Z _ {n} = 0$ ($n \ge 2$) satisfies $\limsup _ {n \to \infty} 𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] = 0$ despite $𝔼\vert Z _ {1}\vert = \infty$. When $𝔼\Vert Z _ {n}\Vert \lt \infty$ for every $n \ge 1$, the $\limsup _ {n \to \infty}$ and $\sup _ {n \ge 1}$ criteria coincide (since finitely many initial terms satisfy $\lim _ {M \to \infty} \max _ {1 \le n \le N} 𝔼[\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace] = 0$ by `hansen_2022_probabilitystatistics :: Theorem A.26`), imply $\sup _ {n \ge 1} 𝔼\Vert Z _ {n}\Vert \le M _ {0} + 1 \lt \infty$ once $\sup _ {n} 𝔼[\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M _ {0}\rbrace] \le 1$, and hold in $ℝ^{k}$ if and only if each coordinate sequence $(Z _ {n,j}) _ {n \ge 1}$ ($j = 1, \dots, k$) is uniformly integrable (via $\vert Z _ {n,j}\vert\mathbb{1}\lbrace\vert Z _ {n,j}\vert \gt M\rbrace \le \Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace \le \sqrt{k}\sum _ {\ell=1}^{k} \vert Z _ {n,\ell}\vert\mathbb{1}\lbrace\vert Z _ {n,\ell}\vert \gt M/\sqrt{k}\rbrace$).

**Note.** Section 6.8 Convergence of Moments. Source passage: Ch_06/Ch_06.md, lines 183-187; manuscript p. 161.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 6.13

**Depends on:** Definition 6.4

**Regime.** A uniform finite bound on moments of order 1 + δ for some δ > 0.

**Delivers.** Uniform integrability of the random vectors.

**Statement.**
**Theorem 6.13** If for some $\delta\gt0, 𝔼\left\Vert Z _ {n}\right\Vert^{1+\delta} \leq C\lt\infty$, then $Z _ {n}$ is uniformly integrable.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (sharpness and omitted proof): Assume $(Z _ {n}) _ {n \ge 1}$ are Borel-measurable $ℝ^{k}$-valued random vectors ($k \ge 1$) satisfying $\sup _ {n \ge 1} 𝔼\Vert Z _ {n}\Vert^{1+\delta} \le C \lt \infty$ for fixed ${\delta \gt 0}$ and $C \in [0, \infty)$ independent of $n$ (establishing $\sup _ {n \ge 1}$ uniform integrability; $\limsup _ {n \to \infty} 𝔼\Vert Z _ {n}\Vert^{1+\delta} \le C$ with $𝔼\Vert Z _ {n}\Vert \lt \infty$ suffices for `Definition 6.4`). The strict inequality ${\delta \gt 0}$ is sharp: at $\delta = 0$, scalar $Z _ {n}$ with $ℙ[Z _ {n} = n] = 1/n$ and $ℙ[Z _ {n} = 0] = 1 - 1/n$ satisfies $𝔼\vert Z _ {n}\vert = 1 \le 1$ for all $n$, yet $𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] = 1$ for all $n \gt M$, failing `Definition 6.4`. *Proof* (Billingsley (1999, p. 31); cf. `hansen_2022_probabilitystatistics :: Theorem 9.6`): By Hölder's inequality, $𝔼\Vert Z _ {n}\Vert \le (𝔼\Vert Z _ {n}\Vert^{1+\delta})^{1/(1+\delta)} \le C^{1/(1+\delta)} \lt \infty$ for all $n \ge 1$. Fix any $M \gt 0$. Pointwise on $\Omega _ {n}$, if $\Vert Z _ {n}\Vert \le M$ then $\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace = 0 \le M^{-\delta}\Vert Z _ {n}\Vert^{1+\delta}$, whereas if $\Vert Z _ {n}\Vert \gt M \gt 0$ then ${\delta \gt 0}$ implies $\Vert Z _ {n}\Vert^{\delta} \gt M^{\delta}$ and hence $\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace \le M^{-\delta}\Vert Z _ {n}\Vert^{1+\delta}\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace \le M^{-\delta}\Vert Z _ {n}\Vert^{1+\delta}$ (avoiding division by $\Vert Z _ {n}\Vert^{\delta}$ on $\lbrace Z _ {n} = 0\rbrace$). Taking expectations and the supremum over $n \ge 1$ gives $0 \le \limsup _ {n \to \infty} 𝔼[\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace] \le \sup _ {n \ge 1} 𝔼[\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace] \le CM^{-\delta} \to 0$ as $M \to \infty$ since ${\delta \gt 0}$.

**Note.** Section 6.8 Convergence of Moments. Source passage: Ch_06/Ch_06.md, lines 189-189; manuscript p. 161.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L786-L819). Also: [`theorem_6_13_limsup`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L821-L859)

---

### Theorem 6.14

**Depends on:** Definition 6.2, Definition 6.4

**Regime.** Convergence in distribution and uniform integrability.

**Delivers.** Convergence of expectations to the expectation of the distributional limit.

**Statement.**
**Theorem 6.14** If $Z _ {n} \xrightarrow[d]{ } Z$ and $Z _ {n}$ is uniformly integrable then $𝔼\left[Z _ {n}\right] \longrightarrow 𝔼[Z]$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (omitted proof of vector moment convergence): Assume $Z _ {n} : (\Omega _ {n}, ℱ _ {n}, ℙ _ {n}) \to ℝ^{k}$ and $Z : (\Omega, ℱ, ℙ) \to ℝ^{k}$ ($k \ge 1$) satisfy $Z _ {n} \xrightarrow{d} Z$, $𝔼\Vert Z _ {n}\Vert \lt \infty$ for all sufficiently large $n$, and `Definition 6.4` (uniform integrability is indispensable: for $ℙ[Z _ {n} = n] = 1/n$ and $ℙ[Z _ {n} = 0] = 1 - 1/n$, $Z _ {n} \xrightarrow{d} 0 = Z$ while $𝔼[Z _ {n}] = 1 \not\to 0 = 𝔼[Z]$). *Proof* (Billingsley (1999, Theorem 3.5); van der Vaart (1998, Theorem 2.20); cf. `hansen_2022_probabilitystatistics :: Theorem 9.9`): First, by `Definition 6.4`, there exist $M _ {0} \gt 0$ and $N _ {0} \in ℕ$ such that $𝔼[\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M _ {0}\rbrace] \le 1$ for all $n \ge N _ {0}$, so $𝔼\Vert Z _ {n}\Vert \le M _ {0} + 1$ for $n \ge N _ {0}$ and `Theorem 6.12` yields $𝔼\Vert Z\Vert \le M _ {0} + 1 \lt \infty$ (ensuring $𝔼[Z] \in ℝ^{k}$ is finite). For each $M \gt 0$, define the bounded continuous radial retraction $\psi _ {M} : ℝ^{k} \to ℝ^{k}$ by $\psi _ {M}(z) := z$ if $\Vert z\Vert \le M$ and $\psi _ {M}(z) := (M/\Vert z\Vert)z$ if $\Vert z\Vert \gt M$; then $\Vert\psi _ {M}(z)\Vert \le M$ and $\Vert z - \psi _ {M}(z)\Vert = (\Vert z\Vert - M)\mathbb{1}\lbrace\Vert z\Vert \gt M\rbrace \le \Vert z\Vert\mathbb{1}\lbrace\Vert z\Vert \gt M\rbrace$ for all $z \in ℝ^{k}$. Fix ${\epsilon \gt 0}$. By `hansen_2022_probabilitystatistics :: Theorem A.26` applied to $\Vert Z\Vert \in L^{1}$ and `Definition 6.4` applied to $(Z _ {n})$, there exist $M \gt 0$ and $N _ {1} \ge N _ {0}$ such that $𝔼[\Vert Z\Vert\mathbb{1}\lbrace\Vert Z\Vert \gt M\rbrace] \le \epsilon/3$ and $𝔼[\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace] \le \epsilon/3$ for all $n \ge N _ {1}$, whence $\Vert 𝔼[Z] - 𝔼[\psi _ {M}(Z)]\Vert \le \epsilon/3$ and $\Vert 𝔼[Z _ {n}] - 𝔼[\psi _ {M}(Z _ {n})]\Vert \le \epsilon/3$ for $n \ge N _ {1}$. Because each coordinate $\psi _ {M,j} : ℝ^{k} \to [-M, M]$ ($1 \le j \le k$) is bounded and continuous, Portmanteau (`Definition 6.2`) gives $𝔼[\psi _ {M}(Z _ {n})] \to 𝔼[\psi _ {M}(Z)]$ in $ℝ^{k}$, so $\Vert 𝔼[\psi _ {M}(Z _ {n})] - 𝔼[\psi _ {M}(Z)]\Vert \le \epsilon/3$ for all $n \ge N _ {2} \ge N _ {1}$. Evaluating norms in $ℝ^{k}$ (without subtracting $Z _ {n} - Z$ across distinct probability spaces) yields $\Vert 𝔼[Z _ {n}] - 𝔼[Z]\Vert \le \Vert 𝔼[Z _ {n}] - 𝔼[\psi _ {M}(Z _ {n})]\Vert + \Vert 𝔼[\psi _ {M}(Z _ {n})] - 𝔼[\psi _ {M}(Z)]\Vert + \Vert 𝔼[\psi _ {M}(Z)] - 𝔼[Z]\Vert \le \epsilon$ for all $n \ge N _ {2}$ (when $Z _ {n} \xrightarrow{p} Z$ on a common probability space, applying this to $\Vert Z _ {n} - Z\Vert \xrightarrow{d} 0$ yields Vitali's $L^{1}$ convergence theorem $𝔼\Vert Z _ {n} - Z\Vert \to 0$).

**Note.** Section 6.8 Convergence of Moments. Source passage: Ch_06/Ch_06.md, lines 191-191; manuscript p. 161.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L1058-L1116). Also: [`theorem_6_14_of_asympUI`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L1118-L1156)

---

### Theorem 6.15

**Depends on:** Definition 6.4, Definition 6.1

**Regime.** Uniform integrability of the rth powers of the absolute observations. No independence hypothesis is stated.

**Delivers.** Convergence in probability of the sample maximum of the absolute observations scaled by n to the power −1/r to zero.

**Statement.**
**Theorem 6.15** If $\left\vert Y _ {i}\right\vert^{r}$ is uniformly integrable, then as $n \rightarrow \infty$

$$
    n^{-1 / r} \max _ {1 \leq i \leq n}\left\vert Y _ {i}\right\vert \xrightarrow[p]{ } 0 . \qquad (6.6)
$$

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (hypotheses, zero-dependence generality, and omitted proof): Assume $r \gt 0$ and $(Y _ {i}) _ {i \ge 1}$ are real random variables (or $ℝ^{k}$-valued random vectors on replacing $\vert Y _ {i}\vert$ with $\Vert Y _ {i}\Vert$) satisfying $𝔼\vert Y _ {i}\vert^{r} \lt \infty$ for all $i \ge 1$ and `Definition 6.4` for $Z _ {i} = \vert Y _ {i}\vert^{r}$, so $\lim _ {M \to \infty} \sup _ {i \ge 1} 𝔼[\vert Y _ {i}\vert^{r}\mathbb{1}\lbrace\vert Y _ {i}\vert^{r} \gt M\rbrace] = 0$; crucially, *no* independence, stationarity, or identical-distribution condition on $(Y _ {i}) _ {i \ge 1}$ is required! Both $r \gt 0$ and uniform integrability of $\vert Y _ {i}\vert^{r}$ are indispensable: for $r \lt 0$, $Y _ {i} \equiv 1$ gives $n^{-1/r}\max _ {1 \le i \le n}\vert Y _ {i}\vert = n^{1/\vert r\vert} \to \infty$; and under uniform $L^{r}$-boundedness $\sup _ {i \ge 1}𝔼\vert Y _ {i}\vert^{r} = 1$ without uniform integrability—for example, independent $Y _ {i} \ge 0$ with $ℙ[Y _ {i} = 2^{m/r}] = 2^{-m}$ and $ℙ[Y _ {i} = 0] = 1 - 2^{-m}$ on $2^{m-1} \lt i \le 2^{m}$—along $n = 2^{m}$ we have $ℙ[n^{-1/r}\max _ {1 \le i \le n} Y _ {i} \ge 1] \ge 1 - (1 - 2^{-m})^{2^{m-1}} \to 1 - e^{-1/2} \gt 0$. *Proof* (cf. `hansen_2022_probabilitystatistics :: Theorem 9.7`): Fix any ${\delta \gt 0}$. Because $u \mapsto u^{r}$ is strictly increasing on $[0, \infty)$ for $r \gt 0$, $\lbrace\max _ {1 \le i \le n}\vert Y _ {i}\vert \gt \delta n^{1/r}\rbrace = \bigcup _ {i=1}^{n}\lbrace\vert Y _ {i}\vert \gt \delta n^{1/r}\rbrace = \bigcup _ {i=1}^{n}\lbrace\vert Y _ {i}\vert^{r} \gt n\delta^{r}\rbrace$. By Boole's union bound (finite subadditivity, requiring no independence) and truncated Markov's inequality $ℙ[\vert Y _ {i}\vert^{r} \gt n\delta^{r}] \le (n\delta^{r})^{-1}𝔼[\vert Y _ {i}\vert^{r}\mathbb{1}\lbrace\vert Y _ {i}\vert^{r} \gt n\delta^{r}\rbrace]$ (`hansen_2022_probabilitystatistics :: Theorem 7.3`), $ℙ[n^{-1/r}\max _ {1 \le i \le n}\vert Y _ {i}\vert \gt \delta]$ ${} \le \sum _ {i=1}^{n}ℙ[\vert Y _ {i}\vert^{r} \gt n\delta^{r}]$ ${} \le \frac{1}{n\delta^{r}}\sum _ {i=1}^{n}𝔼[\vert Y _ {i}\vert^{r}\mathbb{1}\lbrace\vert Y _ {i}\vert^{r} \gt n\delta^{r}\rbrace]$ ${} \le \frac{1}{\delta^{r}}\max _ {1 \le i \le n}𝔼[\vert Y _ {i}\vert^{r}\mathbb{1}\lbrace\vert Y _ {i}\vert^{r} \gt n\delta^{r}\rbrace]$ ${} \le \frac{1}{\delta^{r}}\sup _ {i \ge 1}𝔼[\vert Y _ {i}\vert^{r}\mathbb{1}\lbrace\vert Y _ {i}\vert^{r} \gt n\delta^{r}\rbrace]$ ${} \to 0$ as $n \to \infty$ since $n\delta^{r} \to \infty$, establishing (6.6) (for identically distributed $Y _ {i}$ with $𝔼\vert Y _ {1}\vert^{r} \lt \infty$, `hansen_2022_probabilitystatistics :: Theorem A.26` implies $\lbrace\vert Y _ {i}\vert^{r}\rbrace$ is uniformly integrable, yielding $\max _ {1 \le i \le n}\vert Y _ {i}\vert = o _ {p}(n^{1/r})$, and the same proof holds for triangular arrays $\lbrace Y _ {ni} : 1 \le i \le n\rbrace$ with $\lim _ {M \to \infty}\sup _ {n \ge 1}\max _ {1 \le i \le n}𝔼[\vert Y _ {ni}\vert^{r}\mathbb{1}\lbrace\vert Y _ {ni}\vert^{r} \gt M\rbrace] = 0$).

**Note.** Section 6.8 Convergence of Moments. Source passage: Ch_06/Ch_06.md, lines 195-199; manuscript p. 161.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L1158-L1330). Also: [`theorem_6_15_array`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L1345-L1358)

---

[Previous part](part_01.md) · End of [`ch06`](../ch06.md)
