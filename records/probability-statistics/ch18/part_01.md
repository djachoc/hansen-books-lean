[Probability and Statistics: records](../README.md) / [`ch18`](../ch18.md) / part 1 of 3

### Definition (18.2 sample average function)

**Depends on:** none

**Statement.**
Let $X _ {i} \in 𝒳 \subset ℝ^{m}$ be an i.i.d. set of random vectors, and $g(x, \theta)$ a vector function over $x \in 𝒳$ and $\theta \in ℝ^{k} \subset \Theta$. Its average is

$$
    \bar{g} _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}, \theta\right) . \qquad (18.1)
$$

**Note (printed slip).** The opening sentence prints $\theta \in ℝ^{k} \subset \Theta$; read $\theta \in \Theta \subset ℝ^{k}$.

**Note (addendum).** Mathematical completion: Well-posedness requires $m, k \ge 1$, a nonempty parameter set $\Theta \subset ℝ^{k}$, a codomain $ℝ^{d}$ ($d \ge 1$) for the vector function $g : 𝒳 \times \Theta \to ℝ^{d}$, and Borel measurability of $x \mapsto g(x, \theta)$ for every fixed $\theta \in \Theta$ so each $g(X _ {i}, \theta)$ and $\bar{g} _ {n}(\theta)$ is an $(\Omega, ℱ)$-measurable random vector on the underlying probability space $(\Omega, ℱ, ℙ)$ (for uncountable $\Theta$, measurability of suprema over $\theta \in \Theta$ requires additional sample-path separability or outer probability; see Definition 18.1). In the companion econometrics volume, scalar and vector sample average functions (18.1) form the sample criterion $\widehat{Q} _ {n}(\theta)$ and moment equations of M- and Z-estimators; see `hansen_2022_econometrics :: Definition (22.1 m-estimator and criterion function)`.

**Note.** Section 18.2 Framework. Source passage: Ch_18/Ch_18.md, lines 15-19; manuscript p. 356.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (18.2 normalized sample average process)

**Depends on:** Definition (18.2 sample average function)

**Statement.**
We are also interested in the properties of the normalized average

$$
    \nu _ {n}(\theta)=\sqrt{n}\left(\bar{g} _ {n}(\theta)-𝔼\left[\bar{g} _ {n}(\theta)\right]\right)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\left(g\left(X _ {i}, \theta\right)-𝔼\left[g\left(X _ {i}, \theta\right)\right]\right) \qquad (18.2)
$$

as a function over $\theta \in \Theta$.

**Referenced equations:**

$$
    \bar{g} _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}, \theta\right) . \qquad (18.1)
$$

**Note (addendum).** Mathematical completion: Existence of $𝔼[\bar{g} _ {n}(\theta)]$ and $𝔼[g(X _ {i}, \theta)]$ requires componentwise integrability $𝔼\Vert g(X _ {1}, \theta)\Vert \lt \infty$ for every $\theta \in \Theta$, under which finite-sum linearity of expectation and identical distribution of $X _ {1}, \dots, X _ {n}$ give $𝔼[\bar{g} _ {n}(\theta)] = \frac{1}{n}\sum _ {i=1}^{n}𝔼[g(X _ {i}, \theta)] = 𝔼[g(X _ {1}, \theta)]$; in empirical process notation (van der Vaart and Wellner (2023, Section 2.1)), $\nu _ {n}(\theta) = 𝔾 _ {n}g(\cdot, \theta) := \sqrt{n}(ℙ _ {n} - P)g(\cdot, \theta)$ where $ℙ _ {n} = n^{-1}\sum _ {i=1}^{n}\delta _ {X _ {i}}$ and $P$ is the law of $X _ {1}$. Finite-dimensional asymptotic normality in Section 18.6 further requires finite second moments $𝔼\Vert g(X _ {1}, \theta)\Vert^{2} \lt \infty$ for all $\theta \in \Theta$; in companion M-estimation asymptotic normality proofs (extending Theorem 10.9), $g(x, \theta)$ is the score function of `hansen_2022_econometrics :: Definition (22.6 score functions)` analyzed in `hansen_2022_econometrics :: Theorem 22.5` and `hansen_2022_econometrics :: Theorem 22.6`.

**Note.** Section 18.2 Framework. Source passage: Ch_18/Ch_18.md, lines 23-29; manuscript p. 356.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4)

---

### Definition (18.3 empirical distribution function)

**Depends on:** Definition (18.2 sample average function), Definition (11.12 empirical distribution function)

**Statement.**
Empirical process theory arose from the study of the empirical distribution function (EDF)

$$
    F _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} \mathbb{1}\left\lbrace X _ {i} \leq \theta\right\rbrace . \qquad (18.3)
$$

As discussed in Section 11.12, this is an estimator of the distribution function $F(\theta)=𝔼[\mathbb{1}\lbrace X \leq \theta\rbrace]$. The EDF (18.3) is an example of (18.1) with $g(x, \theta)=\mathbb{1}\lbrace x \leq \theta\rbrace$.

**Referenced equations:**

$$
    \bar{g} _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}, \theta\right) . \qquad (18.1)
$$

**Note (addendum).** Mathematical completion: For every realization $\omega \in \Omega$, $\theta \mapsto F _ {n}(\theta)(\omega)$ is a genuine right-continuous nondecreasing cumulative distribution function on $ℝ$ (`Definition 2.7` and `Definition (11.12 empirical distribution function)`), equal to the CDF of the discrete empirical probability measure $ℙ _ {n} = \frac{1}{n}\sum _ {i=1}^{n}\delta _ {X _ {i}(\omega)}$; in companion resampling theory, plugging $F _ {n}$ into a statistical functional defines the nonparametric bootstrap distribution of `hansen_2022_econometrics :: Definition (10.9 bootstrap distribution)`.

**Note.** Section 18.3 Glivenko-Cantelli Theorem. Source passage: Ch_18/Ch_18.md, lines 34-40; manuscript p. 357.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition 18.1

**Depends on:** none

**Statement.**
**Definition 18.1** $S _ {n}(\theta)$ **converges in probability** to $S(\theta)$ **uniformly** over $\theta \in \Theta$ if

$$
    \sup _ {\theta \in \Theta}\left\Vert S _ {n}(\theta)-S(\theta)\right\Vert \xrightarrow[p]{ } 0 \text {. }
$$

**Note (addendum).** Mathematical completion: Here $S _ {n}(\theta)$ and $S(\theta)$ take values in a common normed space $(ℝ^{d}, \Vert\cdot\Vert)$. When $\Theta$ is uncountable, the supremum $M _ {n} := \sup _ {\theta \in \Theta}\Vert S _ {n}(\theta) - S(\theta)\Vert \in [0, \infty]$ need not be $(\Omega, ℱ)$-measurable even if each $S _ {n}(\theta)$ and $S(\theta)$ is measurable (for example, on $\Omega = [0, 1]$ with Borel sets, Lebesgue measure, $X _ {1}(\omega) = \omega$, and a non-Borel set $A \subset [0, 1]$, $S _ {n}(\theta) = \mathbb{1}\lbrace X _ {1} = \theta\rbrace\mathbb{1}\lbrace\theta \in A\rbrace$ is Borel measurable for every $\theta \in [0, 1]$ with $S(\theta) = 0$, yet $\sup _ {\theta \in [0, 1]}\vert S _ {n}(\theta)\vert = \mathbb{1} _ {A}$ is non-measurable). Formalization therefore requires either (i) pointwise separability—existence of a countable subset $\Theta _ {0} \subset \Theta$ such that $\sup _ {\theta \in \Theta}\Vert S _ {n}(\theta) - S(\theta)\Vert = \sup _ {\theta \in \Theta _ {0}}\Vert S _ {n}(\theta) - S(\theta)\Vert$ almost surely for each $n$ (making $M _ {n}$ a.s. equal to a countable measurable supremum)—or (ii) convergence in Hoffmann-Jørgensen outer probability $ℙ^{\ast}(M _ {n} \gt \epsilon) \to 0$ (equivalently $M _ {n}^{\ast} \xrightarrow{p} 0$ for the minimal measurable majorant $M _ {n}^{\ast}$ of van der Vaart and Wellner (2023, Lemma 1.2.1) and Kosorok (2008, Lemma 6.3)) for every ${\epsilon \gt 0}$, where $ℙ^{\ast}(B) := \inf\lbrace ℙ(U) : B \subset U \in ℱ\rbrace$ as in van der Vaart and Wellner (2023, Definition 1.9.1). For the scalar M-estimation criterion specialization and proof that uniform convergence yields consistency of sample minimizers (motivating Figures 18.1 and 18.2), see `hansen_2022_econometrics :: Definition 22.1` and `hansen_2022_econometrics :: Theorem 22.1`.

**Note.** Section 18.3 Glivenko-Cantelli Theorem. Source passage: Ch_18/Ch_18.md, lines 46-50; manuscript p. 357.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (3) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4)

---

### Theorem 18.1

**Depends on:** Definition (18.3 empirical distribution function), Definition 18.1, Definition 18.2, Definition 18.4, Definition 18.5, Theorem 18.2, Example (18.4 envelope functions), Example (18.4 EDF bracketing and covering numbers)

**Regime.** i.i.d. scalar observations with arbitrary distribution function F; no regularity or continuity condition on F

**Delivers.** uniform convergence in probability of the empirical distribution function F_n to F over R

**Statement.**
**Theorem 18.1 Glivenko-Cantelli**. If $X _ {i} \in ℝ$ are i.i.d. with distribution $F(\theta)$, then

$$
    \sup _ {\theta \in ℝ}\left\vert F _ {n}(\theta)-F(\theta)\right\vert \xrightarrow[p]{ } 0 \text {. } \qquad (18.4)
$$

**Referenced equations:**

$$
    F _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} \mathbb{1}\left\lbrace X _ {i} \leq \theta\right\rbrace . \qquad (18.3)
$$

**Proof.**
After Theorem 18.1 we stated that its proof follows from Theorem 18.2. As we showed in the previous section, for the EDF the envelope function is $G(X)=1$ which is bounded, and the bracketing numbers satisfy $N _ {[]}\left(\epsilon, L _ {1}\right) \leq 2 \epsilon^{-1}\lt\infty$. This satisfies the conditions for Theorem 18.2. Thus $F _ {n}(\theta)$ satisfies the ULLN. This completes the proof of Theorem 18.1.

**Note (addendum).** Mathematical completion: (1) *Measurability*: Because both $F _ {n}$ and $F$ are right-continuous on $ℝ$ and $ℚ$ is dense in $ℝ$ from the right, $\sup _ {\theta \in ℝ}\vert F _ {n}(\theta) - F(\theta)\vert = \sup _ {q \in ℚ}\vert F _ {n}(q) - F(q)\vert$, which is a countable supremum of measurable random variables and hence $(\Omega, ℱ)$-measurable on any probability space. (2) *Self-contained proof for arbitrary* $F$ *(continuous, discrete, or mixed)*: The deferred proof in Section 18.5 invokes the EDF bracketing bound from `Example (18.4 EDF bracketing and covering numbers)`, which requires strict upper indicators when $F$ has jump discontinuities. Directly, fix $\epsilon \in (0, 1)$, set $M = \lceil 1/\epsilon \rceil \ge 2$, and define $\theta _ {j} = \inf\lbrace\theta \in ℝ : F(\theta) \ge j/M\rbrace \in ℝ$ for $j = 1, \dots, M - 1$, with $\theta _ {0} = -\infty$ and $\theta _ {M} = +\infty$. By right-continuity and monotonicity of $F$, $F(\theta _ {j}-) \le j/M \le F(\theta _ {j})$ where $F(\theta-) := \lim _ {t \uparrow \theta}F(t) = ℙ(X _ {1} \lt \theta)$, so $F(\theta _ {j}-) - F(\theta _ {j-1}) \le 1/M \le \epsilon$ for all $j = 1, \dots, M$ (with $F(-\infty) = 0$ and $F(+\infty-) = 1$). On every nonempty open interval $(\theta _ {j-1}, \theta _ {j})$, monotonicity of $F _ {n}$ and $F$ gives $F _ {n}(\theta _ {j-1}) - F(\theta _ {j}-) \le F _ {n}(\theta) - F(\theta) \le F _ {n}(\theta _ {j}-) - F(\theta _ {j-1})$, where $F _ {n}(\theta-) := \frac{1}{n}\sum _ {i=1}^{n}\mathbb{1}\lbrace X _ {i} \lt \theta\rbrace$; combining this with exact evaluation at $\theta _ {1}, \dots, \theta _ {M-1}$ yields the deterministic bound $\sup _ {\theta \in ℝ}\vert F _ {n}(\theta) - F(\theta)\vert \le \max _ {1 \le j \le M-1}\max(\vert F _ {n}(\theta _ {j}) - F(\theta _ {j})\vert, \vert F _ {n}(\theta _ {j}-) - F(\theta _ {j}-)\vert) + \epsilon$. Applying the WLLN (Theorem 7.4) to each of the ${2}(M - 1)$ bounded i.i.d. indicator averages and part 6 of Theorem 1.2 gives $ℙ(\sup _ {\theta \in ℝ}\vert F _ {n}(\theta) - F(\theta)\vert \gt 2\epsilon) \to 0$; replacing the WLLN by the strong law of large numbers as in van der Vaart (1998, Theorem 19.1) (or reverse-submartingale convergence in Kosorok (2008, Lemma 8.16)) strengthens (18.4) to almost-sure uniform convergence $\sup _ {\theta \in ℝ}\vert F _ {n}(\theta) - F(\theta)\vert \to 0$ almost surely. For companion bootstrap applications of Theorem 18.1, see `hansen_2022_econometrics :: Definition (10.9 bootstrap distribution)` and `hansen_2022_econometrics :: Procedure (10.9 empirical distribution simulation)`.

**Note.** Stated in Section 18.3 with its proof deferred until after Theorem 18.2 in Section 18.5, where it is deduced from Theorem 18.2(a) using the EDF envelope and bracketing bound from Section 18.4. Section 18.3 Glivenko-Cantelli Theorem. Source passage: Ch_18/Ch_18.md, lines 58-62; proof lines 186-186; manuscript p. 357.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch18/GlivenkoCantelliAndULLN.lean#L163-L281)

---

### Definition (18.4 Lr and Lr(Q) function norms)

**Depends on:** none

**Statement.**
To start we require a norm on the function space. The most common is the $L _ {r}$ norm for $r \geq 1$. For a function $h(x)$ the $L _ {r}$ **norm** is

$$
    \Vert h\Vert _ {r}=\left(𝔼\left[\Vert h(X)\Vert^{r}\right]\right)^{1 / r} .
$$

This depends on the distribution $F$ of $X$. It will be sometimes useful to make this dependence explicit. For a distribution $Q$ let $𝔼 _ {Q}[h(X)]=\int h(x) d Q(x)$, and let

$$
    \Vert h\Vert _ {Q, r}=\left(𝔼 _ {Q}\left[\Vert h(X)\Vert^{r}\right]\right)^{1 / r} .
$$

This is the $L _ {r}$ norm when the expectation is calculated with the distribution $Q$.

**Note (addendum).** Mathematical completion: Well-posedness requires $r \in [1, \infty)$, a Borel probability measure $Q$ on $𝒳$, and a Borel-measurable function $h : 𝒳 \to ℝ^{d}$ with $\Vert h\Vert _ {Q, r} \lt \infty$ (which also ensures $𝔼 _ {Q}\Vert h(X)\Vert \le \Vert h\Vert _ {Q, r} \lt \infty$ by Hölder's/Jensen's inequality (`Theorem 4.15`, `Theorem 2.9`) so $𝔼 _ {Q}[h(X)]$ exists when $h \in ℒ^{r}(Q){}$). Strictly speaking, on the space $ℒ^{r}(Q)$ of measurable functions, $\Vert\cdot\Vert _ {Q, r}$ is a seminorm rather than a norm because $\Vert h\Vert _ {Q, r} = 0$ holds if and only if $h(x) = 0$ for $Q$-almost every $x \in 𝒳$; it defines a genuine norm on the quotient Banach space $L^{r}(Q)$ of $Q$-almost-everywhere equivalence classes.

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 74-86; manuscript p. 358.

---

### Definition (18.4 Lr and Lr(Q) parameter distances)

**Depends on:** Definition (18.2 sample average function), Definition (18.4 Lr and Lr(Q) function norms)

**Statement.**
We will use the $L _ {r}$ and $L _ {r}(Q)$ norms to measure distances between values of $\theta$. The $𝑳 _ {r}$ **distance** (or **metric**) between $\theta _ {1}$ and $\theta _ {2}$ is

$$
    d _ {r}\left(\theta _ {1}, \theta _ {2}\right)=\left\Vert g\left(X, \theta _ {1}\right)-g\left(X, \theta _ {2}\right)\right\Vert _ {r}
$$

and the $L _ {r}(Q)$ distance is

$$
    d _ {Q, r}\left(\theta _ {1}, \theta _ {2}\right)=\left\Vert g\left(X, \theta _ {1}\right)-g\left(X, \theta _ {2}\right)\right\Vert _ {Q, r} .
$$

They measure the gap between $\theta _ {1}$ and $\theta _ {2}$ by the $r^{t h}$ moment of the difference between the random variables $g\left(X, \theta _ {1}\right)$ and $g\left(X, \theta _ {2}\right)$. When $g(\theta)$ is non-random the $L _ {r}$ and $L _ {r}(Q)$ distances simplify to $\left\Vert g\left(\theta _ {1}\right)-g\left(\theta _ {2}\right)\right\Vert$.

**Note (addendum).** Mathematical completion: Finiteness of $d _ {Q, r}(\theta _ {1}, \theta _ {2})$ requires $g(\cdot, \theta) \in ℒ^{r}(Q)$ for all $\theta \in \Theta$. By Minkowski's inequality for $r \ge 1$ (`Theorem 4.16`), $d _ {r}$ and $d _ {Q, r}$ are symmetric and satisfy the triangle inequality, but on $\Theta$ they are in general only pseudometrics (semimetrics) rather than genuine metrics: $d _ {Q, r}(\theta _ {1}, \theta _ {2}) = 0$ holds if and only if $g(x, \theta _ {1}) = g(x, \theta _ {2})$ for $Q$-almost every $x$, which need not imply $\theta _ {1} = \theta _ {2}$ (for example, for $g(x, \theta) = \mathbb{1}\lbrace x \le \theta\rbrace$ under $Q = \mathrm{Uniform}[0, 1]$, $d _ {Q, r}(-2, -1) = 0$ even though $-2 \ne -1$).

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 88-100; manuscript p. 358.

---

### Definition 18.2

**Depends on:** Definition (18.2 sample average function)

**Statement.**
**Definition 18.2** A function $g(x, \theta)$ has an **envelope function** $G(x)$ if $\Vert g(x, \theta)\Vert \leq G(x)\lt\infty$ for every $x \in 𝒳$ and $\theta \in \Theta$.

**Note (addendum).** Mathematical completion: For Lebesgue expectations and $L _ {r}(Q)$ norms such as $𝔼[G(X)]$, $𝔼[G(X)^{2}]$, and $\Vert G\Vert _ {Q, r}$ in Definition 18.3, Theorem 18.2, Theorem 18.4, Theorem 18.6, and Theorem 18.7 to be well-defined, the envelope $G : 𝒳 \to [0, \infty)$ must be required to be Borel measurable, because the pointwise supremum $G _ {\mathrm{sup}}(x) := \sup _ {\theta \in \Theta}\Vert g(x, \theta)\Vert$ over an uncountable parameter space $\Theta$ need not be Borel measurable even when $x \mapsto g(x, \theta)$ is measurable for each $\theta \in \Theta$ (for a fixed Borel probability measure $P$, if $G _ {\mathrm{sup}}(x) \lt \infty$ everywhere, one can pass to its minimal $P$-measurable majorant $G^{\ast}$ via van der Vaart and Wellner (2023, Lemma 1.2.1) and Kosorok (2008, Lemma 6.3); see van der Vaart and Wellner (2023, Section 2.1)).

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 108-108; manuscript p. 359.

**Note (references).** (1) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (2) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4)

---

### Definition (18.4 Lr(Q) ball)

**Depends on:** Definition (18.4 Lr and Lr(Q) parameter distances)

**Statement.**
An $L _ {r}(Q)$-ball of radius $\epsilon$ centered at $\theta _ {j}$ is the set $\left\lbrace\theta: d _ {Q, r}\left(\theta, \theta _ {j}\right)\lt\epsilon\right\rbrace$.

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 113-113; manuscript p. 359.

---

### Definition 18.3

**Depends on:** Definition (18.4 Lr and Lr(Q) function norms), Definition (18.4 Lr and Lr(Q) parameter distances), Definition 18.2, Definition (18.4 Lr(Q) ball)

**Statement.**
**Definition 18.3** The **packing number** $D _ {r}(\epsilon, Q)$ is the largest number of points $\theta _ {j}$ that can be packed into $\Theta$ with each pair satisfying $d _ {Q, r}\left(\theta _ {1}, \theta _ {2}\right)\gt\epsilon$. The **covering number** $N _ {r}(\epsilon, Q)$ is the minimal number of $L _ {r}(Q)$-balls of radius $\epsilon$ needed to cover $\Theta$. The **uniform packing** and **uniform covering numbers** are

$$
    \begin{aligned}
    & D _ {r}(\epsilon)=\sup _ {Q} D _ {r}\left(\epsilon\Vert G\Vert _ {Q, r}, Q\right) \cr
    & N _ {r}(\epsilon)=\sup _ {Q} N _ {r}\left(\epsilon\Vert G\Vert _ {Q, r}, Q\right) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $\Theta \ne \emptyset$ and ${\epsilon \gt 0}$, with $D _ {r}(\epsilon, Q), N _ {r}(\epsilon, Q) \in ℕ \cup \lbrace\infty\rbrace$ (setting $N _ {r}(\epsilon, Q) = \infty$ if no finite cover exists); in the uniform quantities $D _ {r}(\epsilon)$ and $N _ {r}(\epsilon)$, the supremum $\sup _ {Q}$ must be restricted to Borel (or finitely supported, as in Kosorok (2008, Theorem 9.3)) probability measures $Q$ on $𝒳$ satisfying $0 \lt \Vert G\Vert _ {Q, r} \lt \infty$, since $\Vert G\Vert _ {Q, r} = 0$ would yield empty open balls of radius ${0}$ and force $N _ {r}(0, Q) = \infty$ (for instance at $Q = \delta _ {(0,0)}$ when $G(0, 0) = 0$). Regarding the commentary's comparison $N(\epsilon) \le D(\epsilon) \le N(\epsilon/2)$ in any pseudometric space $(\Theta, d)$: if $D(\epsilon)$ uses strict separation $d(\theta _ {i}, \theta _ {j}) \gt \epsilon$ while $N(\epsilon)$ uses strict open balls $\lbrace d(\theta, \theta _ {j}) \lt \epsilon\rbrace$, then $N(\epsilon) \le D(\epsilon)$ fails at boundary distances (on $\Theta = \lbrace0, \epsilon\rbrace$ with $d(\theta _ {1}, \theta _ {2}) = \vert\theta _ {1} - \theta _ {2}\vert$, $D(\epsilon) = 1 \lt 2 = N(\epsilon){}$). The two-sided inequality $N(\epsilon) \le D(\epsilon) \le N(\epsilon/2)$ holds verbatim either when balls are closed ($\le \epsilon$) with $\gt \epsilon$ packing as in van der Vaart and Wellner (2023, Section 2.2.1) and Boucheron, Lugosi, and Massart (2013, Section 13.1), or when balls are open ($\lt \epsilon$) with $\ge \epsilon$ packing: indeed, if $\lbrace\theta _ {1}, \dots, \theta _ {m}\rbrace$ is a maximal packing, no $\theta \in \Theta$ can be separated from all $\theta _ {j}$, so the $\epsilon$-balls around $\theta _ {1}, \dots, \theta _ {m}$ cover $\Theta$ ($N(\epsilon) \le D(\epsilon){}$); conversely, by the triangle inequality no $\epsilon/2$-ball can contain two packed points ($d(\theta _ {i}, \theta _ {j}) \le d(\theta _ {i}, c) + d(c, \theta _ {j})$ violates packing separation), so the pigeonhole principle gives $D(\epsilon) \le N(\epsilon/2)$ (and under the printed strict conventions, $N(\epsilon^{\prime}) \le D(\epsilon) \le N(\epsilon/2)$ holds for every $\epsilon^{\prime} \gt \epsilon$, in particular $N(\epsilon) \le D(\epsilon/2) \le N(\epsilon/4){}$).

**Note.** The paragraph following the definition notes the general comparison $N(\epsilon) \leq D(\epsilon) \leq N(\epsilon / 2)$ between covering and packing numbers and explains that normalizing $\epsilon$ by $\Vert G\Vert _ {Q, r}$ removes dependence on the scale of $g$ across probability measures $Q$. Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 115-122; manuscript p. 359.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (3) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4)

---

### Definition (18.4 bracket and bracket cover)

**Depends on:** Definition (18.2 sample average function), Definition (18.4 Lr and Lr(Q) function norms)

**Statement.**
The bracketing approach makes a different type of approximation. We say that a function $h(x) \in ℝ$ is **bracketed** by the functions $\ell(x)$ and $u(x)$ if $\ell(x) \leq h(x) \leq u(x)$ for all $x \in 𝒳$. Given a pair of functions $\ell$ and $u$, the **bracket** $[\ell, u]$ is the set of all functions $h$ which satisfy $\ell(x) \leq h(x) \leq u(x)$ for all $x \in 𝒳$. It is an $\epsilon$**-**$L _ {r}(Q)$-**bracket** if $\Vert u(X)-\ell(X)\Vert _ {Q, r} \leq \epsilon$. We say that a set of brackets $\left[\ell _ {j}, u _ {j}\right]$ **covers** $\Theta$ if for all $\theta \in \Theta$, $g(x, \theta)$ is bracketed by $\left[\ell _ {j}, u _ {j}\right]$ for some $j$. The bracketing functions $\ell(x)$ and $u(x)$ do not need to be members of the function class $g(x, \theta)$.

**Note (addendum).** Mathematical completion: Well-posedness requires the lower and upper functions $\ell, u : 𝒳 \to ℝ$ to be Borel measurable (and in $ℒ^{r}(Q)$ so that $\ell(X), u(X)$ have finite $r$-th moments when forming $\epsilon\text{-}L _ {r}(Q)$-brackets, with $N _ {[]}(\epsilon, L _ {r}(Q)) = \infty$ in Definition 18.4 when no finite bracket cover exists). Note that bracketing is defined here for scalar-valued functions $g : 𝒳 \times \Theta \to ℝ$ (for vector-valued $g = (g^{(1)}, \dots, g^{(d)})^{\prime}$, brackets are applied coordinatewise), and whenever $g$ admits a measurable envelope $G$, replacing $[\ell, u]$ by $[\max(\ell, -G), \min(u, G)]$ preserves $\tilde{\ell}(x) \le g(x, \theta) \le \tilde{u}(x)$, enforces $\vert\tilde{\ell}(x)\vert, \vert\tilde{u}(x)\vert \le G(x)$, and satisfies $0 \le \tilde{u}(x) - \tilde{\ell}(x) \le u(x) - \ell(x)$.

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 136-136; manuscript p. 360.

---

### Definition 18.4

**Depends on:** Definition (18.4 bracket and bracket cover)

**Statement.**
**Definition 18.4** The **bracketing number** $N _ {[]}\left(\epsilon, L _ {r}(Q)\right)$ is the minimum number of $\epsilon\text{-}L _ {r}(Q)$-brackets needed to cover $\Theta$.

**Note.** Later results write $N _ {[]}(\epsilon, L _ {r})$ when the underlying distribution $Q$ is the distribution $F$ of $X$. Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 138-138; manuscript p. 360.

---

### Result (18.4 covering bound from bracketing numbers)

**Depends on:** Definition 18.3, Definition (18.4 bracket and bracket cover), Definition 18.4

**Regime.** deterministic function-class comparison under any probability measure Q and r >= 1; no moment condition beyond finite bracket size

**Delivers.** upper bound on the Lr(Q) covering number N_r(epsilon, Q) by the bracketing number N\_[](2*epsilon, Lr(Q))

**Statement.**
This implies that the covering and bracketing numbers satisfy the relationship $N _ {r}(\epsilon, Q) \leq N _ {[]}\left(2 \epsilon, L _ {r}(Q)\right)$.

**Proof.**
If $g(x, \theta)$ is in a ${2 \epsilon}\text{-}L _ {r}(Q)$-bracket $[\ell, u]$ then it is in a ball of radius $\epsilon$ about $(\ell+u) / 2$.

**Note (addendum).** The argument centers the $\text{radius-}\epsilon$ ball at $(\ell + u)/2$, which need not belong to $\lbrace g(\cdot, \theta) : \theta \in \Theta\rbrace$, whereas Definition 18.3 restricts ball centers to points $\theta _ {j} \in \Theta$ with strict inequality $d _ {Q, r}(\theta, \theta _ {j}) \lt \epsilon$. For example, on $\Theta = \lbrace0, 2\epsilon\rbrace$ with $g(x, \theta) = \theta$, $[0, 2\epsilon]$ is a single ${2\epsilon}$-bracket ($N _ {[]}(2\epsilon, L _ {r}(Q)) = 1$) while internal open balls of radius $\epsilon$ require two centers ($N _ {r}(\epsilon, Q) = 2$); the stated bound holds when covering balls may be centered at arbitrary functions in $L _ {r}(Q)$ and are closed.

**Note (addendum).** Mathematical completion: For the midpoint step, if $\ell(x) \le g(x, \theta) \le u(x)$ for all $x \in 𝒳$ with $\Vert u - \ell\Vert _ {Q, r} \le 2\epsilon$, subtracting $(\ell(x) + u(x))/2$ yields $-(u(x) - \ell(x))/2 \le g(x, \theta) - (\ell(x) + u(x))/2 \le (u(x) - \ell(x))/2$, so $\vert g(x, \theta) - (\ell(x) + u(x))/2\vert \le (u(x) - \ell(x))/2$ pointwise and $\Vert g(\cdot, \theta) - (\ell + u)/2\Vert _ {Q, r} \le \frac{1}{2}\Vert u - \ell\Vert _ {Q, r} \le \epsilon$ by monotonicity and homogeneity of $\Vert\cdot\Vert _ {Q, r}$ (covering by external closed balls in $L _ {r}(Q){}$). Under Definition 18.3's strict internal open balls centered in $\Theta$ (compare Kosorok (2008, Lemma 9.18) for closed internal balls), an unconditional covering bound still follows at radius $\delta \lt \epsilon$: in each nonempty $\delta\text{-}L _ {r}(Q)$-bracket $[\ell _ {j}, u _ {j}]$ meeting $\lbrace g(\cdot, \theta) : \theta \in \Theta\rbrace$, pick one $\theta _ {j}^{\ast} \in \Theta$ with $\ell _ {j} \le g(\cdot, \theta _ {j}^{\ast}) \le u _ {j}$; then every $\theta$ in $[\ell _ {j}, u _ {j}]$ satisfies $\vert g(x, \theta) - g(x, \theta _ {j}^{\ast})\vert \le u _ {j}(x) - \ell _ {j}(x)$, whence $d _ {Q, r}(\theta, \theta _ {j}^{\ast}) \le \Vert u _ {j} - \ell _ {j}\Vert _ {Q, r} \le \delta \lt \epsilon$ and therefore $N _ {r}(\epsilon, Q) \le \inf _ {0 \lt \delta \lt \epsilon}N _ {[]}(\delta, L _ {r}(Q))$ (in particular, $N _ {r}(\epsilon, Q) \le N _ {[]}(\epsilon/2, L _ {r}(Q)){}$).

**Note.** The sentence immediately preceding the claim gives the midpoint ball-inclusion argument. Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 147-147; proof lines 146-146; manuscript p. 361.

**Note (references).** (1) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch18/GlivenkoCantelliAndULLN.lean#L404-L422)

---

### Definition 18.5

**Depends on:** Definition (18.2 sample average function), Definition 18.1

**Statement.**
**Definition 18.5** The sample average $\bar{g} _ {n}(\theta)$ defined in (18.1) satisfies the **uniform law of large numbers (ULLN)** over $\Theta$ if

$$
    \sup _ {\theta \in \Theta}\left\Vert\bar{g} _ {n}(\theta)-g(\theta)\right\Vert \underset{p}{\longrightarrow} 0 \text {. }
$$

**Referenced equations:**

$$
    \bar{g} _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}, \theta\right) . \qquad (18.1)
$$

**Note (addendum).** Mathematical completion: Well-posedness of the population limit $g(\theta) := 𝔼[g(X _ {1}, \theta)] \in ℝ^{d}$ requires $𝔼\Vert g(X _ {1}, \theta)\Vert \lt \infty$ for every $\theta \in \Theta$, and just as in Definition 18.1, when $\Theta$ is uncountable the convergence $\sup _ {\theta \in \Theta}\Vert\bar{g} _ {n}(\theta) - g(\theta)\Vert \xrightarrow{p} 0$ requires either sample-path separability ensuring $(\Omega, ℱ)$-measurability of the supremum or interpretation in Hoffmann-Jørgensen outer probability $ℙ^{\ast}$ (weak $P$-Glivenko-Cantelli; under i.i.d. sampling with an integrable envelope, reverse-submartingale convergence in Kosorok (2008, Lemma 8.16) upgrades outer convergence in probability to outer almost-sure convergence as in van der Vaart and Wellner (2023, Section 2.4)). For the companion M-estimation ULLN formulation, see `hansen_2022_econometrics :: Definition 22.1` and `hansen_2022_econometrics :: Theorem 22.2`.

**Note.** Here $g(\theta) = 𝔼[g(X, \theta)]$. The sentence immediately following the definition records that in the empirical process literature $\bar{g} _ {n}(\theta)$ satisfying the ULLN is also called Glivenko-Cantelli. Section 18.5 Uniform Law of Large Numbers. Source passage: Ch_18/Ch_18.md, lines 162-166; manuscript p. 362.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (3) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4)

---

### Theorem 18.2

**Depends on:** Definition (18.2 sample average function), Definition (18.4 Lr and Lr(Q) function norms), Definition 18.2, Definition 18.3, Definition (18.4 bracket and bracket cover), Definition 18.4, Definition 18.5, Theorem 7.4, Theorem 1.2, Theorem A.26

**Regime.** i.i.d. observations X_i; integrable envelope E[G(X)] < inf; finite L_1 bracketing numbers, finite L_1 uniform covering numbers, or a.s. continuity in theta on compact Theta

**Delivers.** uniform law of large numbers (uniform convergence in probability of bar{g}\_n(theta) to g(theta) over Theta)

**Statement.**
**Theorem 18.2 ULLN**. $\bar{g} _ {n}(\theta)$ satisfies the ULLN over $\Theta$ if

1. $X _ {i}$ are i.i.d.

2. $𝔼[G(X)]\lt\infty$.

3. Either

    (a) For all $\epsilon\gt0, N _ {[]}\left(\epsilon, L _ {1}\right)\lt\infty$,

    (b) For all $\epsilon\gt0, N _ {1}(\epsilon)\lt\infty$, or

    (c) With probability one, $g(X, \theta)$ is continuous in $\theta$, and $\Theta$ is compact.

**Referenced equations:**

$$
    \bar{g} _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}, \theta\right) . \qquad (18.1)
$$

**Proof.**
**Proof of Theorem 18.2 under Bracketing**. Fix ${\epsilon\gt0}$ and ${\eta\gt0}$. Let $\left[\ell _ {j}, u _ {j}\right], j=1, \ldots, N=N _ {[]}\left(\epsilon, L _ {1}\right)$ be a set of $\epsilon\text{-}L _ {1}$-brackets which cover $\Theta$. By construction, $\left\vert u _ {j}(X)\right\vert \leq G(X)$ and $\left\vert\ell _ {j}(X)\right\vert \leq G(X)$ so they have finite expectation. By assumption, $N\lt\infty$, and

$$
    𝔼\left[u _ {j}(X)\right]-𝔼\left[\ell _ {j}(X)\right]=\left\Vert u _ {j}(X)-\ell _ {j}(X)\right\Vert _ {1} \leq \epsilon . \qquad (18.8)
$$

The WLLN implies that their sample averages converge in probability to their expectations, which means that for $n$ sufficiently large

$$
    ℙ\left[\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right)\right\vert\gt\epsilon\right] \leq \frac{\eta}{2 N} \qquad (18.9)
$$

and

$$
    ℙ\left[\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(\ell _ {j}\left(X _ {i}\right)-𝔼\left[\ell _ {j}(X)\right]\right)\right\vert\gt\epsilon\right] \leq \frac{\eta}{2 N} .
$$

Boole's Inequality (Theorem 1.2.6) and (18.9) imply

$$
    \begin{aligned}
    ℙ\left[\max _ {1 \leq j \leq n}\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right)\right\vert\gt\epsilon\right] & =ℙ\left[\bigcup _ {j=1}^{N}\left\lbrace\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right)\right\vert\gt\epsilon\right\rbrace\right] \cr
    & \leq \sum _ {j=1}^{N} ℙ\left[\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right)\right\vert\gt\epsilon\right] \leq \frac{\eta}{2} \qquad (18.10)
    \end{aligned}
$$

and similarly

$$
    ℙ\left[\max _ {1 \leq j \leq n}\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(\ell _ {j}\left(X _ {i}\right)-𝔼\left[\ell _ {j}(X)\right]\right)\right\vert\gt\epsilon\right] \leq \frac{\eta}{2} . \qquad (18.11)
$$

Take any $\theta \in \Theta$ and its bracket $\left[\ell _ {j}, u _ {j}\right]$. Since $\ell _ {j} \leq g \leq u _ {j}$,

$$
    \frac{1}{n} \sum _ {i=1}^{n}\left(g\left(X _ {i}, \theta\right)-𝔼[g(X, \theta)]\right) \leq \frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[\ell _ {j}(X)\right]\right) \leq \frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right)+\epsilon
$$

where the second inequality is (18.8). Similarly

$$
    \frac{1}{n} \sum _ {i=1}^{n}\left(g\left(X _ {i}, \theta\right)-𝔼[g(X, \theta)]\right) \geq \frac{1}{n} \sum _ {i=1}^{n}\left(\ell _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right) \leq \frac{1}{n} \sum _ {i=1}^{n}\left(\ell _ {j}\left(X _ {i}\right)-𝔼\left[\ell _ {j}(X)\right]\right)-\epsilon .
$$

Together this implies that

$$
    \sup _ {\theta \in \Theta}\left\Vert\bar{g} _ {n}(\theta)-g(\theta)\right\Vert \leq \max _ {1 \leq j \leq n}\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right)\right\vert+\max _ {1 \leq j \leq n}\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(\ell _ {j}\left(X _ {i}\right)-𝔼\left[\ell _ {j}(X)\right]\right)\right\vert+\epsilon .
$$

Combined with (18.10)-(18.11) we deduce that

$$
    \begin{aligned}
    ℙ\left[\sup _ {\theta \in \Theta}\left\Vert\bar{g} _ {n}(\theta)-g(\theta)\right\Vert\gt3 \epsilon\right] & \leq ℙ\left[\max _ {1 \leq j \leq n}\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(u _ {j}\left(X _ {i}\right)-𝔼\left[u _ {j}(X)\right]\right)\right\vert\gt\epsilon\right] \cr
    & +ℙ\left[\max _ {1 \leq j \leq n}\left\vert\frac{1}{n} \sum _ {i=1}^{n}\left(\ell _ {j}\left(X _ {i}\right)-𝔼\left[\ell _ {j}(X)\right]\right)\right\vert\gt\epsilon\right] \leq \eta .
    \end{aligned}
$$

Since $\epsilon$ and $\eta$ are arbitrary this completes the proof. $\blacksquare$

**Proof of Theorem 18.2 under Continuity.** Fix ${\epsilon\gt0}$ and ${\eta\gt0}$. For a given $\theta _ {j}$ let $B _ {j}(\delta)$ be a ball of radius $\delta / 2$ about $\theta _ {j}$. Set $u _ {j}(x, \delta)=\sup _ {\theta \in B _ {j}(\delta)} g(x, \theta)$ and $\ell _ {j}(x, \delta)=\inf _ {\theta \in B _ {j}(\delta)} g(x, \theta)$. By construction, $\left[\ell _ {j}, u _ {j}\right]$ is bracket including all $g(x, \theta)$ for $\theta \in B _ {j}(\delta)$. Since $g(X, \theta)$ is continuous in $\theta$ with probability one, $u _ {j}(X, \delta)-$ $\ell _ {j}(X, \delta) \rightarrow 0$ as ${\epsilon \rightarrow 0}$ with probability one. Since

$$
    𝔼\left\vert u _ {j}(X, \delta)-\ell _ {j}(X, \delta)\right\vert \leq 2 𝔼[G(X)]\lt\infty,
$$

by dominated convergence (Theorem A.26), $𝔼\left\vert u _ {j}(X, \delta)-\ell _ {j}(X, \delta)\right\vert \rightarrow 0$ as ${\delta \rightarrow 0}$. Thus for $\delta$ sufficiently small, $𝔼\left\vert u _ {j}(X, \delta)-\ell _ {j}(X, \delta)\right\vert \leq \epsilon$, so $\left[\ell _ {j}, u _ {j}\right]$ is an $\epsilon\text{-}L _ {1}$-bracket. The collection of all such $\epsilon\text{-}L _ {1}$-brackets $\left[\ell _ {j}, u _ {j}\right]$ covers $\Theta$. Since $\Theta$ is compact there exists a finite cover. Thus $N _ {[]}\left(\epsilon, L _ {1}\right)\lt\infty$. The conditions of Theorem 18.2 under bracketing are satisfied which states that $\bar{g} _ {n}(\theta)$ satisfies the ULLN over $\Theta$.

**Note (printed slip).** In the proof under bracketing, displays (18.10), (18.11), and the two concluding displays print $\max _ {1 \leq j \leq n}$ where the maximum is over the $N$ brackets; read $\max _ {1 \leq j \leq N}$.

**Note (printed slip).** In the proof under bracketing, the lower-bound display for $\frac{1}{n} \sum _ {i=1}^{n} (g(X _ {i}, \theta) - 𝔼[g(X, \theta)])$ prints $\leq$ as its second inequality sign; read $\geq$.

**Note (printed slip).** In the proof under continuity, the almost-sure convergence $u _ {j}(X, \delta) - \ell _ {j}(X, \delta) \rightarrow 0$ prints 'as ${\epsilon \rightarrow 0}$'; read 'as ${\delta \rightarrow 0}$'.

**Note (addendum).** Mathematical completion: (1) *Necessity of hypotheses and printed cross-references*: Omitting condition 2 fails even on a singleton $\Theta = \lbrace0\rbrace$ with $g(x, 0) = x$ and $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Cauchy}(0, 1)$. In part (c), omitting compactness of $\Theta$ fails for $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Uniform}(1, 2)$, $\Theta = ℝ$, and $g(x, \theta) = \cos(\theta x)$ ($\vert g\vert \le 1$, smooth in $\theta$), while omitting a.s. continuity on compact $\Theta = [0, 1]$ fails for $g(x, \theta) = \cos(x/\theta)\mathbb{1}\lbrace\theta \gt 0\rbrace$ ($\vert g\vert \le 1$, discontinuous only at $\theta = 0$): in both cases Dirichlet's simultaneous approximation theorem yields arbitrarily large $t \gt 20$ ($\theta = t$ or $\theta = 1/t$) with $\cos(t X _ {i}) \ge \cos(2\pi/7) \gt 0.62$ for all $1 \le i \le n$ while $\vert g(\theta)\vert \le 2/t \lt 0.1$, forcing $\sup _ {\theta \in \Theta}\vert\bar{g} _ {n}(\theta) - g(\theta)\vert \gt 1/2$ for every $n$. Note also that the commentary's citation 'Theorem 9.13 of van der Vaart (1998)' for case (b) is a misprint for van der Vaart (1998, Theorem 19.13) (and the intuition paragraph swaps parts (a) and (b) when describing balls vs. brackets). (2) *Completing the printed proofs of parts (a) and (c)* (compare van der Vaart (1998, Theorem 19.4), van der Vaart (1998, Example 19.8), van der Vaart and Wellner (2023, Theorem 2.4.1), and Kosorok (2008, Theorem 2.2)): For vector-valued $g = (g^{(1)}, \dots, g^{(d)})^{\prime} \in ℝ^{d}$, apply the scalar argument to each coordinate using $\Vert\bar{g} _ {n}(\theta) - g(\theta)\Vert \le \sum _ {m=1}^{d}\vert\bar{g} _ {n}^{(m)}(\theta) - g^{(m)}(\theta)\vert$. In part (a) (where $\max _ {1 \le j \le n}$ in (18.10)-(18.11) and below should read $\max _ {1 \le j \le N}$ and the second $\le$ in the lower-bracket display should read $\ge$), $\vert u _ {j}(X)\vert, \vert\ell _ {j}(X)\vert \le G(X)$ holds after replacing each bracket $[\ell _ {j}, u _ {j}]$ with $[\max(\ell _ {j}, -G), \min(u _ {j}, G)]$, and the finite-maximum right-hand side is $ℱ$-measurable, yielding convergence in outer probability $ℙ^{\ast}$ without extra separability. In part (c) (where $\text{'}{\epsilon \to 0}$' in the proof should read $\text{'}{\delta \to 0}$'), open balls $B(\theta _ {0}, \delta(\theta _ {0})/2)$ with center-dependent radii $\delta(\theta _ {0}) \gt 0$ extract a finite subcover of compact $\Theta \subset ℝ^{k}$; only $\text{pointwise-in-}\theta$ a.s. continuity ($ℙ(g(X _ {1}, \cdot) \text{ is continuous at } \theta _ {0}) = 1$ for each fixed $\theta _ {0} \in \Theta$, plus separability of $g(x, \cdot)$ so $u _ {j}(\cdot, \delta)$ and $\ell _ {j}(\cdot, \delta)$ equal countable suprema/infima over $B(\theta _ {0}, \delta/2) \cap \Theta _ {0}$ and are measurable) is needed for $u _ {j}(X _ {1}, \delta) - \ell _ {j}(X _ {1}, \delta) \to 0$ a.s. as ${\delta \downarrow 0}$; this is the engine behind the M-estimator and quantile regression ULLNs in `hansen_2022_econometrics :: Theorem 22.2` and `hansen_2022_econometrics :: Theorem 24.3`. (3) *Complete proof of omitted part (b)* (assuming pointwise separability / $P$-measurability; see van der Vaart (1998, Theorem 19.13), van der Vaart and Wellner (2023, Theorem 2.4.3), and Kosorok (2008, Theorem 8.14)): Fix ${\epsilon \gt 0}$; for $g \in ℝ^{d}$, reduce to scalar coordinates $g^{(m)}$ ($1 \le m \le d$), noting $\vert g^{(m)}(x, \theta _ {1}) - g^{(m)}(x, \theta _ {2})\vert \le \Vert g(x, \theta _ {1}) - g(x, \theta _ {2})\Vert$ so any $\epsilon$-ball for $g$ covers each $g^{(m)}$ under envelope $G$. Using Theorem A.26 and $𝔼[G(X _ {1})] \lt \infty$, choose $M \ge 1$ with $𝔼[G(X _ {1})\mathbb{1}\lbrace G(X _ {1}) \gt M\rbrace] \le \epsilon$, and split $g^{(m)} = g _ {M}^{(m)} + r _ {M}^{(m)}$ where $g _ {M}^{(m)}(x, \theta) := g^{(m)}(x, \theta)\mathbb{1}\lbrace G(x) \le M\rbrace$ has bounded envelope $G _ {M} = G\mathbb{1}\lbrace G \le M\rbrace \le M$. By Theorem 7.4, $\sup _ {\theta \in \Theta}\vert\bar{r} _ {M, n}^{(m)}(\theta) - 𝔼[r _ {M}^{(m)}(X _ {1}, \theta)]\vert \le \frac{1}{n}\sum _ {i=1}^{n}G(X _ {i})\mathbb{1}\lbrace G(X _ {i}) \gt M\rbrace + \epsilon \xrightarrow{p} 𝔼[G(X _ {1})\mathbb{1}\lbrace G(X _ {1}) \gt M\rbrace] + \epsilon \le 2\epsilon$. For any $Q$ with $\Vert G _ {M}\Vert _ {Q, 1} \gt 0$, conditioning $Q$ on $\lbrace G \le M\rbrace$ defines $\tilde{Q}(A) := Q(A \cap \lbrace G \le M\rbrace)/Q(G \le M)$ with $\Vert g _ {M}^{(m)}(\cdot, \theta _ {1}) - g _ {M}^{(m)}(\cdot, \theta _ {2})\Vert _ {Q, 1}/\Vert G _ {M}\Vert _ {Q, 1} \le d _ {\tilde{Q}, 1}(\theta _ {1}, \theta _ {2})/\Vert G\Vert _ {\tilde{Q}, 1}$, so $N _ {1}^{(g _ {M}^{(m)})}(\delta) \le N _ {1}(\delta) \lt \infty$. Introducing i.i.d. Rademacher signs $\varepsilon _ {1}, \dots, \varepsilon _ {n}$ (`hansen_2022_econometrics :: Definition (B.4 Rademacher random variable)`) independent of $X _ {1}, \dots, X _ {n}$, symmetrization (Boucheron, Lugosi, and Massart (2013, Lemma 11.4), van der Vaart and Wellner (2023, Lemma 2.3.1), Kosorok (2008, Theorem 8.8), and `hansen_2022_econometrics :: Result (Symmetrization Inequality B.44)`) gives $𝔼[\sup _ {\theta \in \Theta}\vert\bar{g} _ {M, n}^{(m)}(\theta) - 𝔼[g _ {M}^{(m)}(X _ {1}, \theta)]\vert] \le 2𝔼 _ {X}𝔼 _ {\varepsilon}[\sup _ {\theta \in \Theta}\vert\frac{1}{n}\sum _ {i=1}^{n}\varepsilon _ {i}g _ {M}^{(m)}(X _ {i}, \theta)\vert]$. Conditional on $X _ {1}, \dots, X _ {n}$ with empirical law $ℙ _ {n}$, if $\Vert G _ {M}\Vert _ {ℙ _ {n}, 1} \gt 0$, covering $\Theta$ at scale $\delta = \epsilon/M$ yields $K \le N _ {1}(\epsilon/M) \lt \infty$ centers $\theta _ {1}, \dots, \theta _ {K}$ with $L _ {1}(ℙ _ {n})$-radius $\delta\Vert G _ {M}\Vert _ {ℙ _ {n}, 1} \le \epsilon$; applying the maximal Khintchine inequality (`hansen_2022_econometrics :: Result (Maximal Khintchine Inequality B.46)` and Boucheron, Lugosi, and Massart (2013, Theorem 2.5)) to the $K$ centers bounded by $M$ gives $𝔼 _ {\varepsilon}[\sup _ {\theta \in \Theta}\vert\frac{1}{n}\sum _ {i=1}^{n}\varepsilon _ {i}g _ {M}^{(m)}(X _ {i}, \theta)\vert] \le \epsilon + M\sqrt{2\log(2K)/n} \le \epsilon + M\sqrt{2\log(2N _ {1}(\epsilon/M))/n} \to \epsilon$ as $n \to \infty$, and Markov's inequality completes the proof since ${\epsilon \gt 0}$ is arbitrary.

**Note.** Section 18.9 proves part (a) (under bracketing) and part (c) (under continuity, for scalar-valued g); part (b) (under uniform covering numbers) is not proved in the text, which refers after the statement to Theorem 9.13 of van der Vaart (1998) [a printed slip for Theorem 19.13 of van der Vaart (1998)]. Section 18.5 Uniform Law of Large Numbers. Source passage: Ch_18/Ch_18.md, lines 170-182; proof lines 423-483, 485-491; manuscript p. 362-363.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (4) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4) (5) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch18/GlivenkoCantelliAndULLN.lean#L1003-L1219). Also: [`hasFiniteBracketingCover_L1_of_compact_continuousAt`](../../../lean/Hansen_PSE/Ch18/GlivenkoCantelliAndULLN.lean#L1221-L1364), [`theorem_18_2_scalar_continuousAt`](../../../lean/Hansen_PSE/Ch18/GlivenkoCantelliAndULLN.lean#L1366-L1413), [`theorem_18_2_continuousAt`](../../../lean/Hansen_PSE/Ch18/GlivenkoCantelliAndULLN.lean#L1415-L1472), [`theorem_18_2_scalar`](../../../lean/Hansen_PSE/Ch18/GlivenkoCantelliAndULLN.lean#L893-L997)

---

### Definition (18.6 stochastic process)

**Depends on:** Definition (18.2 normalized sample average process)

**Statement.**
Recall the normalized average $\nu _ {n}(\theta)$ defined in (18.2). It is a random function over $\theta \in \Theta$, and is called a **stochastic process**. We sometimes write the process as $\nu _ {n}(\theta)$ to indicate its dependence on the argument $\theta$, and sometimes as $\nu _ {n}$ when we want to indicate the entire function. Some authors use the notation $\nu _ {n}(\cdot)$ for the latter.

**Referenced equations:**

$$
    \nu _ {n}(\theta)=\sqrt{n}\left(\bar{g} _ {n}(\theta)-𝔼\left[\bar{g} _ {n}(\theta)\right]\right)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\left(g\left(X _ {i}, \theta\right)-𝔼\left[g\left(X _ {i}, \theta\right)\right]\right) \qquad (18.2)
$$

**Note.** Section 18.6 Functional Central Limit Theory. Source passage: Ch_18/Ch_18.md, lines 198-198; manuscript p. 363.

---

### Definition (18.6 normalized empirical distribution function)

**Depends on:** Definition (18.2 normalized sample average process), Definition (18.3 empirical distribution function), Definition (18.6 stochastic process)

**Statement.**
As a leading example consider the normalized empirical distribution function (18.3).

$$
    \nu _ {n}(\theta)=\sqrt{n}\left(F _ {n}(\theta)-F(\theta)\right) . \qquad (18.5)
$$

**Referenced equations:**

$$
    F _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} \mathbb{1}\left\lbrace X _ {i} \leq \theta\right\rbrace . \qquad (18.3)
$$

**Note.** Section 18.6 Functional Central Limit Theory. Source passage: Ch_18/Ch_18.md, lines 204-208; manuscript p. 363.

---

### Definition (18.6 Kolmogorov-Smirnov statistic)

**Depends on:** Definition (18.3 empirical distribution function), Definition (18.6 normalized empirical distribution function)

**Statement.**
For example, to test the hypothesis that the distribution $F(\theta)$ is a specific distribution we can reject for large values of the Kolmogorov-Smirnov statistic $\mathrm{KS} _ {n}=\max _ {\theta}\left\vert\nu _ {n}(\theta)\right\vert$. This is the largest discrepancy between the EDF and a null distribution $F(\theta)$.

**Referenced equations:**

$$
    \nu _ {n}(\theta)=\sqrt{n}\left(F _ {n}(\theta)-F(\theta)\right) . \qquad (18.5)
$$

**Note (addendum).** Mathematical completion: Even when $F$ is continuous, $\max _ {\theta \in ℝ}\vert\nu _ {n}(\theta)\vert$ can fail to exist because $F _ {n}$ is right-continuous with upward jumps rather than continuous: for $n = 1$, $F = \mathrm{Uniform}[0, 1]$, and realization $X _ {1} = 0.6$, $\vert\nu _ {1}(\theta)\vert = \theta$ on $[0, 0.6)$ and $\vert\nu _ {1}(\theta)\vert = 1 - \theta \le 0.4$ on $[0.6, 1]$, so $\sup _ {\theta \in ℝ}\vert\nu _ {1}(\theta)\vert = \lim _ {\theta \uparrow 0.6}\vert\nu _ {1}(\theta)\vert = 0.6$ is never attained. Defining $\mathrm{KS} _ {n} := \sup _ {\theta \in ℝ}\vert\nu _ {n}(\theta)\vert$ makes $\mathrm{KS} _ {n}$ well-defined and $(\Omega, ℱ)$-measurable for every $F$ (since right-continuity gives $\sup _ {\theta \in ℝ}\vert\nu _ {n}(\theta)\vert = \sup _ {q \in ℚ}\vert\nu _ {n}(q)\vert$), and when $F$ is continuous with order statistics $X _ {(1)} \le \dots \le X _ {(n)}$ it reduces to the finite maximum $\sqrt{n}\max _ {1 \le i \le n}\max(\vert i/n - F(X _ {(i)})\vert, \vert(i - 1)/n - F(X _ {(i)})\vert)$.

**Note.** In Theorem 18.9 the book writes $\sup _ {0 \leq \theta \leq 1}$ in place of $\max _ {\theta}$ for the limit functional; for a step function $F _ {n}$ and a discontinuous or continuous $F$, $\sup _ {\theta} \vert\nu _ {n}(\theta)\vert$ is the standard general definition when the maximum need not be attained. Section 18.6 Functional Central Limit Theory. Source passage: Ch_18/Ch_18.md, lines 211-211; manuscript p. 364.

---

### Definition (18.6 uniform metric on function space)

**Depends on:** Definition (18.6 stochastic process)

**Statement.**
Let $V$ denote the space of functions from $\Theta$ to $ℝ$. The random function $\nu _ {n}$ is an element of $V$. To measure the distance between two elements in $V$ we use the $\text{uniform}{ }^{2}$ metric

$$
    \rho\left(\nu _ {1}, \nu _ {2}\right)=\sup _ {\theta \in \Theta}\left\vert\nu _ {1}(\theta)-\nu _ {2}(\theta)\right\vert . \qquad (18.6)
$$

**Note (addendum).** Mathematical completion: On the space $ℝ^{\Theta}$ of all functions from an infinite set $\Theta$ to $ℝ$, $\sup _ {\theta \in \Theta}\vert\nu _ {1}(\theta) - \nu _ {2}(\theta)\vert$ can equal $+\infty$ (so $\rho$ is only an extended metric on $ℝ^{\Theta}$). To make $(V, \rho)$ a genuine metric space—and a complete Banach space under $\Vert\nu\Vert _ {\infty} = \sup _ {\theta \in \Theta}\vert\nu(\theta)\vert$—one restricts $V$ to the space $\ell^{\infty}(\Theta)$ of bounded functions $\nu : \Theta \to ℝ$ ($\sup _ {\theta \in \Theta}\vert\nu(\theta)\vert \lt \infty$; for $ℝ^{d}$-valued processes, $\ell^{\infty}(\Theta; ℝ^{d})$ with $\sup _ {\theta \in \Theta}\Vert\nu _ {1}(\theta) - \nu _ {2}(\theta)\Vert$). For $\nu _ {n}$ in (18.2), $\nu _ {n} \in \ell^{\infty}(\Theta)$ holds whenever $g$ admits an integrable finite envelope $G$ as in Definition 18.2 since $\sup _ {\theta \in \Theta}\vert\nu _ {n}(\theta)\vert \le n^{-1/2}\sum _ {i=1}^{n}(G(X _ {i}) + 𝔼[G(X _ {1})]) \lt \infty$; note also that $(\ell^{\infty}(\Theta), \rho)$ is non-separable whenever $\Theta$ is infinite. For the $[0, 1]$ specialization applied to partial-sum processes in nonstationary time series, see `hansen_2022_econometrics :: Definition (16.2 uniform metric)`.

**Note.** Footnote 2 notes that the uniform metric is an appropriate choice when $\nu _ {n}$ is asymptotically continuous, whereas processes with jumps require an alternative metric. Section 18.6 Functional Central Limit Theory. Source passage: Ch_18/Ch_18.md, lines 214-218; manuscript p. 364.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

[Next part](part_02.md)
