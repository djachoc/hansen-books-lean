[Econometrics: records](../README.md) / [`ch29`](../ch29.md) / part 1 of 6

### Definition (29.2 big data)

**Depends on:** none

**Statement.**
**Big data** is typically used to describe datasets which are unusually large and/or complex relative to traditional applications. The definition of "large" varies across discipline and time, but typically refers to datasets with millions of observations. These datasets can arise in economics from household census data, government administrative records, and supermarket scanner data. Some challenges associated with big data are storage, transmission, and computation.

**Note.** Section 29.2 Big Data, High Dimensionality, and Machine Learning. Source passage: Ch_29/Ch_29.md, lines 15-15; manuscript p. 922.

---

### Definition (29.2 high dimensionality)

**Depends on:** none

**Statement.**
**High Dimensional** is typically used to describe datasets with an unusually large number of variables. Again the definition of "large" varies across applications, but typically refers to hundreds or thousands of variables. In the theoretical literature "high dimensionality" is used specifically for the context where $p \gt\gt n$, meaning that the number of variables $p$ greatly exceeds the number of observations $n$.

**Note.** Section 29.2 Big Data, High Dimensionality, and Machine Learning. Source passage: Ch_29/Ch_29.md, lines 17-17; manuscript p. 922.

---

### Definition (29.2 machine learning)

**Depends on:** none

**Statement.**
**Machine Learning** is typically used to describe a set of algorithmic approaches to statistical learning. The methods are primarily focused on point prediction in settings with unknown structure. Machine learning methods generally allow for large sample sizes, large number of variables, and unknown structural form. The early literature was algorithmic with no associated statistical theory. This was followed by a statistical literature examining the properties of machine learning methods, mostly providing convergence rates under **sparsity** assumptions. Only recently has the literature expanded to include inference.

**Note.** Section 29.2 Big Data, High Dimensionality, and Machine Learning. Source passage: Ch_29/Ch_29.md, lines 19-19; manuscript p. 922.

---

### Definition (29.2 supervised unsupervised and classification learning)

**Depends on:** Definition (29.2 high dimensionality), Definition (29.2 machine learning)

**Statement.**
Machine learning embraces a large and diverse set of tools for a variety of settings, including **supervised learning** (prediction rules for $Y$ given high-dimensional $X$ ), **unsupervised learning** (uncovering structure amongst high-dimensional $X$ ), and **classification** (discrete choice analysis with high-dimensional predictors). In this chapter we focus on supervised learning as it is a natural extension of linear regression.

**Note.** Section 29.2 Big Data, High Dimensionality, and Machine Learning. Source passage: Ch_29/Ch_29.md, lines 21-21; manuscript p. 922-923.

---

### Definition (29.3 high-dimensional regression)

**Depends on:** Definition (29.2 high dimensionality)

**Statement.**
We are familiar with the linear regression model $Y=X^{\prime} \beta+e$ where $X$ and $\beta$ are $p \times 1$ vectors ${ }^{1}$. In conventional regression models we are accustomed to thinking of the number of variables $p$ as small relative to the sample size $n$. Traditional parametric asymptotic theory assumes that $p$ is fixed as $n \rightarrow \infty$ which is typically interpreted as implying that $p$ is much smaller than $n$. Nonparametric regression theory assumes that $p \rightarrow \infty$ but at a much slower rate than $n$. This is interpreted as $p$ being moderately large but still much smaller than $n$. **High-dimensional regression** is used to describe the context where $p$ is very large, including the case where $p$ is larger than $n$. It even includes the case where $p$ is exponentially larger than $n$.

**Note (addendum).** Mathematical completion: Formalize high-dimensional regression as a triangular array $(Y _ {i n}, X _ {i n}) _ {i=1}^{n}$ on a sequence of probability spaces with $X _ {in} \in ℝ^{p _ {n}}$ and $\beta = \beta _ {n} \in ℝ^{p _ {n}}$, where the dimension $p _ {n}$ may grow with $n$ up to $\log p _ {n} = o(n)$. When $p \gt n$, $\mathop{\mathrm{rank}}\nolimits(𝑿^{\prime}𝑿) = \mathop{\mathrm{rank}}\nolimits(𝑿) \le n \lt p$, so by the rank-nullity theorem $\dim\ker(𝑿) = p - \mathop{\mathrm{rank}}\nolimits(𝑿) \ge p - n \ge 1$; consequently, the unpenalized normal equations $𝑿^{\prime}𝑿b = 𝑿^{\prime}𝒀$ admit an affine solution subspace $b _ {0} + \ker(𝑿)$ of dimension at least $p - n$ rather than a unique least squares estimator.

**Note.** Footnote 1 notes that in this chapter the regressor dimension is denoted by $p$ rather than $k$, following the machine learning literature. Section 29.3 High Dimensional Regression. Source passage: Ch_29/Ch_29.md, lines 31-31; manuscript p. 923.

---

### Definition (29.4 vector p-norms and 0-norm)

**Depends on:** none

**Statement.**
For discussion of ridge and Lasso regression we will be making extensive use of the 1-norm and 2-norm, so it is useful to review the definition of the general p-norm. For a vector $a=\left(a _ {1}, \ldots, a _ {k}\right)^{\prime}$ the p-norm ( $p \geq 1$ ) is

$$
    \Vert a\Vert _ {p}=\left(\sum _ {j=1}^{k}\left\vert a _ {j}\right\vert^{p}\right)^{1 / p} .
$$

Important special cases include the 1-norm

$$
    \Vert a\Vert _ {1}=\sum _ {j=1}^{k}\left\vert a _ {j}\right\vert,
$$

the 2-norm

$$
    \Vert a\Vert _ {2}=\left(\sum _ {j=1}^{k} \mkern0mu a _ {j}^{2}\right)^{1 / 2},
$$

and the sup-norm

$$
    \Vert a\Vert _ {\infty}=\max _ {1 \leq j \leq k}\left\vert a _ {j}\right\vert .
$$

We also define the "0-norm"

$$
    \Vert a\Vert _ {0}=\sum _ {j=1}^{k} \mathbb{1}\left\lbrace a _ {j} \neq 0\right\rbrace,
$$

the number of non-zero elements. This is only heuristically labeled as a "norm".

**Note (addendum).** Mathematical completion: For $k \ge 1$ and $1 \le p \le \infty$, $\Vert\cdot\Vert _ {p}$ is a bona fide norm on $ℝ^{k}$ (`PiLp` in `Mathlib`), satisfying nonnegativity, definiteness ($\Vert a\Vert _ {p} = 0 \iff a = 0$), absolute homogeneity ($\Vert\alpha a\Vert _ {p} = \vert\alpha\vert\thinspace\Vert a\Vert _ {p}$ for all $\alpha \in ℝ$), and the triangle inequality (`Result (29.4 Minkowski inequality)`). By contrast, the sparsity-counting functional $\Vert a\Vert _ {0} = \sum _ {j=1}^{k} \mathbb{1}\lbrace a _ {j} \ne 0\rbrace = \vert\mathop{\mathrm{supp}}\nolimits(a)\vert$ (`Finset.card` of $\mathop{\mathrm{supp}}\nolimits(a) := \lbrace j : a _ {j} \ne 0\rbrace$) is neither a norm nor a seminorm because it violates positive homogeneity for ${\vert\alpha\vert \notin \lbrace0, 1\rbrace}$ (for example, $\Vert2a\Vert _ {0} = \Vert a\Vert _ {0} \ne 2\Vert a\Vert _ {0}$ whenever $a \ne 0$), although $(a, b) \mapsto \Vert a - b\Vert _ {0}$ is the discrete Hamming metric on $ℝ^{k}$ satisfying subadditivity $\Vert a + b\Vert _ {0} \le \Vert a\Vert _ {0} + \Vert b\Vert _ {0}$ and $\lim _ {p \downarrow 0} \sum _ {j=1}^{k} \vert a _ {j}\vert^{p} = \Vert a\Vert _ {0}$ (with $0^{0} := 0$).

**Note.** Section 29.4 p-norms. Source passage: Ch_29/Ch_29.md, lines 40-70; manuscript p. 924.

---

### Result (29.4 p-norm additivity)

**Depends on:** Definition (29.4 vector p-norms and 0-norm)

**Regime.** Deterministic; partitioned real vector and p >= 1.

**Delivers.** Additivity of p-th powers of the p-norm across subvectors.

**Statement.**
The p-norm satisfies the following additivity property. If $a=\left(a _ {0}, a _ {1}\right)$ then

$$
    \Vert a\Vert _ {p}^{p}=\left\Vert a _ {0}\right\Vert _ {p}^{p}+\left\Vert a _ {1}\right\Vert _ {p}^{p} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $\ell _ {p}^{p}$ block additivity): Assume integers $k _ {0}, k _ {1} \ge 0$ with $k = k _ {0} + k _ {1} \ge 1$, subvectors $a _ {0} = (a _ {1}, \dots, a _ {k _ {0}})^{\prime} \in ℝ^{k _ {0}}$ and $a _ {1} = (a _ {k _ {0}+1}, \dots, a _ {k})^{\prime} \in ℝ^{k _ {1}}$ (interpreting an empty sum as ${0}$), concatenated vector $a = (a _ {0}^{\prime}, a _ {1}^{\prime})^{\prime} \in ℝ^{k}$, and finite exponent $1 \le p \lt \infty$ (more generally any $0 \lt p \lt \infty$). Splitting the finite index set $\lbrace1, \dots, k\rbrace = \lbrace1, \dots, k _ {0}\rbrace \sqcup \lbrace k _ {0} + 1, \dots, k\rbrace$ (`Fin.sum_univ_add` in `Mathlib`) yields $\Vert a\Vert _ {p}^{p} = \sum _ {j=1}^{k} \vert a _ {j}\vert^{p} = \sum _ {j=1}^{k _ {0}} \vert a _ {j}\vert^{p} + \sum _ {j=k _ {0}+1}^{k} \vert a _ {j}\vert^{p} = \Vert a _ {0}\Vert _ {p}^{p} + \Vert a _ {1}\Vert _ {p}^{p}$. Disjoint block additivity also holds for the counting functional $\Vert a\Vert _ {0} = \Vert a _ {0}\Vert _ {0} + \Vert a _ {1}\Vert _ {0}$, whereas at $p = \infty$ it is replaced by $\Vert a\Vert _ {\infty} = \max\lbrace\Vert a _ {0}\Vert _ {\infty}, \Vert a _ {1}\Vert _ {\infty}\rbrace$; moreover, for $1 \lt p \lt \infty$, $\Vert a\Vert _ {p} = (\Vert a _ {0}\Vert _ {p}^{p} + \Vert a _ {1}\Vert _ {p}^{p})^{1/p} \lt \Vert a _ {0}\Vert _ {p} + \Vert a _ {1}\Vert _ {p}$ whenever $a _ {0} \ne 0$ and $a _ {1} \ne 0$, so $p = 1$ is the unique norm exponent delivering norm-level block separability $\Vert a\Vert _ {1} = \Vert a _ {0}\Vert _ {1} + \Vert a _ {1}\Vert _ {1}$ (used in (29.32) of `Theorem 29.3`).

**Note.** Section 29.4 p-norms. Source passage: Ch_29/Ch_29.md, lines 72-76; manuscript p. 924.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/VectorNorms.lean#L12-L19)

---

### Result (29.4 Holder inequality)

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Result (Hölder's Inequality B.11)

**Regime.** Deterministic; conformable real vectors with conjugate exponents 1/p + 1/q = 1 (including p = 1 and q = infinity).

**Delivers.** Upper bound on inner product &#124;a'b&#124; in terms of dual p- and q-norms.

**Statement.**
The following inequalities are useful. The Hölder inequality for ${1} / p+1 / q=1$ is

$$
    \left\vert a^{\prime} b\right\vert \leq\Vert a\Vert _ {p}\Vert b\Vert _ {q} . \qquad (29.1)
$$

The case $p=1$ and $q=\infty$ is

$$
    \left\vert a^{\prime} b\right\vert \leq\Vert a\Vert _ {1}\Vert b\Vert _ {\infty} . \qquad (29.2)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of vector Hölder inequality): Assume $k \ge 1$, $a, b \in ℝ^{k}$, and extended real conjugate exponents $p, q \in [1, \infty]$ satisfying ${1}/p + 1/q = 1$ with $1/\infty := 0$ (`Real.inner_le_Lp_mul_Lq` in `Mathlib`; `Result (Hölder's Inequality B.11)`; Horn and Johnson (2012, Section 5.1)). *Case 1 (*$p = 1, q = \infty$ *or* $p = \infty, q = 1$): By `Result (Triangle Inequality B.1)` and $\vert b _ {j}\vert \le \max _ {1 \le \ell \le k} \vert b _ {\ell}\vert = \Vert b\Vert _ {\infty}$ for each $1 \le j \le k$, $\vert a^{\prime}b\vert = \vert\sum _ {j=1}^{k} a _ {j}b _ {j}\vert \le \sum _ {j=1}^{k} \vert a _ {j}\vert\thinspace\vert b _ {j}\vert \le (\sum _ {j=1}^{k} \vert a _ {j}\vert)\Vert b\Vert _ {\infty} = \Vert a\Vert _ {1}\Vert b\Vert _ {\infty}$, proving (29.2) (with dual sharpness $\sup _ {\Vert a\Vert _ {1} \le 1} \vert a^{\prime}b\vert = \Vert b\Vert _ {\infty}$, attained at $a = \mathop{\mathrm{sgn}}\nolimits(b _ {j^{\ast}})e _ {j^{\ast}}$ for $\vert b _ {j^{\ast}}\vert = \Vert b\Vert _ {\infty}$). *Case 2 (*$1 \lt p, q \lt \infty$): If $\Vert a\Vert _ {p} = 0$ or $\Vert b\Vert _ {q} = 0$, then $a = 0$ or $b = 0$ and $\vert a^{\prime}b\vert = 0 = \Vert a\Vert _ {p}\Vert b\Vert _ {q}$. If $\Vert a\Vert _ {p} \gt 0$ and $\Vert b\Vert _ {q} \gt 0$, set $\tilde{a} _ {j} := \vert a _ {j}\vert/\Vert a\Vert _ {p}$ and $\tilde{b} _ {j} := \vert b _ {j}\vert/\Vert b\Vert _ {q}$; applying Young's inequality (`Result (Geometric Mean Inequality B.4)`) with weights ${1}/p + 1/q = 1$ gives $\tilde{a} _ {j}\tilde{b} _ {j} = (\tilde{a} _ {j}^{p})^{1/p}(\tilde{b} _ {j}^{q})^{1/q} \le \tilde{a} _ {j}^{p}/p + \tilde{b} _ {j}^{q}/q$, and summing over $j = 1, \dots, k$ yields $(\Vert a\Vert _ {p}\Vert b\Vert _ {q})^{-1}\sum _ {j=1}^{k} \vert a _ {j}b _ {j}\vert \le \frac{1}{p}\sum _ {j=1}^{k} \tilde{a} _ {j}^{p} + \frac{1}{q}\sum _ {j=1}^{k} \tilde{b} _ {j}^{q} = \frac{1}{p} + \frac{1}{q} = 1$, whence $\vert a^{\prime}b\vert \le \sum _ {j=1}^{k} \vert a _ {j}b _ {j}\vert \le \Vert a\Vert _ {p}\Vert b\Vert _ {q}$. Conjugacy ${1}/p + 1/q = 1$ cannot be dropped: for $k = 2$, $a = b = (1, 1)^{\prime}$, and $p = q = 3$, $\vert a^{\prime}b\vert = 2 \gt 2^{2/3} = \Vert a\Vert _ {3}\Vert b\Vert _ {3}$.

**Note.** Section 29.4 p-norms. Source passage: Ch_29/Ch_29.md, lines 78-88; manuscript p. 924.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/VectorNorms.lean#L21-L35)

---

### Result (29.4 Minkowski inequality)

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Result (Minkowski's Inequality B.13)

**Regime.** Deterministic; conformable real vectors and p >= 1.

**Delivers.** Triangle inequality for the vector p-norm.

**Statement.**
The Minkowski inequality for $p \geq 1$ is

$$
    \Vert a+b\Vert _ {p} \leq\Vert a\Vert _ {p}+\Vert b\Vert _ {p} . \qquad (29.3)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of vector Minkowski inequality): Assume $k \ge 1$, $a, b \in ℝ^{k}$, and $p \in [1, \infty]$ (`Real.Lp_add_le` in `Mathlib`; `Result (Minkowski's Inequality B.13)`; Horn and Johnson (2012, Eq. (B9))). For $p = 1$, summing $\vert a _ {j} + b _ {j}\vert \le \vert a _ {j}\vert + \vert b _ {j}\vert$ (`Result (Triangle Inequality B.1)`) over $1 \le j \le k$ gives $\Vert a + b\Vert _ {1} \le \Vert a\Vert _ {1} + \Vert b\Vert _ {1}$; for $p = \infty$, $\vert a _ {j} + b _ {j}\vert \le \Vert a\Vert _ {\infty} + \Vert b\Vert _ {\infty}$ for every $j$ gives $\Vert a + b\Vert _ {\infty} \le \Vert a\Vert _ {\infty} + \Vert b\Vert _ {\infty}$. For $1 \lt p \lt \infty$, if $\Vert a + b\Vert _ {p} = 0$ then (29.3) is trivial; otherwise $\Vert a + b\Vert _ {p} \gt 0$, and setting $q := p/(p - 1) \in (1, \infty)$ (${1}/p + 1/q = 1$, $(p - 1)q = p$) and $c _ {j} := \vert a _ {j} + b _ {j}\vert^{p-1}$ gives $\Vert c\Vert _ {q} = (\sum _ {j=1}^{k} \vert a _ {j} + b _ {j}\vert^{(p-1)q})^{1/q} = \Vert a + b\Vert _ {p}^{p-1} \gt 0$. Applying `Result (29.4 Holder inequality)` twice to $\vert a _ {j} + b _ {j}\vert^{p} \le \vert a _ {j}\vert c _ {j} + \vert b _ {j}\vert c _ {j}$ yields $\Vert a + b\Vert _ {p}^{p} \le \sum _ {j=1}^{k} \vert a _ {j}\vert c _ {j} + \sum _ {j=1}^{k} \vert b _ {j}\vert c _ {j} \le (\Vert a\Vert _ {p} + \Vert b\Vert _ {p})\Vert a + b\Vert _ {p}^{p-1}$, and dividing by $\Vert a + b\Vert _ {p}^{p-1} \gt 0$ proves (29.3); applying (29.3) to $(a - b) + b$ yields the reverse triangle inequality $\vert\Vert a\Vert _ {p} - \Vert b\Vert _ {p}\vert \le \Vert a - b\Vert _ {p}$. The restriction $p \ge 1$ is sharp: for $0 \lt p \lt 1$, $\Vert\cdot\Vert _ {p}$ violates subadditivity (at $k = 2, p = 1/2, a = (1, 0)^{\prime}, b = (0, 1)^{\prime}$, $\Vert a + b\Vert _ {1/2} = 4 \gt 2 = \Vert a\Vert _ {1/2} + \Vert b\Vert _ {1/2}$), making $p = 1$ (Lasso) the smallest exponent for which $\Vert\beta\Vert _ {p}$ is convex.

**Note.** Section 29.4 p-norms. Source passage: Ch_29/Ch_29.md, lines 90-94; manuscript p. 924.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/VectorNorms.lean#L37-L41)

---

### Result (29.4 p-norm monotonicity)

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Result (Norm Monotonicity B.8)

**Regime.** Deterministic; real vector and p >= 1.

**Delivers.** Monotone ordering of 1-norm, 2-norm, and sup-norm.

**Statement.**
The p-norms for $p \geq 1$ satisfy norm monotonicity. In particular

$$
    \Vert a\Vert _ {1} \geq\Vert a\Vert _ {2} \geq\Vert a\Vert _ {\infty} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $\ell _ {p}$ monotonicity): Assume $k \ge 1$ and $a \in ℝ^{k}$; more generally, $\Vert a\Vert _ {\infty} \le \Vert a\Vert _ {s} \le \Vert a\Vert _ {t}$ for all $0 \lt t \le s \lt \infty$ (`Result (Norm Monotonicity B.8)`; `hansen_2022_probabilitystatistics :: Theorem 2.15`). If $a = 0$, all norms vanish. If $a \ne 0$, first observe $\Vert a\Vert _ {\infty} = \max _ {1 \le j \le k} \vert a _ {j}\vert = (\max _ {1 \le j \le k} \vert a _ {j}\vert^{s})^{1/s} \le (\sum _ {j=1}^{k} \vert a _ {j}\vert^{s})^{1/s} = \Vert a\Vert _ {s}$ (with $\lim _ {s \to \infty} \Vert a\Vert _ {s} = \Vert a\Vert _ {\infty}$ since $\Vert a\Vert _ {\infty} \le \Vert a\Vert _ {s} \le k^{1/s}\Vert a\Vert _ {\infty}$). Next, for $0 \lt t \le s \lt \infty$, set $u _ {j} := \vert a _ {j}\vert/\Vert a\Vert _ {t} \in [0, 1]$ so $\sum _ {j=1}^{k} u _ {j}^{t} = 1$; because $s - t \ge 0$ and $0 \le u _ {j} \le 1$, we have $u _ {j}^{s} = u _ {j}^{t}u _ {j}^{s-t} \le u _ {j}^{t}$ for each $j$, hence $\sum _ {j=1}^{k} (\vert a _ {j}\vert/\Vert a\Vert _ {t})^{s} \le \sum _ {j=1}^{k} u _ {j}^{t} = 1$, and raising both sides to the power $1/s \gt 0$ yields $\Vert a\Vert _ {s} \le \Vert a\Vert _ {t}$. Specializing to $t = 1, s = 2$ gives $\Vert a\Vert _ {1} \ge \Vert a\Vert _ {2} \ge \Vert a\Vert _ {\infty}$, with equality iff $a$ has at most one nonzero entry (and dimension-dependent reverse bounds $\Vert a\Vert _ {1} \le \sqrt{k}\thinspace\Vert a\Vert _ {2} \le k\Vert a\Vert _ {\infty}$).

**Note.** Section 29.4 p-norms. Source passage: Ch_29/Ch_29.md, lines 96-100; manuscript p. 924.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/VectorNorms.lean#L43-L67)

---

### Result (29.4 1-norm bound via 2-norm and 0-norm)

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Result (29.4 Holder inequality)

**Regime.** Deterministic; real k-vector.

**Delivers.** Upper bound &#124;&#124;a&#124;&#124;\_1 <= &#124;&#124;a&#124;&#124;\_2 &#124;&#124;a&#124;&#124;\_0^{1/2}.

**Statement.**

$$
    \Vert a\Vert _ {1}=\sum _ {j=1}^{k}\left\vert a _ {j}\right\vert \mathbb{1}\left\lbrace a _ {j} \neq 0\right\rbrace \leq\Vert a\Vert _ {2}\Vert a\Vert _ {0}^{1 / 2} . \qquad (29.4)
$$

**Referenced equations:**

$$
    \left\vert a^{\prime} b\right\vert \leq\Vert a\Vert _ {p}\Vert b\Vert _ {q} . \qquad (29.1)
$$

**Proof.**
Applying Hölder's (29.1) we also have the inequality

$$
    \Vert a\Vert _ {1}=\sum _ {j=1}^{k}\left\vert a _ {j}\right\vert \mathbb{1}\left\lbrace a _ {j} \neq 0\right\rbrace \leq\Vert a\Vert _ {2}\Vert a\Vert _ {0}^{1 / 2} . \qquad (29.4)
$$

**Note (addendum).** Mathematical completion: Assume $k \ge 1$ and $a \in ℝ^{k}$. To invoke `Result (29.4 Holder inequality)` (29.1) explicitly at $p = q = 2$ (`Result (Schwarz Inequality B.12)`), define $\tilde{a} := (\vert a _ {1}\vert, \dots, \vert a _ {k}\vert)^{\prime} \in ℝ^{k}$ and the support indicator vector $d := (\mathbb{1}\lbrace a _ {1} \ne 0\rbrace, \dots, \mathbb{1}\lbrace a _ {k} \ne 0\rbrace)^{\prime} \in \lbrace0, 1\rbrace^{k}$. Because $\vert a _ {j}\vert\mathbb{1}\lbrace a _ {j} \ne 0\rbrace = \vert a _ {j}\vert$ for every $j$ and $\mathbb{1}\lbrace a _ {j} \ne 0\rbrace^{2} = \mathbb{1}\lbrace a _ {j} \ne 0\rbrace$, we have $\Vert a\Vert _ {1} = \tilde{a}^{\prime}d \le \Vert\tilde{a}\Vert _ {2}\Vert d\Vert _ {2} = \Vert a\Vert _ {2}(\sum _ {j=1}^{k} \mathbb{1}\lbrace a _ {j} \ne 0\rbrace)^{1/2} = \Vert a\Vert _ {2}\Vert a\Vert _ {0}^{1/2}$, with equality iff all nonzero entries of $a$ share a common magnitude $\vert a _ {j}\vert = c \gt 0$. More generally, for any index set $S \supseteq \mathop{\mathrm{supp}}\nolimits(a)$ of cardinality $\vert S\vert = s$, replacing $d$ by $(\mathbb{1}\lbrace j \in S\rbrace) _ {j=1}^{k}$ yields $\Vert a\Vert _ {1} \le \sqrt{s}\thinspace\Vert a\Vert _ {2}$ (used when $\widehat{\beta} _ {1} - \beta _ {1}$ has zeros at coordinates where $\widehat{\beta} _ {1,j} = \beta _ {1,j}$ in `Theorem 29.3`).

**Note.** The derivation via Holder's inequality (29.1) is given inline in the lead-in sentence and display. Section 29.4 p-norms. Source passage: Ch_29/Ch_29.md, lines 104-106; proof lines 102-106; manuscript p. 924.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/VectorNorms.lean#L69-L81)

---

### Definition (29.5 ridge regression estimator)

**Depends on:** none

**Statement.**
As discussed in the previous section, when $p$ is large the least squares coefficient estimate can be numerically unreliable due to an ill-conditioned $𝑿^{\prime} 𝑿$. As a numerical improvement, Hoerl and Kennard (1970) proposed the **ridge regression estimator**

$$
    \widehat{\beta} _ {\text {ridge }}=\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} 𝑿^{\prime} 𝒀
$$

where ${\lambda\gt0}$ is called the ridge parameter. This estimator has the property that it is well-defined and does not suffer from multicollinearity or ill-conditioning. This even holds if $p\gt n$! That is, the ridge regression estimator is well-defined even when the number of regressors exceeds the sample size.

The ridge parameter $\lambda$ controls the extent of shrinkage, and can be viewed as a tuning parameter. We discuss how to select $\lambda$ below.

**Note (addendum).** Mathematical completion: For any $𝑿 \in ℝ^{n \times p}$, $𝒀 \in ℝ^{n}$, and ${\lambda \gt 0}$, `Result (29.5 full rank of ridge inverse)` guarantees $𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p} \gt 0$, so $\widehat{\beta} _ {\mathrm{ridge}}(\lambda)$ is uniquely defined on $ℝ^{p}$. Premultiplying $(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})𝑿^{\prime} = 𝑿^{\prime}(𝑿𝑿^{\prime} + \lambda 𝑰 _ {n})$ by $(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})^{-1}$ and postmultiplying by $(𝑿𝑿^{\prime} + \lambda 𝑰 _ {n})^{-1}$ yields the exact push-through (kernel-ridge) identity $\widehat{\beta} _ {\mathrm{ridge}}(\lambda) = 𝑿^{\prime}(𝑿𝑿^{\prime} + \lambda 𝑰 _ {n})^{-1}𝒀$, which reduces computation when $p \gg n$ from $O(p^{3})$ to $O(n^{3})$ and shows $\widehat{\beta} _ {\mathrm{ridge}}(\lambda) \in \mathop{\mathrm{row}}\nolimits(𝑿) = \ker(𝑿)^{\perp}$ for all ${\lambda \gt 0}$, with $\lim _ {\lambda \downarrow 0} \widehat{\beta} _ {\mathrm{ridge}}(\lambda) = 𝑿^{\dagger}𝒀$ (the Moore–Penrose $\text{minimum-}\ell _ {2}$-norm least squares solution) and $\lim _ {\lambda \to \infty} \widehat{\beta} _ {\mathrm{ridge}}(\lambda) = 0$.

**Note.** Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 112-120; manuscript p. 925.

**Note (references).** (1) Hoerl, Arthur E. and Robert W. Kennard (1970): “Ridge regression: Biased estimation for nonorthogonal problems,” *Technometrics*, 12, 55-67. · [DOI 10.1080/00401706.1970.10488634](https://doi.org/10.1080/00401706.1970.10488634)

---

### Result (29.5 full rank of ridge inverse)

**Depends on:** Definition (29.5 ridge regression estimator)

**Regime.** Deterministic; design matrix X and ridge parameter lambda > 0.

**Delivers.** Strict positivity of eigenvalues and full rank of X'X + lambda I_p.

**Statement.**
Thus all eigenvalues are bounded away from zero so $𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}$ is full rank and well-conditioned.

**Proof.**
To see how ${\lambda\gt0}$ ensures that the inverse problem is solved, use the spectral decomposition to write $𝑿^{\prime} 𝑿=𝑯^{\prime} 𝑫 𝑯$ where $𝑯$ is orthonormal and $𝑫=\mathop{\mathrm{diag}}\nolimits\left\lbrace r _ {1}, \ldots, r _ {p}\right\rbrace$ is a diagonal matrix with the eigenvalues $r _ {j}$ of $𝑿^{\prime} 𝑿$ on the diagonal. Set $\Lambda=\lambda 𝑰 _ {p}$. We can write

$$
    𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}=𝑯^{\prime} 𝑫 𝑯+\lambda 𝑯^{\prime} 𝑯=𝑯^{\prime}(𝑫+\Lambda) 𝑯
$$

which has strictly positive eigenvalues $r _ {j}+\lambda\gt0$.

**Note (addendum).** Mathematical completion: Assume $𝑿 \in ℝ^{n \times p}$ ($n, p \ge 1$, allowing $p \gt n$ and arbitrary $\mathop{\mathrm{rank}}\nolimits(𝑿) = r \le \min(n, p){}$) and ${\lambda \gt 0}$. Since $𝑿^{\prime}𝑿$ is real symmetric (`Theorem A.2`; Horn and Johnson (2012, Theorem 4.1.5)) and positive semidefinite ($b^{\prime}𝑿^{\prime}𝑿b = \Vert 𝑿b\Vert _ {2}^{2} \ge 0$ for all $b \in ℝ^{p}$), its eigenvalues satisfy $r _ {j} \ge 0$ ($j = 1, \dots, p$), with at least $p - \min(n, p)$ zero eigenvalues when $p \gt n$. Shifting by $\lambda 𝑰 _ {p}$ with ${\lambda \gt 0}$ makes every eigenvalue $r _ {j} + \lambda \ge \lambda \gt 0$, so $\det(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p}) = \prod _ {j=1}^{p}(r _ {j} + \lambda) \ge \lambda^{p} \gt 0$, $𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p}$ is symmetric positive definite (`Matrix.PosDef`), $\Vert(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})^{-1}\Vert _ {2} \le \lambda^{-1}$, and its spectral condition number is $\kappa _ {2}(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p}) = (r _ {\max} + \lambda)/(r _ {\min} + \lambda) \le 1 + r _ {\max}/\lambda \lt \infty$. Under the singular value decomposition $𝑿 = 𝑼𝑺𝑽^{\prime}$ with nonzero singular values $d _ {1} \ge \dots \ge d _ {r} \gt 0$ ($r _ {j} = d _ {j}^{2}$ for $j \le r$), $\widehat{\beta} _ {\mathrm{ridge}} = \sum _ {j=1}^{r} \frac{d _ {j}}{d _ {j}^{2} + \lambda}(𝒖 _ {j}^{\prime}𝒀)𝒗 _ {j}$ and $𝑿\widehat{\beta} _ {\mathrm{ridge}} = \sum _ {j=1}^{r} \frac{d _ {j}^{2}}{d _ {j}^{2} + \lambda}(𝒖 _ {j}^{\prime}𝒀)𝒖 _ {j}$ apply Tikhonov filter factors $\frac{d _ {j}^{2}}{d _ {j}^{2} + \lambda} \in (0, 1)$. Strict positivity ${\lambda \gt 0}$ cannot be dropped when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt p$: at $\lambda = 0$ with $n = 1, p = 2, 𝑿 = (1, 1)$, $𝑿^{\prime}𝑿$ has eigenvalue ${0}$ and is singular.

**Note.** The spectral decomposition argument immediately precedes the statement. Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 129-129; proof lines 122-128; manuscript p. 925.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/Ridge.lean#L17-L30)

---

### Definition (29.5 penalized least squares criterion)

**Depends on:** Definition (29.4 vector p-norms and 0-norm)

**Statement.**
The second motivation is based on penalization. When $𝑿^{\prime} 𝑿$ is ill-conditioned its inverse is **ill-posed**. Techniques to deal with ill-posed estimators are called **regularization** and date back to Tikhonov (1943). A leading method is penalization. Consider the sum of squared errors penalized by the squared 2-norm of the coefficient vector

$$
    \mathop{\mathrm{SSE}}\nolimits _ {2}(\beta, \lambda)=(𝒀-𝑿 \beta)^{\prime}(𝒀-𝑿 \beta)+\lambda \beta^{\prime} \beta=\Vert 𝒀-𝑿 \beta\Vert _ {2}^{2}+\lambda\Vert\beta\Vert _ {2}^{2} .
$$

The minimizer of $\mathop{\mathrm{SSE}}\nolimits _ {2}(\beta, \lambda)$ is a regularized least squares estimator.

**Note (addendum).** Mathematical completion: For any $𝑿 \in ℝ^{n \times p}$, $𝒀 \in ℝ^{n}$, and ${\lambda \gt 0}$, the Tikhonov objective $\beta \mapsto \mathop{\mathrm{SSE}}\nolimits _ {2}(\beta, \lambda) = \Vert 𝒀 - 𝑿\beta\Vert _ {2}^{2} + \lambda\Vert\beta\Vert _ {2}^{2}$ is $C^{\infty}$, coercive ($\mathop{\mathrm{SSE}}\nolimits _ {2}(\beta, \lambda) \ge \lambda\Vert\beta\Vert _ {2}^{2} \to \infty$ as $\Vert\beta\Vert _ {2} \to \infty$), and ${2\lambda}$-strongly convex on $ℝ^{p}$ regardless of whether $p \gt n$ or $𝑿$ is rank-deficient, ensuring existence, uniqueness, and continuous dependence on $(𝒀, 𝑿, \lambda)$ (hence Borel measurability) of its global minimizer on all of $ℝ^{p}$.

**Note.** Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 131-137; manuscript p. 925.

**Note (references).** (1) Tikhonov, Andrey Nikolayevich (1943): “On the stability of inverse problems,” *Doklady Akademii Nauk SSSR*, 39, 195-198.

---

### Result (29.5 ridge as penalized least squares)

**Depends on:** Definition (29.5 ridge regression estimator), Definition (29.5 penalized least squares criterion)

**Regime.** Deterministic; quadratic penalized least squares criterion with lambda > 0.

**Delivers.** Equivalence of the 2-norm penalized least squares minimizer and the ridge regression estimator.

**Statement.**
Thus the regularized (penalized) least squares estimator equals ridge regression. This shows that the ridge regression estimator minimizes the sum of squared errors subject to a penalty on the squared 2-norm of the regression coefficient. Penalizing large coefficient vectors keeps the latter from being too large and erratic. Hence one interpretation of $\lambda$ is as a penalty on the magnitude of the coefficient vector.

**Proof.**
The first order condition for minimization of $\mathop{\mathrm{SSE}}\nolimits _ {2}(\beta, \lambda)$ over $\beta$ is

$$
    -2 𝑿^{\prime}(𝒀-𝑿 \beta)+2 \lambda \beta=0 . \qquad (29.5)
$$

The solution is $\widehat{\beta} _ {\text {ridge }}$.

**Note (addendum).** Mathematical completion: Assume $𝑿 \in ℝ^{n \times p}$, $𝒀 \in ℝ^{n}$, and ${\lambda \gt 0}$. First-order stationarity (29.5) characterizes critical points, while global unique minimization on $ℝ^{p}$ (even when $p \gt n$) follows from positive definiteness of the Hessian $\nabla _ {\beta}^{2}\mathop{\mathrm{SSE}}\nolimits _ {2}(\beta, \lambda) = 2(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p}) \ge 2\lambda 𝑰 _ {p} \gt 0$, or directly without calculus by completing the square around $\widehat{\beta} _ {\mathrm{ridge}} = (𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})^{-1}𝑿^{\prime}𝒀$: using $(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})\widehat{\beta} _ {\mathrm{ridge}} = 𝑿^{\prime}𝒀$, every $\beta \in ℝ^{p}$ satisfies $\mathop{\mathrm{SSE}}\nolimits _ {2}(\beta, \lambda) - \mathop{\mathrm{SSE}}\nolimits _ {2}(\widehat{\beta} _ {\mathrm{ridge}}, \lambda) = (\beta - \widehat{\beta} _ {\mathrm{ridge}})^{\prime}(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})(\beta - \widehat{\beta} _ {\mathrm{ridge}}) \ge \lambda\Vert\beta - \widehat{\beta} _ {\mathrm{ridge}}\Vert _ {2}^{2} \gt 0$ for all $\beta \ne \widehat{\beta} _ {\mathrm{ridge}}$. When $\lambda = 0$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt p$, uniqueness fails along $\widehat{\beta} + \ker(𝑿)$.

**Note.** The first-order condition derivation immediately precedes the statement. Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 146-146; proof lines 139-145; manuscript p. 925.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/Ridge.lean#L44-L78)

---

### Result (29.5 dual constrained ridge minimization)

**Depends on:** Definition (29.5 ridge regression estimator), Result (29.5 ridge as penalized least squares)

**Regime.** Deterministic; constrained least squares over beta'beta <= tau with tau > 0.

**Delivers.** Equivalence of 2-norm constrained least squares and ridge regression, plus the mapping between lambda and tau.

**Statement.**
Minimization subject to a penalty has a dual representation as constrained minimization. The latter is

$$
    \min _ {\beta^{\prime} \beta \leq \tau}(𝒀-𝑿 \beta)^{\prime}(𝒀-𝑿 \beta)
$$

The practical difference between the penalization and constraint problems is that in the first you specify the ridge parameter $\lambda$ while in the second you specify the constraint parameter $\tau$. They are connected because the values of $\lambda$ and $\tau$ satisfy the relationship

$$
    𝒀^{\prime} 𝑿\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} 𝑿^{\prime} 𝒀=\tau .
$$

To find $\lambda$ given $\tau$ it is sufficient to (numerically) solve this equation.

**Referenced equations:**

$$
    -2 𝑿^{\prime}(𝒀-𝑿 \beta)+2 \lambda \beta=0 . \qquad (29.5)
$$

**Proof.**
for some ${\tau\gt0}$. To see the connection, the Lagrangian for the constrained problem is

$$
    \min _ {\beta}(𝒀-𝑿 \beta)^{\prime}(𝒀-𝑿 \beta)+\lambda\left(\beta^{\prime} \beta-\tau\right)
$$

where $\lambda$ is a Lagrange multiplier. The first order condition is (29.5) which is the same as the penalization problem. This shows that they have the same solution.

**Note (addendum).** Mathematical completion: Exact equivalence between the Ivanov ball-constrained problem $\min _ {\Vert\beta\Vert _ {2}^{2} \le \tau} \Vert 𝒀 - 𝑿\beta\Vert _ {2}^{2}$ (${\tau \gt 0}$) and penalized ridge regression with ${\lambda \gt 0}$ solving $\Vert\widehat{\beta} _ {\mathrm{ridge}}(\lambda)\Vert _ {2}^{2} = \tau$ requires the constraint to be strictly binding, namely $0 \lt \tau \lt \tau _ {\max} := \Vert\widehat{\beta} _ {\mathrm{ols}}^{\dagger}\Vert _ {2}^{2}$, where $\widehat{\beta} _ {\mathrm{ols}}^{\dagger} := 𝑿^{\dagger}𝒀$ is the $\text{minimum-}\ell _ {2}$-norm least squares solution. Because $\lbrace\beta \in ℝ^{p} : \Vert\beta\Vert _ {2}^{2} \le \tau\rbrace$ is convex, compact, and satisfies Slater's interiority condition at $\beta = 0$ (${0 \lt \tau}$), Karush–Kuhn–Tucker (KKT) theory (Boyd and Vandenberghe (2004, Section 5.5.3)) states that $\widehat{\beta}$ solves the constrained problem iff there exists ${\lambda \ge 0}$ such that $-2𝑿^{\prime}(𝒀 - 𝑿\widehat{\beta}) + 2\lambda\widehat{\beta} = 0$, $\Vert\widehat{\beta}\Vert _ {2}^{2} \le \tau$, and $\lambda(\Vert\widehat{\beta}\Vert _ {2}^{2} - \tau) = 0$. Writing $𝑿 = 𝑼𝑺𝑽^{\prime}$ with nonzero singular values $d _ {1}, \dots, d _ {r} \gt 0$ and $z _ {j} := 𝒖 _ {j}^{\prime}𝒀$, the norm-squared function $\phi(\lambda) := \Vert\widehat{\beta} _ {\mathrm{ridge}}(\lambda)\Vert _ {2}^{2} = \sum _ {j=1}^{r} \frac{d _ {j}^{2}z _ {j}^{2}}{(d _ {j}^{2} + \lambda)^{2}}$ is smooth and strictly decreasing on $(0, \infty)$ whenever $𝑿^{\prime}𝒀 \ne 0$, mapping $(0, \infty)$ bijectively onto $(0, \tau _ {\max})$. Thus if $0 \lt \tau \lt \tau _ {\max}$, there is a unique $\lambda(\tau) \gt 0$ solving $\phi(\lambda) = \tau$ and $\widehat{\beta} _ {\mathrm{ridge}}(\lambda(\tau))$ is the unique constrained minimizer; conversely, if $\tau \ge \tau _ {\max}$ (for instance whenever $𝑿^{\prime}𝒀 = 0$), the displayed equation $\phi(\lambda) = \tau$ has *no* root ${\lambda \gt 0}$—complementary slackness forces $\lambda = 0$, and $\widehat{\beta} _ {\mathrm{ols}}^{\dagger}$ (plus any $v \in \ker(𝑿)$ with $\Vert\widehat{\beta} _ {\mathrm{ols}}^{\dagger}\Vert _ {2}^{2} + \Vert v\Vert _ {2}^{2} \le \tau$) is optimal.

**Note.** The Lagrangian argument sits in the running text between the two parts of the statement. Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 148-152, 162-168; proof lines 154-160; manuscript p. 925-926.

**Note (references).** (1) Boyd, Stephen and Lieven Vandenberghe (2004): *Convex Optimization*, Cambridge University Press. · [DOI 10.1017/cbo9780511804441](https://doi.org/10.1017/cbo9780511804441) · [ISBN 0-521-83378-7](https://openlibrary.org/books/OL7765726M)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/Ridge.lean#L85-L115)

---

### Definition (29.5 group-penalized ridge regression)

**Depends on:** Definition (29.5 ridge regression estimator)

**Statement.**
It is straightforward to generalize ridge regression to allow different penalties on different groups of regressors. Take the model

$$
    Y=X _ {1}^{\prime} \beta _ {1}+\cdots+X _ {G}^{\prime} \beta _ {G}+e
$$

and minimize the SSE subject to the penalty

$$
    \lambda _ {1} \beta _ {1}^{\prime} \beta _ {1}+\cdots+\lambda _ {G} \beta _ {G}^{\prime} \beta _ {G} .
$$

The solution is

$$
    \widehat{\beta} _ {\text {ridge }}=\left(𝑿^{\prime} 𝑿+\Lambda\right)^{-1} 𝑿^{\prime} 𝒀
$$

where

$$
    \Lambda=\mathop{\mathrm{diag}}\nolimits\left\lbrace\lambda _ {1} 𝑰 _ {p _ {1}}, \ldots, \lambda _ {G} 𝑰 _ {p _ {G}}\right\rbrace .
$$

This allows some coefficients to be penalized more (or less) than other coefficients. This added flexibility comes at the cost of selecting the ridge parameters $\lambda=\left(\lambda _ {1}, \ldots, \lambda _ {G}\right)$. One important special case is $\lambda _ {1}=0$, thus one group of coefficients are not penalized. With $G=2$ this partitions the coefficients into two groups: penalized and non-penalized.

**Note (addendum).** Mathematical completion: With $\Lambda = \mathop{\mathrm{diag}}\nolimits\lbrace\lambda _ {1}𝑰 _ {p _ {1}}, \dots, \lambda _ {G}𝑰 _ {p _ {G}}\rbrace$ and $\lambda _ {g} \ge 0$, $𝑿^{\prime}𝑿 + \Lambda$ is symmetric positive definite (hence invertible) if and only if $\ker(𝑿) \cap \ker(\Lambda) = \lbrace0\rbrace$: indeed, $b^{\prime}(𝑿^{\prime}𝑿 + \Lambda)b = \Vert 𝑿b\Vert _ {2}^{2} + \sum _ {g=1}^{G}\lambda _ {g}\Vert b _ {g}\Vert _ {2}^{2} = 0 \iff 𝑿b = 0 \text{ and } \lambda _ {g}b _ {g} = 0 \text{ for all } g$. When $\lambda _ {g} \gt 0$ for every $g$, invertibility holds unconditionally even for $p \gt n$; in the leading partial-penalization case $\lambda _ {1} = 0$ and $\lambda _ {2}, \dots, \lambda _ {G} \gt 0$ (e.g., an unpenalized intercept or focus regressors $𝑿 _ {1} \in ℝ^{n \times p _ {1}}$), invertibility holds iff $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1}) = p _ {1}$ ($p _ {1} \le n$), in which case concentrating out $\beta _ {1}$ via Frisch–Waugh–Lovell (`Theorem 3.4`) with $𝑴 _ {1} = 𝑰 _ {n} - 𝑿 _ {1}(𝑿 _ {1}^{\prime}𝑿 _ {1})^{-1}𝑿 _ {1}^{\prime}$ yields $(\widehat{\beta} _ {2}^{\prime}, \dots, \widehat{\beta} _ {G}^{\prime})^{\prime} = (𝑿 _ {2:G}^{\prime}𝑴 _ {1}𝑿 _ {2:G} + \Lambda _ {2:G})^{-1}𝑿 _ {2:G}^{\prime}𝑴 _ {1}𝒀$.

**Note.** Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 175-199; manuscript p. 927.

---

### Definition (29.5 cross-validation ridge estimator)

**Depends on:** Definition (29.5 group-penalized ridge regression)

**Statement.**
The most popular method to select the ridge parameter $\lambda$ is cross validation. The leave-one-out ridge regression estimator, prediction errors, and CV criterion are

$$
    \begin{aligned}
    \widehat{\beta} _ {-i}(\lambda) & =\left(\sum _ {j \neq i} X _ {j} X _ {j}^{\prime}+\Lambda\right)^{-1}\left(\sum _ {j \neq i} X _ {j} Y _ {i}\right) \cr
    \widetilde{e} _ {i}(\lambda) & =Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {-i}(\lambda) \cr
    \mathop{\mathrm{CV}}\nolimits(\lambda) & =\sum _ {i=1}^{n} \widetilde{e} _ {i}(\lambda)^{2} .
    \end{aligned}
$$

The CV-selected ridge parameter $\lambda _ {\mathrm{cv}}$ minimizes $\mathrm{CV}(\lambda)$. The cross-validation ridge estimator is calculated using $\lambda _ {\mathrm{cv}}$.

**Note (printed slip).** The leave-one-out ridge estimator display prints $\sum _ {j \neq i} X _ {j} Y _ {i}$ in the second factor; read $\sum _ {j \neq i} X _ {j} Y _ {j}$.

**Note (addendum).** Mathematical completion: Correcting $\sum _ {j \ne i} X _ {j}Y _ {i}$ to $\sum _ {j \ne i} X _ {j}Y _ {j}$, well-posedness of $\widehat{\beta} _ {-i}(\lambda)$ for all $i = 1, \dots, n$ requires every deleted matrix $𝑨 _ {-i}(\lambda) := \sum _ {j \ne i} X _ {j}X _ {j}^{\prime} + \Lambda$ ($n \ge 2$) to be nonsingular: this holds unconditionally for any design $𝑿$ (even $p \gt n$) whenever ${\Lambda \gt 0}$ strictly, whereas if $\lambda _ {1} = 0$ on unpenalized $𝑿 _ {1}$ it requires $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1,(-i)}) = p _ {1}$ for every $i$ (ruling out unit-leverage dummy variables). Because $(0, \infty)^{G}$ is non-compact, $\inf _ {\lambda \gt 0} \mathop{\mathrm{CV}}\nolimits(\lambda)$ need not be attained at a finite interior point—for scalar $\Lambda = \lambda 𝑰 _ {p}$, $\lambda \mapsto \mathop{\mathrm{CV}}\nolimits(\lambda)$ is real-analytic on $(0, \infty)$ with $\lim _ {\lambda \downarrow 0} \mathop{\mathrm{CV}}\nolimits(\lambda) = \sum _ {i=1}^{n}(Y _ {i} - X _ {i}^{\prime}𝑿 _ {(-i)}^{\dagger}𝒀 _ {(-i)})^{2}$ and $\lim _ {\lambda \to \infty} \mathop{\mathrm{CV}}\nolimits(\lambda) = \Vert 𝒀\Vert _ {2}^{2}$, so restricting minimization to a compact grid $[\lambda _ {\min}, \lambda _ {\max}] \subset (0, \infty)$ ensures existence and Borel measurability of $\lambda _ {\mathrm{cv}}$.

**Note.** Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 201-211; manuscript p. 927.

---

[Next part](part_02.md)
