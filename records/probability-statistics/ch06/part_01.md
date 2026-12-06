[Probability and Statistics: records](../README.md) / [`ch06`](../ch06.md) / part 1 of 3

### Definition 6.1

**Depends on:** none

**Statement.**
**Definition 6.1** The collection of random vectors $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ are **independent and identically distributed (i.i.d.)** if they are mutually independent with identical marginal distributions $F$.

**Note (addendum).** The text explains mutual independence pair by pair: after the definition it says that each observation is independent from every other one. Taken literally that is pairwise independence, which is weaker than mutual independence once there are three or more observations. Mutual independence means that the joint distribution of all the observations is the product of their marginal distributions.

**Note (addendum).** Mathematical completion: Formally, for integers $n \ge 1$ and $m \ge 1$, Borel-measurable maps $X _ {1}, \dots, X _ {n} : (\Omega, 𝒜, ℙ) \to (ℝ^{m}, ℬ(ℝ^{m}))$ are independent and identically distributed (`ProbabilityTheory.iIndepFun` plus `ProbabilityTheory.IdentDistrib` in `Mathlib` / `StatLean`; Bass (2024, Definition (product measure)), Bass (2024, Definition (independent sigma-fields)), and Bass (2024, Definition (i.i.d.)); companion `hansen_2022_econometrics :: Definition (4.2 random sample)`) with common distribution function $F$ if and only if their joint pushforward law on $((ℝ^{m})^{n}, ℬ(ℝ^{m})^{\otimes n})$ equals the $n$-fold product measure $\mu _ {F}^{\otimes n}$ (where $\mu _ {F}$ is the Borel probability measure on $ℝ^{m}$ determined by $F$), equivalently $ℙ(\bigcap _ {i=1}^{n}\lbrace X _ {i} \in B _ {i}\rbrace) = \prod _ {i=1}^{n}\mu _ {F}(B _ {i})$ for all $B _ {1}, \dots, B _ {n} \in ℬ(ℝ^{m})$, or $ℙ(\bigcap _ {i=1}^{n}\lbrace X _ {i} \le x _ {i}\rbrace) = \prod _ {i=1}^{n}F(x _ {i})$ for all $x _ {1}, \dots, x _ {n} \in ℝ^{m}$ (Definition 4.11; Definition 4.22), or $𝔼[\exp(i\sum _ {j=1}^{n}u _ {j}^{\prime}X _ {j})] = \prod _ {j=1}^{n}\varphi _ {F}(u _ {j})$ for all $u _ {1}, \dots, u _ {n} \in ℝ^{m}$ (Bass (2024, Proposition 21.45)). When $n = 1$, mutual independence holds vacuously; when $n \ge 3$, mutual independence is strictly stronger than the pairwise independence ($i \ne j$) described in the next sentence (for independent Rademacher signs $W _ {1}, W _ {2} \in \lbrace\pm 1\rbrace$ and $W _ {3} = W _ {1}W _ {2}$, any two coordinates are independent yet $(W _ {1}, W _ {2}, W _ {3})$ is not mutually independent).

**Note.** Section 6.2 Samples. Source passage: Ch_06/Ch_06.md, lines 13-13; manuscript p. 128.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (6.2 observation and sample)

**Depends on:** none

**Statement.**
A data set is a collection of numbers, typically organized by observation. For example, an individual-level wage data set might consist of information on individuals, each described as an **observation**, with measurements on each individual's earnings or wages, age, education, and other characteristics. A data set such as this is typically called a **sample**. The reason for this label is that for statistical analysis it is typical to view the observations as realizations of random variables obtaining by random sampling.

**Note.** Section 6.2 Samples. Source passage: Ch_06/Ch_06.md, lines 17-17; manuscript p. 128.

---

### Definition 6.2

**Depends on:** Definition 6.1

**Statement.**
**Definition 6.2** A collection of random vectors $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ is a **random sample** from the population $F$ if $X _ {i}$ are independent and identically distributed with distribution $F$.

**Note (addendum).** Mathematical completion: For any distribution function $F$ on $ℝ^{m}$ (inducing Borel probability measure $\mu _ {F}$) and integer $n \ge 1$, a canonical probability space carrying a random sample from $F$ always exists via the product space $(\Omega, 𝒜, ℙ) = ((ℝ^{m})^{n}, ℬ(ℝ^{m})^{\otimes n}, \mu _ {F}^{\otimes n})$ with coordinate projections $X _ {i}(\omega _ {1}, \dots, \omega _ {n}) = \omega _ {i}$ (extending to infinite i.i.d. sequences on $(ℝ^{m})^{ℕ}$ by Kolmogorov's extension theorem, Bass (2024, Proposition 21.2) and Bass (2024, Theorem 21.48); companion `hansen_2022_econometrics :: Definition (4.2 random sample)` and `hansen_2022_econometrics :: Assumption 4.1`). Note that in the finite-population survey metaphor below ($n$ units drawn *without* replacement from a finite population of size $N$), observations are exchangeable with identical marginals rather than mutually independent (for scalar population variance $\sigma^{2}$ and $2 \le n \le N$, $\mathop{\mathrm{cov}}\nolimits(X _ {i}, X _ {j}) = -\frac{\sigma^{2}}{N - 1}$ for $i \ne j$, converging to i.i.d. sampling only as $N \to \infty$ or under sampling *with* replacement; cf. Kallenberg (2005, Definition (factorial measure and urn sequence)), Kallenberg (2005, Proposition 1.8), and Kallenberg (2005, Proposition 1.12)).

**Note.** Section 6.2 Samples. Source passage: Ch_06/Ch_06.md, lines 19-19; manuscript p. 128.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Kallenberg, Olav (2005): *Probabilistic Symmetries and Invariance Principles*, Springer. · [DOI 10.1007/0-387-28861-9](https://doi.org/10.1007/0-387-28861-9) · [ISBN 978-0-387-25115-8](https://openlibrary.org/isbn/9780387251158)

---

### Definition (6.2 population distribution)

**Depends on:** Definition 6.2

**Statement.**
The distribution $F$ is called the **population distribution**, or just the **population**. You can think of it as an infinite population or a mathematical abstraction. The number $n$ is typically used to denote the sample size – the number of observations.

**Note.** Section 6.2 Samples. Source passage: Ch_06/Ch_06.md, lines 23-23; manuscript p. 128.

---

### Definition (6.2 data generating process)

**Depends on:** Definition (6.2 population distribution)

**Statement.**
The second useful metaphor is the concept of a **data generating process (DGP)**. Imagine that there is process by which an observation is created – for example a controlled experiment, or alternatively an observational study – and this process is repeated $n$ times. Here the population is the probability model which generates the observations.

**Note.** Section 6.2 Samples. Source passage: Ch_06/Ch_06.md, lines 25-25; manuscript p. 128-129.

---

### Definition 6.3

**Depends on:** Definition (6.2 observation and sample)

**Statement.**
**Definition 6.3** The **sample size** $n$ is the number of individuals in the sample.

**Note.** Section 6.2 Samples. Source passage: Ch_06/Ch_06.md, lines 29-29; manuscript p. 129.

---

### Result (6.2 transformations of an i.i.d. sample)

**Depends on:** Definition 6.1

**Regime.** i.i.d. random vectors with a common transformation g, no moment condition.

**Delivers.** The transformed observations are i.i.d.

**Statement.**
A useful fact implied by probability theory is that transformations of i.i.d. variables are also i.i.d. That is, if $\left\lbrace X _ {i}: i=1, \ldots, n\right\rbrace$ are i.i.d. and if $Y _ {i}=g\left(X _ {i}\right)$ for a some function $g(x): ℝ^{m} \rightarrow ℝ^{q}$ then $\left\lbrace Y _ {i}: i=1, \ldots, n\right\rbrace$ are i.i.d.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Result (6.2 transformations of an i.i.d. sample)`): Requires $n \ge 1$ and that $g : (ℝ^{m}, ℬ(ℝ^{m})) \to (ℝ^{q}, ℬ(ℝ^{q}))$ is Borel-measurable (without measurability, $Y _ {i} = g(X _ {i})$ need not be a random vector: if $(\Omega, 𝒜, ℙ) = ([0, 1], ℬ([0, 1]), \mathrm{Leb})$, $X _ {1}(\omega) = \omega$, and $g = \mathbb{1} _ {V}$ for a Vitali non-Borel set $V \subset [0, 1]$, then $\lbrace Y _ {1} = 1\rbrace = V \notin 𝒜$). *Proof* (`ProbabilityTheory.iIndepFun.comp` in `Mathlib`; cf. Bass (2024, Definition (independent sigma-fields)) and Bass (2024, Definition (i.i.d.)), `Result (2.4 transformation of a random variable)`, and companion `hansen_2022_econometrics :: Definition (4.2 random sample)`): Assuming $g$ is Borel-measurable, each composition $Y _ {i} = g \circ X _ {i}$ is $(𝒜, ℬ(ℝ^{q}))$-measurable since $Y _ {i}^{-1}(B) = X _ {i}^{-1}(g^{-1}(B)) \in 𝒜$ for every $B \in ℬ(ℝ^{q})$. For any Borel sets $B _ {1}, \dots, B _ {n} \in ℬ(ℝ^{q})$, the preimages $g^{-1}(B _ {i})$ belong to $ℬ(ℝ^{m})$, so mutual independence of $\lbrace X _ {1}, \dots, X _ {n}\rbrace$ gives $ℙ(\bigcap _ {i=1}^{n}\lbrace Y _ {i} \in B _ {i}\rbrace) = ℙ(\bigcap _ {i=1}^{n}\lbrace X _ {i} \in g^{-1}(B _ {i})\rbrace) = \prod _ {i=1}^{n}ℙ(X _ {i} \in g^{-1}(B _ {i})) = \prod _ {i=1}^{n}ℙ(Y _ {i} \in B _ {i})$, establishing mutual independence of $\lbrace Y _ {1}, \dots, Y _ {n}\rbrace$. Moreover, for every $B \in ℬ(ℝ^{q})$ and every $i \in \lbrace1, \dots, n\rbrace$, identical distribution $X _ {i} \sim \mu _ {F}$ yields $ℙ(Y _ {i} \in B) = ℙ(X _ {i} \in g^{-1}(B)) = \mu _ {F}(g^{-1}(B))$, so all $Y _ {i}$ share the common pushforward law $\mu _ {F} \circ g^{-1}$. Hence $\lbrace Y _ {1}, \dots, Y _ {n}\rbrace$ are i.i.d.

**Note.** Section 6.2 Samples. Source passage: Ch_06/Ch_06.md, lines 46-46; manuscript p. 130.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L65-L75)

---

### Definition 6.4

**Depends on:** Definition (6.2 population distribution)

**Statement.**
**Definition 6.4** A **parameter** $\theta$ is any function of the population $F$.

**Note (addendum).** Mathematical completion: In `StatLean` / mathematical statistics (cf. van der Vaart (1998, Example 20.2)), a parameter is a deterministic functional $\theta : ℱ \to \Theta$ defined on a specified domain family $ℱ$ of population distributions $F$ (for example, $\mu(F) = \int x\thinspace dF(x)$ is defined on $ℱ _ {1} = \lbrace F : \int \Vert x\Vert\thinspace dF(x) \lt \infty\rbrace$ rather than on all Borel probability laws), depending solely on the law $F$ and invariant to the underlying probability space $(\Omega, 𝒜, ℙ)$.

**Note.** Section 6.4 Statistics, Parameters, Estimators. Source passage: Ch_06/Ch_06.md, lines 88-88; manuscript p. 131.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition 6.5

**Depends on:** Definition (6.2 observation and sample)

**Statement.**
**Definition 6.5** A **statistic** is a function of the sample $\left\lbrace X _ {i}: 1, \ldots, n\right\rbrace$.

**Note (addendum).** Mathematical completion: Formally, for observations $X _ {i}$ taking values in $ℝ^{m}$ ($n \ge 1$), a statistic is a Borel-measurable function $T : (ℝ^{m})^{n} \to ℝ^{k}$ of the ordered sample tuple $(X _ {1}, \dots, X _ {n})$ that does not depend on any unknown features of the population distribution $F$. Borel measurability is required so that $T(X _ {1}, \dots, X _ {n})$ is a random vector (Bass (2024, Definition (random vector and joint law))) possessing a well-defined sampling distribution (`Definition (6.8 sampling distribution)`), and although brace notation $\lbrace X _ {i} : 1, \dots, n\rbrace$ is printed, $T$ acts on the indexed tuple $(X _ {1}, \dots, X _ {n})$ rather than an unordered set (for example, $T(X _ {1}, \dots, X _ {n}) = X _ {1}$ in `Example (6.9 unbiased weighted averages)`, whereas permutation-invariant statistics are specifically symmetric statistics as in Efron and Stein (1981, Definition (Eqs. 1.1-1.5))).

**Note.** Section 6.4 Statistics, Parameters, Estimators. Source passage: Ch_06/Ch_06.md, lines 94-94; manuscript p. 131.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Efron, B. and Stein, C. (1981). "The Jackknife Estimate of Variance." The Annals of Statistics, 9(3), 586-596. · [DOI 10.1214/aos/1176345462](https://doi.org/10.1214/aos/1176345462)

---

### Definition 6.6

**Depends on:** Definition 6.4, Definition 6.5

**Statement.**
**Definition 6.6** An **estimator** $\widehat{\theta}$ for a parameter $\theta$ is a statistic intended as a guess about $\theta$.

**Note.** Section 6.4 Statistics, Parameters, Estimators. Source passage: Ch_06/Ch_06.md, lines 100-100; manuscript p. 131.

---

### Definition (6.4 point estimator)

**Depends on:** Definition 6.6

**Statement.**
We sometimes call $\widehat{\theta}$ a **point estimator** to distinguish it from an interval estimator. Notice that we define an estimator with the vague phrase "intended as a guess". This is intentional. At this point we want to be quite broad and include a wide range of possible estimators.

**Note.** Section 6.4 Statistics, Parameters, Estimators. Source passage: Ch_06/Ch_06.md, lines 102-102; manuscript p. 132.

---

### Definition (6.4 estimator and realized estimate)

**Depends on:** Definition 6.6

**Statement.**
We sometimes call $\widehat{\theta}$ an estimator and sometimes an estimate. We call $\widehat{\theta}$ an **estimator** when we view it as a function of the random observations and thus as a random variable itself. Since $\widehat{\theta}$ is random we can use probability theory to calculate its distribution. We call $\widehat{\theta}$ an **estimate** when it is a specific value (or realized value) calculated in a specific sample. Thus when developing a theory of estimation we will typically refer to $\widehat{\theta}$ as the estimator of $\theta$, but in a specific application will refer to $\widehat{\theta}$ as the estimate of $\theta$.

**Note.** Section 6.4 Statistics, Parameters, Estimators. Source passage: Ch_06/Ch_06.md, lines 106-106; manuscript p. 132.

---

### Definition (6.4 analog principle)

**Depends on:** Definition 6.4, Definition 6.6

**Statement.**
A standard way to construct an estimator is by the **analog principle**. The idea is to express the parameter $\theta$ as a function of the population $F$, and then express the estimator $\widehat{\theta}$ as the analog function in the sample. This may become more clear by examining the sample mean.

**Note.** Section 6.4 Statistics, Parameters, Estimators. Source passage: Ch_06/Ch_06.md, lines 108-108; manuscript p. 132.

---

### Definition 6.7

**Depends on:** Definition 6.3

**Statement.**
**Definition 6.7** The **sample mean** is $\bar{X} _ {n}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}$.

**Note (addendum).** Mathematical completion: Well-definedness of $\bar{X} _ {n} = \frac{1}{n}\sum _ {i=1}^{n}X _ {i}$ requires an integer sample size $n \ge 1$ preventing division by zero (Bass (2024, Definition (partial sum process)); van der Vaart (1998, Example 12.1); companion `hansen_2022_econometrics :: Definition (3.3 sample mean)` and `hansen_2022_econometrics :: Definition (4.3 intercept-only regression)`).

**Note.** Section 6.5 Sample Mean. Source passage: Ch_06/Ch_06.md, lines 116-116; manuscript p. 132.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition (6.6 analog estimator of a transformed mean)

**Depends on:** Definition (6.4 analog principle), Definition 6.7

**Statement.**
Many parameters can be written as the expectation of a transformation of $X$. For example, the second moment is $\mu _ {2}^{\prime}=𝔼\left[X^{2}\right]$. In general, we can write this class of parameters as

$$
    \theta=𝔼[g(X)]
$$

for some function $g(x)$. The parameter is finite if $𝔼\vert g(X)\vert\lt\infty$. The random variable $Y=g(X)$ is a transformation of the random variable $X$. The parameter $\theta$ is the expectation of $Y$.

The analog estimator of $\theta$ is the sample mean of $g\left(X _ {i}\right)$. This is

$$
    \widehat{\theta}=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}\right) .
$$

It is the same as the sample mean of $Y _ {i}=g\left(X _ {i}\right)$.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and a Borel-measurable function $g : D \to ℝ^{q}$ defined on a Borel set $D \subseteq ℝ^{m}$ with $ℙ(X \in D) = 1$ (for instance, $D = (0, \infty)$ when $g(x) = \log x$), so that $g(X _ {i})$ is almost surely well-defined for all $i = 1, \dots, n$, together with $𝔼\Vert g(X)\Vert \lt \infty$ for the target parameter $\theta = 𝔼[g(X)] = \int _ {D}g(x)\thinspace d\mu _ {F}(x)$ to exist and be finite (Bass (2024, Proposition 21.3); Davidson (1994, Theorem 9.6); `Definition (11.2 transformed sample mean)`).

**Note.** Section 6.6 Expected Value of Transformations. Source passage: Ch_06/Ch_06.md, lines 137-151; manuscript p. 133.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Definition (6.7 functions of population moments)

**Depends on:** Definition 6.4, Definition (6.6 analog estimator of a transformed mean)

**Statement.**
More generally, many parameters can be written as transformations of moments of the distribution. This class of parameters can be written as

$$
    \beta=h(𝔼[g(X)])
$$

where $g$ and $h$ are functions.

**Note.** Section 6.7 Functions of Parameters. Source passage: Ch_06/Ch_06.md, lines 175-181; manuscript p. 133.

---

### Definition (6.7 geometric mean)

**Depends on:** Definition (6.7 functions of population moments)

**Statement.**
As another example, the geometric mean of $X$ is

$$
    \beta=\exp (𝔼[\log (X)]) .
$$

In this example the functions are $g(x)=\log (x)$ and $h(u)=\exp (u)$.

**Note (addendum).** Mathematical completion: Defining the population geometric mean $\beta = \exp(𝔼[\log(X)]) \in (0, \infty)$ requires strictly positive support $ℙ(X \gt 0) = 1$ (so $\log(X)$ is almost surely real-valued) and $𝔼\vert\log(X)\vert \lt \infty$ so $𝔼[\log(X)] \in ℝ$ is finite (compare asymptotic normality under $𝔼[(\log X)^{2}] \lt \infty$ in `Example (11.4 geometric mean)`).

**Note.** Section 6.7 Functions of Parameters. Source passage: Ch_06/Ch_06.md, lines 197-203; manuscript p. 134.

---

### Definition (6.7 plug-in estimator)

**Depends on:** Definition (6.6 analog estimator of a transformed mean), Definition (6.7 functions of population moments)

**Statement.**
The **plug-in estimator** for $\beta=h(𝔼[g(X)])$ is

$$
    \widehat{\beta}=h(\widehat{\theta})=h\left(\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}\right)\right) .
$$

It is called a plug-in estimator because we "plug-in" the estimator $\widehat{\theta}$ into the formula $\beta=h(\theta)$.

**Note (addendum).** Mathematical completion: Well-definedness of both $\beta = h(𝔼[g(X)])$ and $\widehat{\beta} = h(\frac{1}{n}\sum _ {i=1}^{n}g(X _ {i}))$ requires $n \ge 1$, Borel-measurable maps $g : D _ {g} \to ℝ^{q}$ (with $ℙ(X \in D _ {g}) = 1$ and $𝔼\Vert g(X)\Vert \lt \infty$) and $h : D _ {h} \to ℝ^{k}$ ($D _ {h} \subseteq ℝ^{q}$), together with both $𝔼[g(X)] \in D _ {h}$ and $ℙ(\frac{1}{n}\sum _ {i=1}^{n}g(X _ {i}) \in D _ {h}) = 1$ (cf. `Definition (11.4 smooth function model)` and companion `hansen_2022_econometrics :: Definition (11.5 plug-in estimator of cross-equation parameter function)`). If $g(X) \in C$ almost surely for a convex subset $C \subseteq D _ {h}$, then $\frac{1}{n}\sum _ {i=1}^{n}g(X _ {i}) \in C \subseteq D _ {h}$ holds automatically for every $n \ge 1$; otherwise $\widehat{\theta}$ can fall outside $D _ {h}$ with positive finite-sample probability even when $\theta \in D _ {h}$ (for example, $\beta = \log(𝔼[X])$ when $𝔼[X] \gt 0$ but $ℙ(\bar{X} _ {n} \le 0) \gt 0$).

**Note.** Section 6.7 Functions of Parameters. Source passage: Ch_06/Ch_06.md, lines 205-211; manuscript p. 134.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (6.7 plug-in variance and standard deviation)

**Depends on:** Definition (6.7 plug-in estimator)

**Statement.**
For example, the plug-in estimator for $\sigma^{2}$ is

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2}-\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i}\right)^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2} .
$$

The plug-in estimator of the standard deviation $\sigma$ is the square root of the sample variance.

$$
    \widehat{\sigma}=\sqrt{\widehat{\sigma}^{2}} .
$$

**Note (addendum).** Mathematical completion: Requires $n \ge 1$. For any real numbers $X _ {1}, \dots, X _ {n} \in ℝ$, expanding $(X _ {i} - \bar{X} _ {n})^{2} = X _ {i}^{2} - 2\bar{X} _ {n}X _ {i} + \bar{X} _ {n}^{2}$ and averaging over $i = 1, \dots, n$ yields $\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} = \frac{1}{n}\sum _ {i=1}^{n}X _ {i}^{2} - 2\bar{X} _ {n}(\frac{1}{n}\sum _ {i=1}^{n}X _ {i}) + \bar{X} _ {n}^{2} = \frac{1}{n}\sum _ {i=1}^{n}X _ {i}^{2} - \bar{X} _ {n}^{2}$, proving equivalence of the two displayed formulas for $\widehat{\sigma}^{2}$ and simultaneously establishing $\widehat{\sigma}^{2} \ge 0$ everywhere so $\widehat{\sigma} = \sqrt{\widehat{\sigma}^{2}} \in [0, \infty)$ is always real and well-defined (note $\widehat{\sigma}^{2}$ also equals the Gaussian MLE of $\sigma^{2}$ in `Example (10.10 joint normal information)` and companion `hansen_2022_econometrics :: Definition (3.13 moment estimator of error variance)` and `hansen_2022_econometrics :: Result (5.5 normal regression maximum likelihood estimates)`).

**Note.** Section 6.7 Functions of Parameters. Source passage: Ch_06/Ch_06.md, lines 213-223; manuscript p. 134.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (6.8 sampling distribution)

**Depends on:** Definition 6.5, Definition 6.2

**Statement.**
Statistics are functions of the random sample and are therefore random variables themselves. Hence statistics have probability distributions of their own. We often call the distribution of a statistic the **sampling distribution** because it is the distribution induced by samping. When a statistic $\widehat{\theta}=\widehat{\theta}\left(X _ {1}, \ldots, X _ {n}\right)$ is a function of an i.i.d. sample (and nothing else) then its distribution is determined by the distribution $F$ of the observations, the sample size $n$, and the functional form of the statistic. The sampling distribution of $\widehat{\theta}$ is typically unknown, in part because the distribution $F$ is unknown.

**Note (addendum).** Mathematical completion: Formally, if $(X _ {1}, \dots, X _ {n}) : (\Omega, 𝒜, ℙ) \to ((ℝ^{m})^{n}, ℬ(ℝ^{m})^{\otimes n})$ is an i.i.d. sample with marginal law $\mu _ {F}$ and $\widehat{\theta} : (ℝ^{m})^{n} \to ℝ^{k}$ is a Borel-measurable statistic (`Definition 6.5`), its sampling distribution is the pushforward Borel probability measure $ℙ _ {\widehat{\theta}} = \mu _ {F}^{\otimes n} \circ \widehat{\theta}^{-1}$ on $(ℝ^{k}, ℬ(ℝ^{k}))$ given by $ℙ _ {\widehat{\theta}}(B) = \mu _ {F}^{\otimes n}(\widehat{\theta}^{-1}(B))$ for $B \in ℬ(ℝ^{k})$ (Bass (2024, Definition (law of a random variable)) and Bass (2024, Definition (random vector and joint law))), which depends solely on $(F, n, \widehat{\theta})$. For the fifth approach noted at the end of Section 6.8 (bootstrap approximation, replacing unknown $F$ by the empirical distribution $\widehat{F} _ {n}$), see `hansen_2022_econometrics :: Procedure (10.6 nonparametric bootstrap)` and `hansen_2022_econometrics :: Definition (10.9 bootstrap distribution)`.

**Note.** Section 6.8 Sampling Distribution. Source passage: Ch_06/Ch_06.md, lines 255-255; manuscript p. 135.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (6.9 population mean and variance)

**Depends on:** none

**Statement.**
Let's focus on $\bar{X} _ {n}$ as an estimator of $\mu=𝔼[X]$ and see if we can find its exact bias. It will be helpful to fix notation. Define the population mean and variance of $X$ as

$$
    \mu=𝔼[X]
$$

and

$$
    \sigma^{2}=𝔼\left[(X-\mu)^{2}\right] .
$$

**Note (addendum).** Mathematical completion: Existence of a finite population mean $\mu = 𝔼[X] \in ℝ$ requires $𝔼\vert X\vert \lt \infty$, and existence of a finite population variance $\sigma^{2} = 𝔼[(X - \mu)^{2}] \in [0, \infty)$ requires $𝔼[X^{2}] \lt \infty$, which automatically implies $𝔼\vert X\vert \lt \infty$ (`Result (2.26 finiteness of lower moments)`; Bass (2024, Definition (mean and variance))).

**Note.** Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 271-281; manuscript p. 135.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Definition 6.8

**Depends on:** Definition 6.4, Definition 6.6

**Statement.**
**Definition 6.8** The **bias** of an estimator $\widehat{\theta}$ of a parameter $\theta$ is

$$
    \mathop{\mathrm{bias}}\nolimits[\widehat{\theta}]=𝔼[\widehat{\theta}]-\theta .
$$

**Note (addendum).** Mathematical completion: For a scalar or vector estimator $\widehat{\theta} \in ℝ^{k}$ of $\theta(F) \in ℝ^{k}$ under a population distribution $F$, $\mathop{\mathrm{bias}}\nolimits[\widehat{\theta}] = 𝔼 _ {F}[\widehat{\theta}] - \theta(F)$ is well-defined and finite if and only if $\Vert\theta(F)\Vert \lt \infty$ and $𝔼 _ {F}\Vert\widehat{\theta}\Vert \lt \infty$ (`Definition (2.26 well-defined expectation)`).

**Note.** Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 285-289; manuscript p. 135.

---

### Definition 6.9

**Depends on:** Definition 6.8

**Statement.**
**Definition 6.9** An estimator $\widehat{\theta}$ of a parameter $\theta$ is **unbiased** in $ℱ$ if bias $[\widehat{\theta}]=0$ for every $F \in ℱ$.

**Note (addendum).** Mathematical completion: Unbiasedness of $\widehat{\theta}$ for $\theta$ across a distribution family $ℱ$ requires universal quantification over *every* $F \in ℱ$: $\Vert\theta(F)\Vert \lt \infty$, $𝔼 _ {F^{\otimes n}}\Vert\widehat{\theta}(X _ {1}, \dots, X _ {n})\Vert \lt \infty$, and $𝔼 _ {F^{\otimes n}}[\widehat{\theta}(X _ {1}, \dots, X _ {n})] = \theta(F)$ (companion `hansen_2022_econometrics :: Definition 4.1`). By Halmos (1946, Theorem 1) and Lee (1990, Theorem 1.1.1), a scalar functional $\theta(F)$ admits an unbiased estimator at sample size $n$ over a nonparametric family $ℱ$ if and only if $\theta(F) = \int \cdots \int \psi(x _ {1}, \dots, x _ {n})\thinspace\prod _ {i=1}^{n}dF(x _ {i})$ is a regular (polynomial) functional of degree at most $n$.

**Note.** The class of population distributions is introduced immediately before the definition. The text illustrates it with the class of distributions having finite mean. Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 293-293; manuscript p. 136.

**Note (references).** (1) Halmos, Paul R. (1946): “The theory of unbiased estimation,” *The Annals of Mathematical Statistics*, 17, 34-43. · [DOI 10.1214/aoms/1177731020](https://doi.org/10.1214/aoms/1177731020) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Lee, A. J. (1990): *U-Statistics: Theory and Practice*, Marcel Dekker. · [ISBN 0-8247-8253-4](https://openlibrary.org/isbn/0824782534)

---

### Theorem 6.1

**Depends on:** Definition 6.2, Definition 6.7, Definition 6.9

**Regime.** i.i.d. observations with finite first absolute moment.

**Delivers.** Unbiasedness of the sample mean.

**Statement.**
**Theorem 6.1** $\bar{X} _ {n}$ is unbiased for $\mu=𝔼[X]$ if $𝔼\vert X\vert\lt\infty$.

**Proof.**
Returning to the sample mean, let's calculate its expectation.

$$
    𝔼\left[\bar{X} _ {n}\right]=\frac{1}{n} \sum _ {i=1}^{n} 𝔼\left[X _ {i}\right]=\frac{1}{n} \sum _ {i=1}^{n} \mu=\mu .
$$

The first equality holds by linearity of expectations. The second equality is the assumption that the observations are identically distributed with mean $\mu=𝔼[X]$, and the third equality is an algebraic simplification. Thus the expectation of the sample mean is the population expectation. This implies that the former is unbiased. The only assumption needed (beyond i.i.d. sampling) is that the expectation is finite. Thus the class of distributions for which $\bar{X} _ {n}$ is unbiased is the set of distributions with a finite expectation.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ (`Definition 6.7`; companion `hansen_2022_econometrics :: Result (4.3 sample mean expectation)`). Under $𝔼\vert X\vert \lt \infty$, identical marginal laws and the triangle inequality give $𝔼\vert\bar{X} _ {n}\vert \le \frac{1}{n}\sum _ {i=1}^{n}𝔼\vert X _ {i}\vert = 𝔼\vert X\vert \lt \infty$, verifying $\bar{X} _ {n} \in L^{1}(ℙ)$ so $\mathop{\mathrm{bias}}\nolimits[\bar{X} _ {n}]$ is well-defined (`Definition 6.8`), and finite-sum linearity of expectation (`Theorem A.17`; Bass (2024, Theorem 7.4)) yields $𝔼[\bar{X} _ {n}] = \mu$ (identifying $\bar{X} _ {n}$ as a $\text{degree-}{1}$ U-statistic in van der Vaart (1998, Example 12.1)). Notably, mutual independence is not needed in the proof: $𝔼[\bar{X} _ {n}] = \mu$ holds for any $n \ge 1$ observations satisfying $𝔼\vert X _ {i}\vert \lt \infty$ and $𝔼[X _ {i}] = \mu$ under arbitrary dependence across $i$. Conversely, $𝔼\vert X\vert \lt \infty$ cannot be dropped: for $X _ {i}$ i.i.d. standard Cauchy (`Result (3.13 Cauchy integer moments)`), $\bar{X} _ {n}$ is standard Cauchy and neither $\mu$ nor $𝔼[\bar{X} _ {n}]$ exists.

**Note.** The preceding paragraph computes the expectation term by term. Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 305-305; proof lines 297-303; manuscript p. 136.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L77-L87). Also: [`theorem_6_1_identDistrib`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L89-L96)

---

### Theorem 6.2

**Depends on:** Definition 6.9

**Regime.** An unbiased estimator with fixed affine coefficients.

**Delivers.** Unbiasedness after an affine transformation.

**Statement.**
**Theorem 6.2** If $\widehat{\theta}$ is an unbiased estimator of $\theta$, then $\widehat{\beta}=a \widehat{\theta}+b$ is an unbiased estimator of $\beta=a \theta+b$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 6.2): Assume $\widehat{\theta}$ is unbiased for $\theta$ over a distribution class $ℱ$ (`Definition 6.9`, so $\vert\theta(F)\vert \lt \infty$, $𝔼 _ {F}\vert\widehat{\theta}\vert \lt \infty$, and $𝔼 _ {F}[\widehat{\theta}] = \theta(F)$ for all $F \in ℱ$) and that $a, b \in ℝ$ are fixed deterministic constants not depending on the sample or unknown features of $F$ (determinism of $a$ is essential: if $\widehat{\theta} \sim \mathrm{N}(0, 1)$ is unbiased for $\theta = 0$ and $a = \mathop{\mathrm{sgn}}\nolimits(\widehat{\theta})$, then $a\widehat{\theta} = \vert\widehat{\theta}\vert$ has expectation $\sqrt{2/\pi} \ne 0$). For every $F \in ℱ$, the triangle inequality gives $𝔼 _ {F}\vert a\widehat{\theta} + b\vert \le \vert a\vert\thinspace 𝔼 _ {F}\vert\widehat{\theta}\vert + \vert b\vert \lt \infty$, so $\widehat{\beta} = a\widehat{\theta} + b \in L^{1}$, and linearity of expectation (Theorem 2.5; Bass (2024, Theorem 7.4)) yields $𝔼 _ {F}[\widehat{\beta}] = a\thinspace 𝔼 _ {F}[\widehat{\theta}] + b = a\theta(F) + b = \beta(F)$, hence $\mathop{\mathrm{bias}}\nolimits _ {F}[\widehat{\beta}] = 0$. (More generally, for $\widehat{\theta} \in ℝ^{m}$ with $𝔼 _ {F}\Vert\widehat{\theta}\Vert \lt \infty$ and deterministic $𝑨 \in ℝ^{k \times m}$, $𝒃 \in ℝ^{k}$, linearity of the integral (`Theorem A.17`; `ContinuousLinearMap.integral_comp_comm` in `Mathlib`) gives $𝔼 _ {F}[𝑨\widehat{\theta} + 𝒃] = 𝑨\theta(F) + 𝒃$; companion `hansen_2022_econometrics :: Definition 4.1` and `hansen_2022_econometrics :: Theorem 4.1`.)

**Note.** Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 322-322; manuscript p. 136.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L98-L106)

---

### Result (6.9 bias under nonlinear transformations)

**Depends on:** Definition 6.8, Definition 6.9, Theorem 2.9

**Regime.** An unbiased estimator transformed by a concave or convex function.

**Delivers.** A sign bound for the bias of the transformed estimator.

**Statement.**
Nonlinear transformations generally do not preserve unbiasedness. If $h(\theta)$ is nonlinear then $\widehat{\beta}=$ $h(\widehat{\theta})$ is generally not unbiased for $\beta=h(\theta)$. In certain cases we can infer the direction of bias.

**Proof.**
Jensen's inequality (Theorem 2.9) states that if $h(u)$ is concave then

$$
    𝔼[\widehat{\beta}]=𝔼[h(\widehat{\theta})] \leq h(𝔼[\widehat{\theta}])=h(\theta)=\beta
$$

so $\widehat{\beta}$ is biased downwards. Similarly if $h(u)$ is convex then

$$
    𝔼[\widehat{\beta}]=𝔼[h(\widehat{\theta})] \geq h(𝔼[\widehat{\theta}])=h(\theta)=\beta
$$

so $\widehat{\beta}$ is biased upwards.

**Note (addendum).** Mathematical completion: Applying Theorem 2.9 (Jensen's inequality; Bass (2024, Proposition 21.6), Davidson (1994, Theorem 9.12), and companion `hansen_2022_econometrics :: Result (Jensen's Inequality B.27)`) requires a convex interval $I \subseteq ℝ$ such that $ℙ(\widehat{\theta} \in I) = 1$, $h : I \to ℝ$ is convex or concave on $I$, $𝔼\vert\widehat{\theta}\vert \lt \infty$ with $𝔼[\widehat{\theta}] = \theta \in I$, and $𝔼\vert h(\widehat{\theta})\vert \lt \infty$ so $\mathop{\mathrm{bias}}\nolimits[h(\widehat{\theta})]$ is finite (without $𝔼\vert h(\widehat{\theta})\vert \lt \infty$, $\widehat{\theta} = X _ {1} \sim t _ {2}$ is unbiased for $\theta = 0$ with $𝔼\vert\widehat{\theta}\vert \lt \infty$ by `Result (3.14 Student t moments)`, yet for convex $h(u) = u^{2}$ we have $𝔼[h(\widehat{\theta})] = \infty$). Moreover, when $h$ is strictly convex on $I$, $𝔼\vert h(\widehat{\theta})\vert \lt \infty$, and $\theta$ lies in the interior $I^{\circ}$ (or $ℙ(\widehat{\theta} = \theta) \lt 1$ on $I$), choosing a supporting subgradient $c \in [h _ {-}^{\prime}(\theta), h _ {+}^{\prime}(\theta)]$ via Davidson (1994, Lemma 9.13) gives $h(u) - h(\theta) - c(u - \theta) \gt 0$ for every $u \in I \setminus \lbrace\theta\rbrace$, so taking expectations proves strict upward bias $𝔼[h(\widehat{\theta})] \gt h(\theta)$ (resp. strict downward bias $𝔼[h(\widehat{\theta})] \lt h(\theta)$ for strictly concave $h$) if and only if $\widehat{\theta}$ is non-degenerate ($ℙ(\widehat{\theta} = \theta) \lt 1$).

**Note.** The remainder of the paragraph applies Jensen’s inequality first to a concave transformation and then to a convex one. Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 324-324; proof lines 325-337; manuscript p. 136.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L132-L145). Also: [`result_6_9_bias_nonlinear_transformations_strict`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L777-L810)

---

### Definition (6.10 sampling variance)

**Depends on:** Definition (6.8 sampling distribution)

**Statement.**
We mentioned earlier that that the distribution of an estimator $\widehat{\theta}$ is called the sampling distribution. An important feature of the sampling distribution is its variance. This is the key measure of the dispersion of its distribution. We often call the variance of the estimator the **sampling variance**. Understanding the sampling variance of estimators is one of the core components of the the theory of point estimation. In this section we show that the sampling variance of the sample mean is a simple calculation.

**Note.** Section 6.10 Estimation Variance. Source passage: Ch_06/Ch_06.md, lines 357-357; manuscript p. 137.

---

### Theorem 6.3

**Depends on:** Definition 6.2, Definition 6.7, Definition (6.10 sampling variance), Definition (6.9 population mean and variance), Exercise 4.12

**Regime.** i.i.d. observations with finite second moment.

**Delivers.** Sampling variance of the sample mean.

**Statement.**
**Theorem 6.3** If $𝔼\left[X^{2}\right]\lt\infty$ then $\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=\sigma^{2} / n$.

**Proof.**
Take the sample mean $\bar{X} _ {n}$ and consider its variance. The key is the following equality. The assumption that $X _ {i}$ are mutually independent implies that they are uncorrelated. Uncorrelatedness implies that the variance of the sum equals the sum of the variances

$$
    \mathop{\mathrm{var}}\nolimits\left[\sum _ {i=1}^{n} X _ {i}\right]=\sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits\left[X _ {i}\right] .
$$

See Exercise 4.12. The assumption of identical distributions implies $\mathop{\mathrm{var}}\nolimits\left[X _ {i}\right]=\sigma^{2}$ are identical across $i$. Hence the above expression equals $n \sigma^{2}$. Thus

$$
    \mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=\mathop{\mathrm{var}}\nolimits\left[\frac{1}{n} \sum _ {i=1}^{n} X _ {i}\right]=\frac{1}{n^{2}} \mathop{\mathrm{var}}\nolimits\left[\sum _ {i=1}^{n} X _ {i}\right]=\frac{\sigma^{2}}{n} .
$$

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and i.i.d. (or more generally, pairwise uncorrelated) observations $X _ {1}, \dots, X _ {n}$ with common mean $\mu$ and common finite second moment $𝔼[X _ {i}^{2}] \lt \infty$ (companion `hansen_2022_econometrics :: Result (4.3 sample mean variance)`). First, $𝔼[X^{2}] \lt \infty$ implies $𝔼\vert X\vert \le (𝔼[X^{2}])^{1/2} \lt \infty$ (Davidson (1994, Theorem 9.23)), so $\mu = 𝔼[X _ {i}]$ is finite, $𝔼[\bar{X} _ {n}] = \mu$ by Theorem 6.1, and $\vert(X _ {i} - \mu)(X _ {j} - \mu)\vert \le \frac{1}{2}((X _ {i} - \mu)^{2} + (X _ {j} - \mu)^{2}) \in L^{1}(ℙ)$. To make the proof self-contained without relying on unsolved Exercise 4.12, note that for $i \ne j$, mutual independence of $X _ {i}$ and $X _ {j}$ implies independence of $X _ {i} - \mu$ and $X _ {j} - \mu$, so Bass (2024, Theorem 21.10) and Davidson (1994, Theorem 9.17) give $𝔼[(X _ {i} - \mu)(X _ {j} - \mu)] = 𝔼[X _ {i} - \mu]𝔼[X _ {j} - \mu] = 0$; expanding the square directly via Bass (2024, Theorem 7.4) gives $\mathop{\mathrm{var}}\nolimits[\sum _ {i=1}^{n}X _ {i}] = 𝔼[(\sum _ {i=1}^{n}(X _ {i} - \mu))^{2}] = \sum _ {i=1}^{n}𝔼[(X _ {i} - \mu)^{2}] + \sum _ {1 \le i \ne j \le n}𝔼[(X _ {i} - \mu)(X _ {j} - \mu)] = n\sigma^{2}$, whence $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] = \frac{1}{n^{2}}(n\sigma^{2}) = \frac{\sigma^{2}}{n}$ (by contrast, under finite-population sampling without replacement of size $n$ from $N \ge 2$ units, negative cross-observation covariance scales $\sigma^{2}/n$ by the finite-population correction $\frac{N - n}{N - 1} \le 1$; cf. Kallenberg (2005, Proposition 1.12)).

**Note.** The preceding calculation sums the variances of independent observations. The proof cites Exercise 4.12, which is UNVERIFIED as an exercise posed without a solution. Section 6.10 Estimation Variance. Source passage: Ch_06/Ch_06.md, lines 371-371; proof lines 359-369; manuscript p. 137.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Kallenberg, Olav (2005): *Probabilistic Symmetries and Invariance Principles*, Springer. · [DOI 10.1007/0-387-28861-9](https://doi.org/10.1007/0-387-28861-9) · [ISBN 978-0-387-25115-8](https://openlibrary.org/isbn/9780387251158)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L165-L173). Also: [`theorem_6_3_uncorrelated`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L812-L829), [`theorem_6_3_pairwise`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L147-L163)

---

### Theorem 6.4

**Depends on:** Definition (6.10 sampling variance)

**Regime.** Affine transformation of an estimator by fixed coefficients, no additional moment condition stated.

**Delivers.** Variance scales by the square of the slope.

**Statement.**
**Theorem 6.4** If $\widehat{\beta}=a \widehat{\theta}+b$ then $\mathop{\mathrm{var}}\nolimits[\widehat{\beta}]=a^{2} \mathop{\mathrm{var}}\nolimits[\widehat{\theta}]$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 6.4): Assume $𝔼[\widehat{\theta}^{2}] \lt \infty$ (so $𝔼\vert\widehat{\theta}\vert \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] \lt \infty$; without finite variance, $a = 0$ and $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] = \infty$ produce $\mathop{\mathrm{var}}\nolimits[\widehat{\beta}] = 0$ against the indeterminate product $0^{2} \cdot \infty$) and let $a, b \in ℝ$ be deterministic constants. Then $𝔼[\widehat{\beta}^{2}] = 𝔼[(a\widehat{\theta} + b)^{2}] \le 2a^{2}𝔼[\widehat{\theta}^{2}] + 2b^{2} \lt \infty$, and by linearity of expectation (Theorem 2.5; Bass (2024, Theorem 7.4)) $𝔼[\widehat{\beta}] = a𝔼[\widehat{\theta}] + b$, so $\widehat{\beta} - 𝔼[\widehat{\beta}] = a(\widehat{\theta} - 𝔼[\widehat{\theta}])$. Squaring and taking expectations yields $\mathop{\mathrm{var}}\nolimits[\widehat{\beta}] = 𝔼[a^{2}(\widehat{\theta} - 𝔼[\widehat{\theta}])^{2}] = a^{2}𝔼[(\widehat{\theta} - 𝔼[\widehat{\theta}])^{2}] = a^{2}\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]$ (matching Theorem 2.7 and Bass (2024, Definition (mean and variance)); for vector $\widehat{\theta} \in ℝ^{m}$ with $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$ and deterministic $𝑨 \in ℝ^{k \times m}$, $𝒃 \in ℝ^{k}$, Theorem 4.22 and Davidson (1994, Theorem 9.18) give $\mathop{\mathrm{var}}\nolimits[𝑨\widehat{\theta} + 𝒃] = 𝑨\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]𝑨^{\prime}$, and companion `hansen_2022_econometrics :: Result (4.6 covariance under a linear transformation)` gives the conditional regression analogue).

**Note.** Section 6.10 Estimation Variance. Source passage: Ch_06/Ch_06.md, lines 377-377; manuscript p. 137.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L175-L180)

---

### Definition 6.10

**Depends on:** Definition 6.6

**Statement.**
**Definition 6.10** The **mean squared error** of an estimator $\widehat{\theta}$ for $\theta$ is

$$
    \mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]=𝔼\left[(\widehat{\theta}-\theta)^{2}\right] .
$$

**Note (addendum).** Mathematical completion: For scalar $\widehat{\theta}, \theta \in ℝ$ with $\vert\theta\vert \lt \infty$, $(\widehat{\theta} - \theta)^{2} \ge 0$ is Borel-measurable so $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}] \in [0, \infty]$ always exists, and $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}] \lt \infty$ if and only if $𝔼[\widehat{\theta}^{2}] \lt \infty$ (since $(\widehat{\theta} - \theta)^{2} \le 2\widehat{\theta}^{2} + 2\theta^{2}$ and $\widehat{\theta}^{2} \le 2(\widehat{\theta} - \theta)^{2} + 2\theta^{2}$). Note the two distinct multivariate extensions used in the books: `Result (6.15 properties of multivariate sample means)` defines the $m \times m$ MSE matrix $𝔼[(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}]$, whereas `Definition (15.2 weighted mean squared error)` and companion `hansen_2022_econometrics :: Definition (28.2 weighted mean-squared error)` define scalar weighted MSE $𝔼[(\widehat{\theta} - \theta)^{\prime}𝑾(\widehat{\theta} - \theta)]$.

**Note.** Section 6.11 Mean Squared Error. Source passage: Ch_06/Ch_06.md, lines 385-389; manuscript p. 137.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 6.5

**Depends on:** Definition 6.8, Definition (6.10 sampling variance), Definition 6.10

**Regime.** Any estimator with finite variance.

**Delivers.** Decomposition of mean squared error into variance and squared bias.

**Statement.**
**Theorem 6.5** For any estimator with a finite variance, mse $[\widehat{\theta}]=\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]+(\mathop{\mathrm{bias}}\nolimits[\widehat{\theta}])^{2}$.

**Proof.**
By expanding the square we find that

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits[\widehat{\theta}] & =𝔼\left[(\widehat{\theta}-\theta)^{2}\right] \cr
    & =𝔼\left[(\widehat{\theta}-𝔼[\widehat{\theta}]+𝔼[\widehat{\theta}]-\theta)^{2}\right] \cr
    & =𝔼\left[(\widehat{\theta}-𝔼[\widehat{\theta}])^{2}\right]+2 𝔼[\widehat{\theta}-𝔼[\widehat{\theta}]] (𝔼[\widehat{\theta}]-\theta)+(𝔼[\widehat{\theta}]-\theta)^{2} \cr
    & =\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]+(\mathop{\mathrm{bias}}\nolimits[\widehat{\theta}])^{2} .
    \end{aligned}
$$

Thus the MSE is the variance plus the squared bias. The MSE as a measure of accuracy combines the variance and bias.

**Note (addendum).** Mathematical completion: Requires both a finite parameter $\vert\theta\vert \lt \infty$ and $𝔼[\widehat{\theta}^{2}] \lt \infty$ (so $𝔼\vert\widehat{\theta}\vert \lt \infty$, $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] \lt \infty$, and $\mathop{\mathrm{bias}}\nolimits[\widehat{\theta}] = 𝔼[\widehat{\theta}] - \theta \in ℝ$ are all finite). Setting $U = \widehat{\theta} - 𝔼[\widehat{\theta}] \in L^{2}(ℙ) \subset L^{1}(ℙ)$ and the deterministic constant $c = 𝔼[\widehat{\theta}] - \theta \in ℝ$, $(U + c)^{2} = U^{2} + 2c U + c^{2}$ has integrable summands, so linearity of expectation (Bass (2024, Theorem 7.4)) gives $𝔼[(U + c)^{2}] = 𝔼[U^{2}] + 2c𝔼[U] + c^{2} = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}] + c^{2}$ since $𝔼[U] = 𝔼[\widehat{\theta}] - 𝔼[\widehat{\theta}] = 0$ (see `Result (15.2 weighted bias-variance decomposition)` and companion `hansen_2022_econometrics :: Definition (28.2 weighted mean-squared error)` for the multivariate weighted-trace counterpart).

**Note.** The square is expanded in the preceding display and the cross term vanishes. Section 6.11 Mean Squared Error. Source passage: Ch_06/Ch_06.md, lines 404-404; proof lines 391-402; manuscript p. 138.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L182-L196)

---

### Result (6.11 mean squared error of the sample mean)

**Depends on:** Theorem 6.5, Theorem 6.1, Theorem 6.3

**Regime.** i.i.d. observations with finite variance.

**Delivers.** Exact mean squared error of the sample mean.

**Statement.**
Since $\bar{X} _ {n}$ is unbiased this means

$$
    \mathop{\mathrm{mse}}\nolimits\left[\bar{X} _ {n}\right]=\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=\frac{\sigma^{2}}{n} .
$$

**Proof.**
When an estimator is unbiased its MSE equals its variance.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and i.i.d. (or pairwise uncorrelated equal-mean, equal-variance) observations with $𝔼[X^{2}] \lt \infty$, which ensures $𝔼\vert X\vert \lt \infty$, $\mathop{\mathrm{bias}}\nolimits[\bar{X} _ {n}] = 0$ by Theorem 6.1, $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] = \sigma^{2}/n \lt \infty$ by Theorem 6.3, and hence $\mathop{\mathrm{mse}}\nolimits[\bar{X} _ {n}] = \sigma^{2}/n$ by Theorem 6.5 (companion `hansen_2022_econometrics :: Result (4.3 sample mean variance)`).

**Note.** The immediately preceding sentence specializes the decomposition to an unbiased estimator. Section 6.11 Mean Squared Error. Source passage: Ch_06/Ch_06.md, lines 407-411; proof lines 406-406; manuscript p. 138.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L198-L212). Also: [`result_6_11_mean_squared_error_sample_mean_uncorrelated`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L831-L845)

---

### Definition (6.12 best linear unbiased estimator)

**Depends on:** Definition 6.9, Definition (6.10 sampling variance)

**Statement.**
In this section we derive the best linear unbiased estimator (BLUE) of $\mu$. By "best" we mean "lowest variance". By "linear" we mean "a linear function of $X _ {i}$ ". This class of estimators is $\widetilde{\mu}=\sum _ {i=1}^{n} w _ {i} X _ {i}$ where the weights $w _ {i}$ are freely selected.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and deterministic weights $w _ {1}, \dots, w _ {n} \in ℝ$ not depending on the sample or unknown parameters (companion `hansen_2022_econometrics :: Definition (4.8 linear estimator)`). If the linear class is broadened to affine estimators $\widetilde{\mu} = w _ {0} + \sum _ {i=1}^{n}w _ {i}X _ {i}$ with deterministic intercept $w _ {0} \in ℝ$, requiring unbiasedness $𝔼 _ {F}[\widetilde{\mu}] = w _ {0} + (\sum _ {i=1}^{n}w _ {i})\mu(F) = \mu(F)$ across any family $ℱ$ containing at least two distributions with distinct means $\mu _ {1} \ne \mu _ {2}$ forces $(\sum _ {i=1}^{n}w _ {i} - 1)(\mu _ {1} - \mu _ {2}) = 0$, hence $\sum _ {i=1}^{n}w _ {i} = 1$ and $w _ {0} = 0$, reducing back to homogeneous linear combinations.

**Note.** Section 6.12 Best Unbiased Estimator. Source passage: Ch_06/Ch_06.md, lines 415-415; manuscript p. 138.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 6.6

**Depends on:** Definition 6.2, Definition 6.7, Definition (6.12 best linear unbiased estimator), Definition (6.9 population mean and variance)

**Regime.** i.i.d. observations with finite variance, linear unbiased estimators of the mean.

**Delivers.** Minimum variance of the sample mean among linear unbiased estimators.

**Statement.**
**Theorem 6.6** **Best Linear Unbiased Estimator (BLUE)**. If $\sigma^{2}\lt\infty$ the sample mean $\bar{X} _ {n}$ has the lowest variance among all linear unbiased estimators of $\mu$.

**Proof.**
Unbiasedness requires

$$
    𝔼[\tilde{\mu}]=𝔼\left[\sum _ {i=1}^{n} w _ {i} X _ {i}\right]=\sum _ {i=1}^{n} w _ {i} 𝔼\left[X _ {i}\right]=\sum _ {i=1}^{n} w _ {i} \mu=\mu,
$$

which holds if and only if $\sum _ {i=1}^{n} w _ {i}=1$. The variance of $\widetilde{\mu}$ is

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\mu}]=\mathop{\mathrm{var}}\nolimits\left[\sum _ {i=1}^{n} w _ {i} X _ {i}\right]=\sigma^{2} \sum _ {i=1}^{n} w _ {i}^{2} .
$$

Hence the best (minimum variance) estimator is $\widetilde{\mu}=\sum _ {i=1}^{n} w _ {i} X _ {i}$ with the weights selected to minimize $\sum _ {i=1}^{n} w _ {i}^{2}$ subject to the restriction $\sum _ {i=1}^{n} w _ {i}=1$.

This can be solved by Lagrangian methods. The problem is to minimize

$$
    L\left(w _ {1}, \ldots, w _ {n}\right)=\sum _ {i=1}^{n} w _ {i}^{2}-\lambda\left(\sum _ {i=1}^{n} w _ {i}-1\right) .
$$

The first order condition with respect to $w _ {i}$ is $2 w _ {i}-\lambda=0$ or $w _ {i}=\lambda / 2$. This implies the optimal weights are all identical, which implies they must satisfy $w _ {i}=1 / n$ in order to satisfy $\sum _ {i=1}^{n} w _ {i}=1$. We conclude that the BLUE estimator is

$$
    \sum _ {i=1}^{n} \frac{1}{n} X _ {i}=\bar{X} _ {n} .
$$

We have shown that the sample mean is BLUE.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and i.i.d. (or merely pairwise uncorrelated) observations with common mean $\mu$ and common variance $0 \le \sigma^{2} \lt \infty$ ($𝔼[X^{2}] \lt \infty$; this is the intercept-only $k = 1, 𝑿 = 𝟏 _ {n}$ specialization of the Gauss-Markov theorem in `hansen_2022_econometrics :: Result (4.8 best linear unbiased estimator)` and `hansen_2022_econometrics :: Theorem 4.2`). Three points complete the formalization: (1) *Unbiasedness characterization*: For a single law with $\mu = 0$, $(\sum _ {i=1}^{n}w _ {i})\mu = \mu$ holds for all $w \in ℝ^{n}$ (and $w = 0$ gives zero variance); the equivalence $𝔼 _ {F}[\widetilde{\mu}] = \mu(F) \iff \sum _ {i=1}^{n}w _ {i} = 1$ holds because unbiasedness (`Definition 6.9`) is imposed across a family $ℱ$ containing at least one distribution with $\mu(F) \ne 0$ (such as $ℱ _ {2} = \lbrace F : 𝔼 _ {F}[X^{2}] \lt \infty\rbrace$). (2) *Global optimality and strict uniqueness without second-order calculus gaps*: For any $w _ {1}, \dots, w _ {n} \in ℝ$ satisfying $\sum _ {i=1}^{n}w _ {i} = 1$, expanding $\sum _ {i=1}^{n}(w _ {i} - \frac{1}{n})^{2}$ yields $\sum _ {i=1}^{n}w _ {i}^{2} - \frac{1}{n} = \sum _ {i=1}^{n}(w _ {i} - \frac{1}{n})^{2} + \frac{2}{n}\sum _ {i=1}^{n}(w _ {i} - \frac{1}{n}) = \sum _ {i=1}^{n}(w _ {i} - \frac{1}{n})^{2} \ge 0$, with equality if and only if $w _ {1} = \dots = w _ {n} = \frac{1}{n}$. Multiplying by $\sigma^{2} \ge 0$ gives $\mathop{\mathrm{var}}\nolimits[\widetilde{\mu}] = \frac{\sigma^{2}}{n} + \sigma^{2}\sum _ {i=1}^{n}(w _ {i} - \frac{1}{n})^{2} \ge \frac{\sigma^{2}}{n} = \mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}]$ globally; when $0 \lt \sigma^{2} \lt \infty$, $\bar{X} _ {n}$ is the *unique* BLUE, whereas when $\sigma^{2} = 0$, every weight vector with $\sum _ {i=1}^{n}w _ {i} = 1$ gives $\widetilde{\mu} = \mu$ a.s. and variance ${0}$. (3) *Unbiasedness vs. MSE admissibility*: Optimality in Theorem 6.6 requires *unbiasedness*; dropping unbiasedness allows linear shrinkage $(1 - w)\bar{X} _ {n}$ to achieve lower MSE at small $\vert\mu\vert$ (Theorem 15.2; `hansen_2022_econometrics :: Theorem 28.11`), and in dimension $m \ge 3$ feasible nonlinear James-Stein estimators strictly dominate $\bar{X} _ {n}$ in weighted MSE across *all* $\mu \in ℝ^{m}$ (Stein (1956); James and Stein (1961); Theorem 15.3; `hansen_2022_econometrics :: Theorem 28.12`).

**Note.** The section enforces the weight-sum constraint and minimizes the variance by a Lagrangian before stating the theorem. Section 6.12 Best Unbiased Estimator. Source passage: Ch_06/Ch_06.md, lines 444-444; proof lines 416-442; manuscript p. 138.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) James, W. and Charles M. Stein (1961): “Estimation with quadratic loss,” *Proceedings of the Fourth Berkeley Symposium on Mathematical Statistics and Probability*, 1, 361-380. · [Reprint DOI 10.1007/978-1-4612-0919-5_30](https://doi.org/10.1007/978-1-4612-0919-5_30) (3) Stein, Charles (1956): “Inadmissibility of the usual estimator for the mean of a multivariate normal distribution,” in *Proceedings of the Third Berkeley Symposium on Mathematical Statistics and Probability*, *Volume 1: Contributions to the Theory of Statistics*, Jerzy Neyman (editor), 197-206. University of California Press. · [DOI 10.1525/9780520313880-018](https://doi.org/10.1525/9780520313880-018)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L882-L900). Also: [`theorem_6_6_uncorrelated_var_eq`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L847-L880), [`theorem_6_6_uncorrelated_eq_iff`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L902-L929), [`theorem_6_6_eq_iff`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L931-L944), [`theorem_6_6_pairwise`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L216-L254), [`theorem_6_6`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L256-L266)

---

### Theorem 6.7

**Depends on:** Definition 6.2, Definition 6.7, Definition 6.9, Definition (6.10 sampling variance), Definition (6.9 population mean and variance), Theorem 11.2

**Regime.** i.i.d. observations with finite variance, unbiased estimators of the population mean.

**Delivers.** Minimum variance of the sample mean among all unbiased estimators.

**Statement.**
**Theorem 6.7** **Best Unbiased Estimator**. If $\sigma^{2}\lt\infty$ the sample mean $\bar{X} _ {n}$ has the lowest variance among all unbiased estimators of $\mu$.

**Proof.** Not proved in source. The book says: "In Section 11.6, Theorem 11.2 will establish a stronger result. We state it here for contrast."

**Note (addendum).** Mathematical completion (omitted proof of Theorem 6.7): Assume $n \ge 1$. Three structural points and a complete measure-theoretic proof are needed: (1) *Exact nonparametric unbiasedness class*: "All unbiased estimators of $\mu$" means Borel-measurable statistics $T(X _ {1}, \dots, X _ {n})$ that are unbiased (`Definition 6.9`) across the entire finite-variance family $ℱ _ {2} = \lbrace F : \int _ {ℝ}x^{2}\thinspace dF(x) \lt \infty\rbrace$, matching Theorem 11.1 and Theorem 11.2 (and the $k = 1, 𝑿 = 𝟏 _ {n}$ specialization of `hansen_2022_econometrics :: Theorem 4.4`; cf. Halmos (1946, Theorem 5), Lee (1990, Theorem 1.1.2), and Lee (1990, Theorem 1.1.3)). Over smaller parametric families the literal claim fails: for $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Uniform}[\mu - \frac{1}{2}, \mu + \frac{1}{2}]$ with $n \ge 3$, the midrange $\widetilde{\mu} = \frac{1}{2}(X _ {(1)} + X _ {(n)})$ is unbiased for all $\mu \in ℝ$ with $\mathop{\mathrm{var}}\nolimits[\widetilde{\mu}] = \frac{1}{2(n+1)(n+2)} \lt \frac{1}{12n} = \mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}]$ (whereas in the parametric normal model $\mathrm{N}(\mu, \sigma^{2})$, $\bar{X} _ {n}$ is also UMVUE by Theorem 10.6 and Lehmann and Scheffé (1950, Theorem 3.1)). (2) *Complete Radon-Nikodym proof for arbitrary* $P \in ℱ _ {2}$ (removing Theorem 11.1's bounded-support and Lebesgue-density assumptions): Let $P \in ℱ _ {2}$ have mean $\mu$ and variance $\sigma^{2} \lt \infty$, and let $T$ be unbiased across $ℱ _ {2}$ with $𝔼 _ {P^{\otimes n}}[T^{2}] \lt \infty$ (if $𝔼 _ {P^{\otimes n}}[T^{2}] = \infty$, $\mathop{\mathrm{var}}\nolimits _ {P^{\otimes n}}[T] = \infty \ge \sigma^{2}/n$ is immediate). For each $K \gt 0$, set $g _ {K}(x) = (x - \mu)\mathbb{1}\lbrace\vert x - \mu\vert \le K\rbrace$ and $\psi _ {K}(x) = g _ {K}(x) - 𝔼 _ {P}[g _ {K}(X)]$, so $\vert\psi _ {K}(x)\vert \le 2K$ everywhere and $𝔼 _ {P}[\psi _ {K}(X)] = 0$. For every $t \in (-\frac{1}{2K}, \frac{1}{2K})$, $1 + t\psi _ {K}(x) \gt 0$, $\int (1 + t\psi _ {K}(x))\thinspace dP(x) = 1$, and $\int x^{2}(1 + t\psi _ {K}(x))\thinspace dP(x) \le 2\int x^{2}\thinspace dP(x) \lt \infty$, so $dP _ {t}(x) = (1 + t\psi _ {K}(x))\thinspace dP(x)$ defines $P _ {t} \in ℱ _ {2}$ with mean $\mu(P _ {t}) = \mu + t\thinspace 𝔼 _ {P}[(X - \mu)\psi _ {K}(X)]$. Unbiasedness of $T$ at $P _ {t}$ gives $\mu + t\thinspace 𝔼 _ {P}[(X - \mu)\psi _ {K}(X)] = 𝔼 _ {P _ {t}^{\otimes n}}[T] = 𝔼 _ {P^{\otimes n}}[T\prod _ {i=1}^{n}(1 + t\psi _ {K}(X _ {i}))]$ for all $\vert t\vert \lt \frac{1}{2K}$. Because $\prod _ {i=1}^{n}(1 + t\psi _ {K}(X _ {i})) = 1 + t\sum _ {i=1}^{n}\psi _ {K}(X _ {i}) + \sum _ {m=2}^{n}t^{m}e _ {m}(\psi _ {K}(X _ {1}), \dots, \psi _ {K}(X _ {n}))$ is a finite polynomial in $t$ with bounded coefficients and $T \in L^{1}(P^{\otimes n})$, equating linear coefficients in $t$ yields $𝔼 _ {P^{\otimes n}}[(T - \mu)\sum _ {i=1}^{n}\psi _ {K}(X _ {i})] = 𝔼 _ {P}[(X - \mu)\psi _ {K}(X)] = 𝔼 _ {P}[(X - \mu)^{2}\mathbb{1}\lbrace\vert X - \mu\vert \le K\rbrace]$. Letting $K \to \infty$, $(X - \mu)^{2} \in L^{1}(P)$ and Dominated Convergence (Bass (2024, Theorem 7.9)) imply $\sum _ {i=1}^{n}\psi _ {K}(X _ {i}) \to n(\bar{X} _ {n} - \mu)$ in $L^{2}(P^{\otimes n})$ and the right-hand side tends to $\sigma^{2}$, giving $\mathop{\mathrm{cov}}\nolimits _ {P^{\otimes n}}(T, \bar{X} _ {n}) = \frac{\sigma^{2}}{n} = \mathop{\mathrm{var}}\nolimits _ {P^{\otimes n}}(\bar{X} _ {n})$. Hence $\mathop{\mathrm{cov}}\nolimits _ {P^{\otimes n}}(T - \bar{X} _ {n}, \bar{X} _ {n}) = 0$ and $\mathop{\mathrm{var}}\nolimits _ {P^{\otimes n}}(T) = \frac{\sigma^{2}}{n} + 𝔼 _ {P^{\otimes n}}[(T - \bar{X} _ {n})^{2}] \ge \frac{\sigma^{2}}{n}$, with equality iff $T = \bar{X} _ {n}$ $P^{\otimes n}$-a.s. (3) *Nonlinear admissibility caveat*: In dimension $m \ge 3$ (`Result (6.15 properties of multivariate sample means)`), restricting to unbiased estimators is essential, as biased James-Stein estimators uniformly dominate $\bar{X} _ {n}$ under quadratic MSE risk (Stein (1956); James and Stein (1961); Theorem 15.3; Theorem 15.6; `hansen_2022_econometrics :: Theorem 28.12`).

**Note.** Section 6.12 Best Unbiased Estimator. Source passage: Ch_06/Ch_06.md, lines 450-450; manuscript p. 139.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Halmos, Paul R. (1946): “The theory of unbiased estimation,” *The Annals of Mathematical Statistics*, 17, 34-43. · [DOI 10.1214/aoms/1177731020](https://doi.org/10.1214/aoms/1177731020) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) James, W. and Charles M. Stein (1961): “Estimation with quadratic loss,” *Proceedings of the Fourth Berkeley Symposium on Mathematical Statistics and Probability*, 1, 361-380. · [Reprint DOI 10.1007/978-1-4612-0919-5_30](https://doi.org/10.1007/978-1-4612-0919-5_30) (5) Lee, A. J. (1990): *U-Statistics: Theory and Practice*, Marcel Dekker. · [ISBN 0-8247-8253-4](https://openlibrary.org/isbn/0824782534) (6) Lehmann, Erich L. and Henry Scheffé (1950): “Completeness, similar regions, and unbiased estimation: Part I,” *Sankhyā*, 10, 305-340. · [JSTOR 25048038](https://www.jstor.org/stable/25048038) (7) Stein, Charles (1956): “Inadmissibility of the usual estimator for the mean of a multivariate normal distribution,” in *Proceedings of the Third Berkeley Symposium on Mathematical Statistics and Probability*, *Volume 1: Contributions to the Theory of Statistics*, Jerzy Neyman (editor), 197-206. University of California Press. · [DOI 10.1525/9780520313880-018](https://doi.org/10.1525/9780520313880-018)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L747-L762). Also: [`theorem_6_7_var_eq_add`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L946-L1040), [`theorem_6_7_eq_iff`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L1042-L1074), [`theorem_6_7_probMeasure`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L764-L775)

---

[Next part](part_02.md)
