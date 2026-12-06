[Econometrics: records](../README.md) / [`ch09`](../ch09.md) / part 1 of 4

### Definition (9.1 point hypothesis)

**Depends on:** none

**Statement.**
Hypothesis tests attempt to assess whether there is evidence contrary to a proposed restriction. Let $\theta=r(\beta)$ be a $q \times 1$ parameter of interest where $r: ℝ^{k} \rightarrow \Theta \subset ℝ^{q}$ is some transformation. For example, $\theta$ may be a single coefficient, e.g. $\theta=\beta _ {j}$, the difference between two coefficients, e.g. $\theta=\beta _ {j}-\beta _ {\ell}$, or the ratio of two coefficients, e.g. $\theta=\beta _ {j} / \beta _ {\ell}$.

A point hypothesis concerning $\theta$ is a proposed restriction such as

$$
    \theta=\theta _ {0} \qquad (9.1)
$$

where $\theta _ {0}$ is a hypothesized (known) value.

More generally, letting $\beta \in B \subset ℝ^{k}$ be the parameter space, a hypothesis is a restriction $\beta \in B _ {0}$ where $B _ {0}$ is a proper subset of $B$. This specializes to (9.1) by setting $B _ {0}=\left\lbrace\beta \in B: r(\beta)=\theta _ {0}\right\rbrace$.

**Note (addendum).** Mathematical completion: When $r$ has coordinate singularities (such as the ratio $\theta = \beta _ {j}/\beta _ {\ell}$), its domain must be restricted to $B \subseteq \lbrace\beta \in ℝ^{k} : \beta _ {\ell} \neq 0\rbrace$ rather than all of $ℝ^{k}$ so that $r : B \to \Theta \subseteq ℝ^{q}$ is everywhere well-defined. When $B \subseteq ℝ^{k}$ is closed (or Borel) and $r : B \to ℝ^{q}$ is continuous, the null parameter set $B _ {0} = \lbrace\beta \in B : r(\beta) = \theta _ {0}\rbrace = r^{-1}(\lbrace\theta _ {0}\rbrace)$ is closed in $B$ (and Borel measurable in $ℝ^{k}$); for $B _ {0}$ to be a nonempty proper subset of $B$ ($\emptyset \subsetneq B _ {0} \subsetneq B$), $\theta _ {0}$ must lie in the image $r(B)$ (feasibility) and $r$ must not be identically equal to $\theta _ {0}$ on $B$ (non-triviality).

**Note.** Section 9.1 Hypotheses. Source passage: Ch_09/Ch_09.md, lines 11-21; manuscript p. 221.

---

### Definition 9.1

**Depends on:** Definition (9.1 point hypothesis)

**Statement.**
**Definition 9.1** The **null hypothesis** $ℍ _ {0}$ is the restriction $\theta=\theta _ {0}$ or $\beta \in B _ {0}$.

**Note (addendum).** Mathematical completion: In the semiparametric linear projection model (`Definition (7.1 linear projection coefficient)`), the data-generating law $P \in 𝒫$ is not uniquely indexed by $\beta(P) := 𝑸 _ {XX}(P)^{-1}𝔼 _ {P}[XY]$; thus even a point restriction $\theta = r(\beta(P)) = \theta _ {0}$ (with $q \lt k$ or nonparametric error/regressor laws) induces a **composite** null family of probability distributions $𝒫 _ {0} := \lbrace P \in 𝒫 : \beta(P) \in B _ {0}\rbrace$ (`hansen_2022_probabilitystatistics :: Definition 13.1`, `hansen_2022_probabilitystatistics :: Definition (13.2 point hypothesis)`).

**Note.** Section 9.1 Hypotheses. Source passage: Ch_09/Ch_09.md, lines 27-27; manuscript p. 221.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition 9.2

**Depends on:** Definition 9.1, Definition (9.1 point hypothesis)

**Statement.**
**Definition 9.2** The **alternative hypothesis** $ℍ _ {1}$ is the set $\left\lbrace\theta \in \Theta: \theta \neq \theta _ {0}\right\rbrace$ or $\left\lbrace\beta \in B: \beta \notin B _ {0}\right\rbrace$.

**Note (addendum).** Mathematical completion: Under `Definition 9.1` and `Definition 9.2`, the unrestricted parameter space partitions into disjoint sets $B = B _ {0} \sqcup B _ {1}$ with $B _ {1} := B \setminus B _ {0} = \lbrace\beta \in B : r(\beta) \neq \theta _ {0}\rbrace$ (and at the distributional level $𝒫 = 𝒫 _ {0} \sqcup 𝒫 _ {1}$ with $𝒫 _ {1} := \lbrace P \in 𝒫 : \beta(P) \notin B _ {0}\rbrace$), whereas directional or restricted alternatives (such as $\theta \gt \theta _ {0}$ in `Definition (9.4 one-sided t tests)`) restrict $𝒫 _ {1}$ to a strict subset of $𝒫 \setminus 𝒫 _ {0}$ (`hansen_2022_probabilitystatistics :: Definition 13.2`).

**Note.** Section 9.1 Hypotheses. Source passage: Ch_09/Ch_09.md, lines 33-33; manuscript p. 221.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (9.2 acceptance and rejection regions)

**Depends on:** Definition 9.1, Definition 9.2

**Statement.**
The decision is based on the data and so is a mapping from the sample space to the decision set. This splits the sample space into two regions $S _ {0}$ and $S _ {1}$ such that if the observed sample falls into $S _ {0}$ we accept $ℍ _ {0}$, while if the sample falls into $S _ {1}$ we reject $ℍ _ {0}$. The set $S _ {0}$ is called the **acceptance region** and the set $S _ {1}$ the **rejection** or **critical region**.

**Note (addendum).** Mathematical completion: On the $n$-observation sample space $(𝒳 _ {n}, ℬ _ {n}) = ((ℝ \times ℝ^{k})^{n}, ℬ(ℝ \times ℝ^{k})^{\otimes n})$, a non-randomized decision rule requires $S _ {1} \in ℬ _ {n}$ and $S _ {0} = 𝒳 _ {n} \setminus S _ {1} \in ℬ _ {n}$ ($S _ {0} \cap S _ {1} = \emptyset$, $S _ {0} \cup S _ {1} = 𝒳 _ {n}$) so that rejection probabilities $ℙ _ {P}^{\otimes n}(S _ {1}) = 𝔼 _ {P}^{\otimes n}[\phi _ {n}]$ are well-defined via the Borel measurable test function $\phi _ {n} := \mathbb{1} _ {S _ {1}} : 𝒳 _ {n} \to \lbrace0, 1\rbrace$.

**Note.** Section 9.2 Acceptance and Rejection. Source passage: Ch_09/Ch_09.md, lines 50-50; manuscript p. 222-223.

---

### Definition (9.2 test statistic and critical value)

**Depends on:** Definition (9.2 acceptance and rejection regions)

**Statement.**
It is convenient to express this mapping as a real-valued function called a **test statistic**

$$
    T=T\left(\left(Y _ {1}, X _ {1}\right), \ldots,\left(Y _ {n}, X _ {n}\right)\right)
$$

relative to a **critical value** $c$. The hypothesis test then consists of the decision rule:

1. Accept $ℍ _ {0}$ if $T \leq c$.
2. Reject $ℍ _ {0}$ if $T\gt c$.

**Note (addendum).** Mathematical completion: Requiring $T : (ℝ \times ℝ^{k})^{n} \to ℝ$ (or $[-\infty, +\infty]$ with a measurable fallback value such as ${0}$ on finite-sample rank-deficiency or zero-denominator events $\lbrace\det(𝑿^{\prime}𝑿) = 0\rbrace \cup \lbrace s(\widehat{\theta}) = 0\rbrace$) to be Borel measurable ensures that for every $c \in ℝ$ the rejection region $S _ {1} = T^{-1}((c, +\infty])$ and acceptance region $S _ {0} = T^{-1}([-\infty, c])$ belong to $ℬ(ℝ \times ℝ^{k})^{\otimes n}$.

**Note.** Section 9.2 Acceptance and Rejection. Source passage: Ch_09/Ch_09.md, lines 52-61; manuscript p. 223.

---

### Definition (9.2 absolute t-statistic)

**Depends on:** Definition 9.1

**Statement.**
The most commonly used test statistic is the absolute value of the t-statistic

$$
    T=\left\vert T\left(\theta _ {0}\right)\right\vert \qquad (9.2)
$$

where

$$
    T(\theta)=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} \qquad (9.3)
$$

is the t-statistic from (7.33), $\widehat{\theta}$ is a point estimator, and $s(\widehat{\theta})$ its standard error. $T$ is an appropriate statistic when testing hypotheses on individual coefficients or real-valued parameters $\theta=h(\beta)$ and $\theta _ {0}$ is the hypothesized value. Quite typically $\theta _ {0}=0$, as interest focuses on whether or not a coefficient equals zero, but this is not the only possibility. For example, interest may focus on whether an elasticity $\theta$ equals 1, in which case we may wish to test $ℍ _ {0}: \theta=1$.

**Referenced equations:**

$$
    T(\theta)=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} . \qquad (7.33)
$$

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of $T(\theta _ {0}) = (\widehat{\theta} - \theta _ {0})/s(\widehat{\theta})$ and $T = \vert T(\theta _ {0})\vert$ requires $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (so $\widehat{\beta}$ and $\widehat{\theta} = r(\widehat{\beta})$ exist; note the prose writes $h(\beta)$ for the scalar transformation $r(\beta)$ of (7.33)) and strictly positive standard error $s(\widehat{\theta}) = \sqrt{n^{-1}\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹}} \gt 0$, which holds with probability approaching ${1}$ under `Assumption 7.2`, `Assumption 7.3` (with $\nabla r$ continuous near $\beta$), `Assumption 7.4`, and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$.

**Note.** Section 9.2 Acceptance and Rejection. Source passage: Ch_09/Ch_09.md, lines 67-79; manuscript p. 223.

---

### Definition (9.3 Type I error and size)

**Depends on:** Definition 9.1, Definition (9.2 test statistic and critical value)

**Statement.**
A false rejection of the null hypothesis $ℍ _ {0}$ (rejecting $ℍ _ {0}$ when $ℍ _ {0}$ is true) is called a **Type I error**. The probability of a Type I error is called the **size** of the test.

$$
    ℙ\left[\text { Reject } ℍ _ {0} \mid ℍ _ {0} \text { true }\right]=ℙ\left[T\gt c \mid ℍ _ {0} \text { true }\right] . \qquad (9.4)
$$

The **uniform size** of the test is the supremum of (9.4) across all data distributions which satisfy $ℍ _ {0}$. A primary goal of test construction is to limit the incidence of Type I error by bounding the size of the test.

**Note (addendum).** Mathematical completion: In formal decision theory, for a model $𝒫 = 𝒫 _ {0} \sqcup 𝒫 _ {1}$, (9.4) evaluated at a specific $P \in 𝒫 _ {0}$ is the **null rejection probability** $\alpha _ {n}(P) := P^{\otimes n}(T _ {n} \gt c) \in [0, 1]$, whereas the exact finite-sample **uniform size** is $\mathop{\mathrm{Size}}\nolimits _ {n} := \sup _ {P \in 𝒫 _ {0}} P^{\otimes n}(T _ {n} \gt c)$ (`hansen_2022_probabilitystatistics :: Definition 13.6`, `hansen_2022_probabilitystatistics :: Definition 13.10`). Passing to $n \to \infty$, one always has $\sup _ {P \in 𝒫 _ {0}} \limsup _ {n \to \infty} P^{\otimes n}(T _ {n} \gt c) \le \limsup _ {n \to \infty} \sup _ {P \in 𝒫 _ {0}} P^{\otimes n}(T _ {n} \gt c) =: \mathop{\mathrm{AsySize}}\nolimits$ (`hansen_2022_probabilitystatistics :: Definition (13.17 uniform asymptotic size)`), and the inequality can be strict when nuisance parameters approach rank-deficiency or weak-identification boundaries (`hansen_2022_probabilitystatistics :: Result (13.17 failure of uniform size control)`; Andrews, Cheng, and Guggenberger (2020, Theorem 2.1)).

**Note.** Section 9.3 Type I Error. Source passage: Ch_09/Ch_09.md, lines 83-89; manuscript p. 223.

**Note (references).** (1) Andrews, Donald W. K., Xu Cheng, and Patrik Guggenberger (2020): “Generic results for establishing the asymptotic size of confidence sets and tests,” *Journal of Econometrics*, 218, 496-531. · [DOI 10.1016/j.jeconom.2020.04.027](https://doi.org/10.1016/j.jeconom.2020.04.027) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (9.3 asymptotic null distribution)

**Depends on:** Definition (9.2 test statistic and critical value), Definition 9.1

**Statement.**
For the reasons discussed in Chapter 7, in typical econometric models the exact sampling distributions of estimators and test statistics are unknown and hence we cannot explicitly calculate (9.4). Instead, we typically rely on asymptotic approximations. Suppose that the test statistic has an asymptotic distribution under $ℍ _ {0}$. That is, when $ℍ _ {0}$ is true

$$
    T \underset{d}{\longrightarrow} \xi \qquad (9.5)
$$

as $n \rightarrow \infty$ for some continuously-distributed random variable $\xi$. This is not a substantive restriction as most conventional econometric tests satisfy (9.5). Let $G(u)=ℙ[\xi \leq u]$ denote the distribution of $\xi$. We call $\xi$ (or $G$ ) the **asymptotic null distribution**.

**Referenced equations:**

$$
    ℙ\left[\text { Reject } ℍ _ {0} \mid ℍ _ {0} \text { true }\right]=ℙ\left[T\gt c \mid ℍ _ {0} \text { true }\right] . \qquad (9.4)
$$

**Note (addendum).** Mathematical completion: Formally, (9.5) means that for a fixed null data-generating law $P \in 𝒫 _ {0}$, $T _ {n} \xrightarrow{d} \xi _ {P}$ under $P^{\otimes n}$ (`Definition 6.2`), where "continuously-distributed" means $u \mapsto G _ {P}(u) := ℙ[\xi _ {P} \le u]$ is continuous on all of $ℝ$ ($ℙ[\xi _ {P} = u] = 0$ for every $u \in ℝ$, which requires no Lebesgue density though standard limits such as $\vert Z\vert$ and $\chi _ {q}^{2}$ possess continuous densities on $(0, \infty){}$).

**Note.** Section 9.3 Type I Error. Source passage: Ch_09/Ch_09.md, lines 91-97; manuscript p. 223.

---

### Definition (9.3 asymptotically pivotal statistic)

**Depends on:** Definition (9.3 asymptotic null distribution)

**Statement.**
It is desirable to design test statistics $T$ whose asymptotic null distribution $G$ is known and does not depend on unknown parameters. In this case we say that $T$ is **asymptotically pivotal**.

**Note (addendum).** Mathematical completion: Formally, $T _ {n}$ is **asymptotically pivotal** on $𝒫 _ {0}$ if there exists a single known probability distribution $G$ on $ℝ$, free of $P$, such that $T _ {n} \xrightarrow{d} \xi \sim G$ under $P^{\otimes n}$ for every $P \in 𝒫 _ {0}$, ensuring $\lim _ {n \to \infty} P^{\otimes n}(T _ {n} \gt c) = 1 - G(c)$ is constant across $𝒫 _ {0}$ at every continuity point $c$ of $G$ (pointwise asymptotic similarity).

**Note.** Section 9.3 Type I Error. Source passage: Ch_09/Ch_09.md, lines 99-99; manuscript p. 224.

---

### Definition (9.3 asymptotic size)

**Depends on:** Definition (9.3 Type I error and size), Definition (9.3 asymptotic null distribution)

**Statement.**
We define the **asymptotic size** of the test as the asymptotic probability of a Type I error:

$$
    \lim _ {n \rightarrow \infty} ℙ\left[T\gt c \mid ℍ _ {0} \text { true }\right]=ℙ[\xi\gt c]=1-G(c) .
$$

**Note (addendum).** Mathematical completion: The limit equality $\lim _ {n \to \infty} ℙ _ {P}[T _ {n} \gt c] = 1 - \lim _ {n \to \infty} ℙ _ {P}[T _ {n} \le c] = 1 - G(c) = ℙ[\xi \gt c]$ holds by `Definition 6.2` (the Portmanteau characterization of convergence in distribution; van der Vaart (1998, Lemma 2.2)) if and only if $c$ is a continuity point of $G$ ($ℙ[\xi = c] = 0$, guaranteed for all $c \in ℝ$ under `Definition (9.3 asymptotic null distribution)`). Without continuity at $c$, the equality fails: if $T _ {n} = n^{-1} \xrightarrow{d} \xi \equiv 0$ and $c = 0$, then $ℙ[T _ {n} \gt 0] = 1 \not\to 0 = ℙ[\xi \gt 0]$.

**Note.** Section 9.3 Type I Error. Source passage: Ch_09/Ch_09.md, lines 103-107; manuscript p. 224.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition (9.3 significance level and asymptotic critical value)

**Depends on:** Definition (9.3 asymptotic size), Definition (9.3 asymptotically pivotal statistic)

**Statement.**
In the dominant approach to hypothesis testing the researcher pre-selects a **significance level** $\alpha \in$ $(0,1)$ and then selects $c$ so the asymptotic size is no larger than $\alpha$. When the asymptotic null distribution $G$ is pivotal we accomplish this by setting $c$ equal to the $1-\alpha$ quantile of the distribution $G$. (If the distribution $G$ is not pivotal more complicated methods must be used.) We call $c$ the **asymptotic critical value** because it has been selected from the asymptotic null distribution.

**Note (addendum).** Mathematical completion: When $G$ is continuous on $ℝ$ (`Definition (9.3 asymptotic null distribution)`), $\lim _ {u \to -\infty} G(u) = 0$ and $\lim _ {u \to +\infty} G(u) = 1$ imply by the Intermediate Value Theorem that $\lbrace c \in ℝ : 1 - G(c) = \alpha\rbrace$ is nonempty for every $\alpha \in (0, 1)$, and setting $c = G^{-1}(1 - \alpha) := \inf\lbrace u \in ℝ : G(u) \ge 1 - \alpha\rbrace$ (`hansen_2022_probabilitystatistics :: Definition 11.2`) achieves exact equality $1 - G(c) = \alpha$ (`hansen_2022_probabilitystatistics :: Theorem 13.1`); if $G$ is also strictly increasing on $\lbrace u \in ℝ : 0 \lt G(u) \lt 1\rbrace$, this solution $c$ is unique.

**Note.** Section 9.3 Type I Error. Source passage: Ch_09/Ch_09.md, lines 111-111; manuscript p. 224.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 9.1

**Depends on:** Definition (9.2 absolute t-statistic), Definition (9.3 asymptotic size), Definition (9.3 significance level and asymptotic critical value), Assumption 7.2, Assumption 7.3, Theorem 7.11

**Regime.** i.i.d. observations, finite fourth moments, positive definite regressor second moment, differentiable restriction with full-rank derivative, and the scalar point null. Inherited: Assumptions 7.2 and 7.3.

**Delivers.** Standard normal limit of the signed t-statistic and asymptotic size α for the two-sided test.

**Statement.**
**Theorem 9.1** Under Assumptions 7.2, 7.3, and $ℍ _ {0}: \theta=\theta _ {0} \in ℝ, T\left(\theta _ {0}\right) \xrightarrow[d]{ } Z \sim$ $\mathrm{N}(0,1)$. For $c$ satisfying $\alpha=2(1-\Phi(c)), ℙ\left[\left\vert T\left(\theta _ {0}\right)\right\vert\gt c \mid ℍ _ {0}\right] \rightarrow \alpha$, and the test "Reject $ℍ _ {0}$ if $\left\vert T\left(\theta _ {0}\right)\right\vert\gt c$ " has asymptotic size $\alpha$.

**Referenced equations:**

$$
    T=\left\vert T\left(\theta _ {0}\right)\right\vert \qquad (9.2)
$$

$$
    \begin{aligned}
    ℙ[\vert Z\vert \leq u] & =ℙ[-u \leq Z \leq u] \cr
    & =ℙ[Z \leq u]-ℙ[Z\lt-u] \cr
    & =\Phi(u)-\Phi(-u) \cr
    & =2 \Phi(u)-1 . \qquad (7.34)
    \end{aligned}
$$

$$
    T(\theta)=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} \qquad (9.3)
$$

**Proof.**
For example, if the test statistic equals the absolute t-statistic from (9.2), then we know from Theorem 7.11 that if $\theta=\theta _ {0}$ (that is, the null hypothesis holds), then $T \xrightarrow[d]{ }\vert Z\vert$ as $n \rightarrow \infty$ where $Z \sim \mathrm{\nobreakspace N}(0,1)$. This means that $G(u)=ℙ[\vert\mathrm{Z}\vert \leq u]=2 \Phi(u)-1$, the distribution of the absolute value of the standard normal as shown in (7.34). This distribution does not depend on unknowns and is pivotal.

We see that the asymptotic size of the test is a simple function of the asymptotic null distribution $G$ and the critical value $c$. For example, the asymptotic size of a test based on the absolute t-statistic with critical value $c$ is $2(1-\Phi(c))$.

As we mentioned earlier, the most common test of the one-dimensional hypothesis $ℍ _ {0}: \theta=\theta _ {0} \in ℝ$ against the alternative $ℍ _ {1}: \theta \neq \theta _ {0}$ is the absolute value of the t-statistic (9.3). We now formally state its asymptotic null distribution, which is a simple application of Theorem 7.11.

**Note (addendum).** Mathematical completion (missing `Assumption 7.4` in statement, rank-deficiency counterexamples, and complete derivation): (1) *Omitted hypothesis `Assumption 7.4` and exact smoothness*: Although the printed statement lists only `Assumption 7.2` and `Assumption 7.3`, the proof invokes `Theorem 7.11`, which additionally requires **`Assumption 7.4` ($V _ {\theta} = 𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$)** together with a consistent covariance estimator $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ (`Theorem 7.6` or `Theorem 7.7`) and differentiability of $r$ on an open neighborhood $U$ of the true $\beta _ {0}$ with $\beta \mapsto \nabla r(\beta)$ continuous at $\beta _ {0}$, as `Assumption 7.3` reads (required by `Theorem 7.10` for $\widehat{𝑹} = \nabla r(\widehat{\beta}) \xrightarrow{p} 𝑹$, whereas Fréchet differentiability at $\beta _ {0}$ alone suffices for `Theorem 7.9`). Dropping `Assumption 7.4` falsifies the theorem: if $Y _ {i} = X _ {i}^{\prime}\beta _ {0}$ with $e _ {i} \equiv 0$ a.s. and $𝑸 _ {XX} \gt 0$, `Assumption 7.2` and `Assumption 7.3` hold for $\theta = \beta _ {1} = \theta _ {0}$, yet $\Omega = 𝟎$ and $V _ {\theta} = 0$, leaving $\widehat{\theta} = \theta _ {0}$ and $s(\widehat{\theta}) = 0$ identically so $T(\theta _ {0}) = 0/0$ is undefined. Likewise, without the rank condition $𝑹(\beta _ {0}) \neq 0$ standard normality fails even when ${\Omega \gt 0}$ (this example also violates `Assumption 7.4`, which for $q = 1$ already forces $𝑹(\beta _ {0}) \neq 0$, so the rank condition is redundant once `Assumption 7.4` is added): for $k = 1$, $r(\beta) = \beta^{2}$ at $\beta _ {0} = 0$ ($\theta _ {0} = 0$) with $\sqrt{n}\widehat{\beta} \xrightarrow{d} \sqrt{V _ {\beta}}Z$ ($Z \sim \mathrm{N}(0, 1){}$) and $\widehat{V} _ {\beta} \xrightarrow{p} V _ {\beta} \gt 0$, $\widehat{R} = 2\widehat{\beta}$ gives $s(\widehat{\theta}) = 2\vert\widehat{\beta}\vert\sqrt{\widehat{V} _ {\beta}/n}$ and $T(0) = \frac{\widehat{\beta}^{2}}{2\vert\widehat{\beta}\vert\sqrt{\widehat{V} _ {\beta}/n}} = \frac{\sqrt{n}\vert\widehat{\beta}\vert}{2\sqrt{\widehat{V} _ {\beta}}} \xrightarrow{d} \frac{1}{2}\vert Z\vert \not\sim \mathrm{N}(0, 1)$, so $ℙ[\vert T(0)\vert \gt 1.96] \to ℙ[\vert Z\vert \gt 3.92] \approx 8.9 \times 10^{-5} \neq 0.05$ (cf. Fang and Santos (2019, Theorem 2.1)). (2) *Complete derivation*: Under `Assumption 7.2`, `Assumption 7.3` ($\nabla r$ continuous near $\beta _ {0}$), `Assumption 7.4`, $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$, and $ℍ _ {0} : r(\beta _ {0}) = \theta _ {0} \in ℝ$, `Theorem 7.9` and `Theorem 7.10` yield $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, V _ {\theta})$ and $\widehat{V} _ {\theta} = \widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} \xrightarrow{p} V _ {\theta} \gt 0$ (so $ℙ[s(\widehat{\theta}) \gt 0] \to 1$). By `Theorem 6.7` and `Theorem 5.2` (`Theorem 7.11`), $T(\theta _ {0}) = \frac{\sqrt{n}(\widehat{\theta} - \theta _ {0})}{\sqrt{\widehat{V} _ {\theta}}} \xrightarrow{d} Z \sim \mathrm{N}(0, 1)$, and `Theorem 6.7` gives $\vert T(\theta _ {0})\vert \xrightarrow{d} \vert Z\vert$. For $\alpha \in (0, 1)$, $\Phi : ℝ \to (0, 1)$ is continuous and strictly increasing with $1 - \alpha/2 \in (1/2, 1)$, so $c = \Phi^{-1}(1 - \alpha/2) \gt 0$ uniquely solves $\alpha = 2(1 - \Phi(c))$; since $\vert Z\vert$ has continuous CDF $G(u) = (2\Phi(u) - 1)\mathbb{1}\lbrace u \ge 0\rbrace$ on $ℝ$ (`Result (7.12 distribution of the absolute standard normal)`), Portmanteau convergence (`Definition 6.2`) gives $ℙ[\vert T(\theta _ {0})\vert \gt c \mid ℍ _ {0}] = 1 - ℙ[\vert T(\theta _ {0})\vert \le c \mid ℍ _ {0}] \to 1 - (2\Phi(c) - 1) = \alpha$ (pointwise asymptotic size $\alpha$; note uniform finite-sample size across all heavy-tailed distributions satisfying `Assumption 7.2` equals ${1}$ by Bahadur and Savage (1956, Corollary 2), whereas restricting to a uniformly $(2 + \delta)$-integrable class yields uniform asymptotic size $\alpha$ as in `hansen_2022_probabilitystatistics :: Result (13.17 uniform size control for the t-ratio)`).

**Note.** Section 9.3 obtains the absolute-normal null law and its rejection probability. Section 9.4 invokes Theorem 7.11 for the signed statistic immediately before the box. Section 9.4 t tests. Source passage: Ch_09/Ch_09.md, lines 118-118; proof lines 101-101, 109-109, 116-116; manuscript p. 224.

**Note (references).** (1) Bahadur, Raghu R. and Leonard J. Savage (1956): “The nonexistence of certain statistical procedures in nonparametric problems,” *The Annals of Mathematical Statistics*, 27, 1115-1122. · [DOI 10.1214/aoms/1177728077](https://doi.org/10.1214/aoms/1177728077) (2) Fang, Z. and Santos, A. (2019). "Inference on Directionally Differentiable Functions." Review of Economic Studies 86(1), 377–412. · [DOI 10.1093/restud/rdy049](https://doi.org/10.1093/restud/rdy049) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L443-L588)

---

### Definition (9.4 one-sided t tests)

**Depends on:** Definition 9.1, Definition 9.2, Definition (9.2 absolute t-statistic), Definition (9.3 significance level and asymptotic critical value)

**Statement.**
The alternative hypothesis $\theta \neq \theta _ {0}$ is sometimes called a "two-sided" alternative. In contrast, sometimes we are interested in testing for one-sided alternatives such as $ℍ _ {1}: \theta\gt\theta _ {0}$ or $ℍ _ {1}: \theta\lt\theta _ {0}$. Tests of $\theta=\theta _ {0}$ against $\theta\gt\theta _ {0}$ or $\theta\lt\theta _ {0}$ are based on the signed t-statistic $T=T\left(\theta _ {0}\right)$. The hypothesis $\theta=\theta _ {0}$ is rejected in favor of $\theta\gt\theta _ {0}$ if $T\gt c$ where $c$ satisfies $\alpha=1-\Phi(c)$. Negative values of $T$ are not taken as evidence against $ℍ _ {0}$, as point estimates $\widehat{\theta}$ less than $\theta _ {0}$ do not point to $\theta\gt\theta _ {0}$. Since the critical values are taken from the single tail of the normal distribution they are smaller than for two-sided tests. Specifically, the asymptotic 5\% critical value is $c=1.645$. Thus, we reject $\theta=\theta _ {0}$ in favor of $\theta\gt\theta _ {0}$ if $T\gt1.645$.

Conversely, tests of $\theta=\theta _ {0}$ against $\theta\lt\theta _ {0}$ reject $ℍ _ {0}$ for negative t-statistics, e.g. if $T\lt-c$. Large positive values of $T$ are not evidence for $ℍ _ {1}: \theta\lt\theta _ {0}$. An asymptotic 5\% test rejects if $T\lt-1.645$.

**Note (addendum).** Mathematical completion: Under `Assumption 7.2`, `Assumption 7.3`, and `Assumption 7.4` with $\alpha \in (0, 1)$ and $c = \Phi^{-1}(1 - \alpha)$ ($\Phi^{-1}(0.95) \approx 1.64485 \simeq 1.645$), the upper-tail test $\lbrace T(\theta _ {0}) \gt c\rbrace$ also controls pointwise asymptotic size over the **composite** one-sided null $ℍ _ {0}^{\le} : \theta \le \theta _ {0}$: writing $T(\theta _ {0}) = T(\theta) + \frac{\sqrt{n}(\theta - \theta _ {0})}{\sqrt{\widehat{V} _ {\theta}}}$, at the boundary $\theta = \theta _ {0}$ we have $ℙ _ {\theta _ {0}}[T(\theta _ {0}) \gt c] \to 1 - \Phi(c) = \alpha$, whereas for any strict interior null point $\theta \lt \theta _ {0}$, $T(\theta) \xrightarrow{d} \mathrm{N}(0, 1)$ and $\frac{\sqrt{n}(\theta - \theta _ {0})}{\sqrt{\widehat{V} _ {\theta}}} \xrightarrow{p} -\infty$ imply $ℙ _ {\theta}[T(\theta _ {0}) \gt c] \to 0 \lt \alpha$, so $\sup _ {\theta \le \theta _ {0}} \lim _ {n \to \infty} ℙ _ {\theta}[T(\theta _ {0}) \gt c] = \alpha$ (and symmetrically $\sup _ {\theta \ge \theta _ {0}} \lim _ {n \to \infty} ℙ _ {\theta}[T(\theta _ {0}) \lt -c] = \alpha$ for $ℍ _ {1} : \theta \lt \theta _ {0}$).

**Note.** Section 9.4 t tests. Source passage: Ch_09/Ch_09.md, lines 122-124; manuscript p. 224-225.

---

### Definition (9.5 Type II error and power)

**Depends on:** Definition 9.1, Definition 9.2, Definition (9.2 test statistic and critical value)

**Statement.**
A false acceptance of the null hypothesis $ℍ _ {0}$ (accepting $ℍ _ {0}$ when $ℍ _ {1}$ is true) is called a **Type II error**. The rejection probability under the alternative hypothesis is called the **power** of the test, and equals 1 minus the probability of a Type II error:

$$
    \pi(\theta)=ℙ\left[\text { Reject } ℍ _ {0} \mid ℍ _ {1} \text { true }\right]=ℙ\left[T\gt c \mid ℍ _ {1} \text { true }\right] .
$$

We call $\pi(\theta)$ the **power function** and is written as a function of $\theta$ to indicate its dependence on the true value of the parameter $\theta$.

**Note (addendum).** Mathematical completion: In semiparametric regression models where many distributions $P \in 𝒫 _ {1}$ share the same parameter value $\theta = r(\beta(P))$, the exact finite-sample power $\pi _ {n}(P) := P^{\otimes n}(T _ {n} \gt c) = 1 - P^{\otimes n}(T _ {n} \le c)$ is a functional of the full distribution $P$ (not solely $\theta$, e.g. through $𝑽 _ {\theta}(P)$ and higher moments), reducing to a function of $(\theta, 𝑽 _ {\theta})$ only in the Pitman local asymptotic limit (`Theorem 9.10`, `Theorem 9.11`); extending $P \mapsto \pi _ {n}(P)$ across all $P \in 𝒫$ unifies size on $𝒫 _ {0}$ and power on $𝒫 _ {1}$ (`hansen_2022_probabilitystatistics :: Definition 13.5`, `hansen_2022_probabilitystatistics :: Definition 13.7`).

**Note.** Section 9.5 Type II Error and Power. Source passage: Ch_09/Ch_09.md, lines 132-138; manuscript p. 225.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (9.6 statistical significance)

**Depends on:** Definition (9.3 significance level and asymptotic critical value), Definition (9.2 test statistic and critical value)

**Statement.**
When a test rejects $ℍ _ {0}$ at the 5\% significance level it is common to say that the statistic is **statistically significant** and if the test accepts $ℍ _ {0}$ it is common to say that the statistic is **not statistically significant** or that it is **statistically insignificant**. It is helpful to remember that this is simply a compact way of saying "Using the statistic $T$ the hypothesis $ℍ _ {0}$ can [cannot] be rejected at the asymptotic 5\% level." Furthermore, when the null hypothesis $ℍ _ {0}: \theta=0$ is rejected it is common to say that the coefficient $\theta$ is statistically significant, because the test has rejected the hypothesis that the coefficient is equal to zero.

**Note (addendum).** Mathematical completion: By `Definition (9.19 test statistic inversion)`, for the two-sided $t$-test at $\alpha = 0.05$ ($c = \Phi^{-1}(0.975) \approx 1.96$), "statistically significant" ($\vert T(0)\vert \gt c$) is logically equivalent to $0 \notin [\widehat{\theta} - c\thinspace s(\widehat{\theta}),\thinspace \widehat{\theta} + c\thinspace s(\widehat{\theta})]$, whereas "statistically insignificant" ($\vert T(0)\vert \le c$) implies only that ${0}$ lies inside the $95{\char"25}$ confidence set alongside uncountably many nonzero alternatives $\theta = O(n^{-1/2})$ whose Type II error probability $1 - \pi _ {n}(P)$ approaches $1 - \alpha = 0.95$ (`hansen_2022_probabilitystatistics :: Result (13.7 interpretation of nonrejection)`).

**Note.** Section 9.6 Statistical Significance. Source passage: Ch_09/Ch_09.md, lines 163-163; manuscript p. 226.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (9.7 asymptotic p-value)

**Depends on:** Definition (9.3 asymptotic null distribution), Definition (9.3 significance level and asymptotic critical value)

**Statement.**
The answer is to report what is known as the **asymptotic p-value**

$$
    p=1-G(T) .
$$

Since the distribution function $G$ is monotonically increasing, the p-value is a monotonically decreasing function of $T$ and is an equivalent test statistic. Instead of rejecting $ℍ _ {0}$ at the significance level $\alpha$ if $T\gt c$, we can reject $ℍ _ {0}$ if $p\lt\alpha$. Thus it is sufficient to report $p$, and let the reader decide. In practice, the p-value is calculated numerically. For example, in MATLAB the command is `2*(1-normalcdf(abs(t)))`.

It is instructive to interpret $p$ as the **marginal significance level**: the smallest value of $\alpha$ for which the test $T$ "rejects" the null hypothesis. That is, $p=0.11$ means that $T$ rejects $ℍ _ {0}$ for all significance levels greater than 0.11, but fails to reject $ℍ _ {0}$ for significance levels less than 0.11.

**Note (printed slip).** The MATLAB command printed for the p-value calls normalcdf; the MATLAB function for the normal distribution function is normcdf.

**Note (addendum).** Mathematical completion: For a general right-continuous nondecreasing CDF $G$ and critical value $c(\alpha) := G^{-1}(1 - \alpha) = \inf\lbrace u \in ℝ : G(u) \ge 1 - \alpha\rbrace$ ($\alpha \in (0, 1){}$), the Galois equivalence $G(t) \ge 1 - \alpha \iff t \ge c(\alpha)$ gives $\lbrace p \lt \alpha\rbrace = \lbrace G(T) \gt 1 - \alpha\rbrace \subseteq \lbrace T \ge c(\alpha)\rbrace$ and $\lbrace T \gt c(\alpha)\rbrace \subseteq \lbrace G(T) \ge 1 - \alpha\rbrace = \lbrace p \le \alpha\rbrace$; the exact sample-by-sample equivalence $\lbrace p \lt \alpha\rbrace = \lbrace T \gt c(\alpha)\rbrace$ and the marginal-significance identity $p = 1 - G(T) = \inf\lbrace\alpha \in (0, 1) : T \gt c(\alpha)\rbrace$ hold whenever $G$ is continuous on $ℝ$ and strictly increasing on $\lbrace u \in ℝ : 0 \lt G(u) \lt 1\rbrace$ (`hansen_2022_probabilitystatistics :: Result (13.15 p-value rejection rule)`).

**Note.** Section 9.7 P-Values. Source passage: Ch_09/Ch_09.md, lines 180-188; manuscript p. 227.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (9.7 uniform null limit of the p-value)

**Depends on:** Definition (9.7 asymptotic p-value), Definition (9.3 asymptotic null distribution)

**Regime.** Under the null hypothesis, T converges in distribution to a variable with continuous, strictly increasing distribution function G. No moment condition is stated.

**Delivers.** Convergence in distribution of the asymptotic p-value to the uniform distribution on [0,1].

**Statement.**
Thus $p \xrightarrow[d]{ } \mathrm{U}[0,1]$.

**Proof.**
Furthermore, the asymptotic p-value has a very convenient asymptotic null distribution. Since $T \xrightarrow[d]{ }$ $\xi$ under $ℍ _ {0}$, then $p=1-G(T) \xrightarrow[d]{ } 1-G(\xi)$, which has the distribution

$$
    \begin{aligned}
    ℙ[1-G(\xi) \leq u] & =ℙ[1-u \leq G(\xi)] \cr
    & =1-ℙ\left[\xi \leq G^{-1}(1-u)\right] \cr
    & =1-G\left(G^{-1}(1-u)\right) \cr
    & =1-(1-u) \cr
    & =u,
    \end{aligned}
$$

which is the uniform distribution on $[0,1]$. (This calculation assumes that $G(u)$ is strictly increasing which is true for conventional asymptotic distributions such as the normal.)

**Note (addendum).** Mathematical completion (proof under mere continuity of $G$ without strict monotonicity, and failure under atoms): Continuity of $G : ℝ \to [0, 1]$ on $ℝ$ alone—without strict monotonicity on zero-probability intervals—is both necessary and sufficient for $1 - G(\xi) \sim \mathrm{U}[0, 1]$ and $p = 1 - G(T) \xrightarrow{d} \mathrm{U}[0, 1]$. *Complete proof*: Assume $T \xrightarrow{d} \xi$ under $ℍ _ {0}$ where $G(x) := ℙ[\xi \le x]$ is continuous on $ℝ$. First, because $x \mapsto 1 - G(x)$ is continuous on $ℝ$, the Continuous Mapping Theorem (`Theorem 6.7`) gives $p = 1 - G(T) \xrightarrow{d} 1 - G(\xi)$. Second, fix any $u \in (0, 1)$ and let $q(1 - u) := \inf\lbrace x \in ℝ : G(x) \ge 1 - u\rbrace \in ℝ$ be the generalized quantile (`hansen_2022_probabilitystatistics :: Definition 11.2`). Continuity of $G$ implies $G(q(1 - u)) = 1 - u$ and $ℙ[\xi = q(1 - u)] = 0$, while right-continuity yields the exact Galois equivalence $G(x) \ge 1 - u \iff x \ge q(1 - u)$ for all $x \in ℝ$ even if $G$ has flat segments (van der Vaart (1998, Lemma 21.1)). Therefore $ℙ[1 - G(\xi) \le u] = ℙ[G(\xi) \ge 1 - u] = ℙ[\xi \ge q(1 - u)] = 1 - ℙ[\xi \lt q(1 - u)] = 1 - G(q(1 - u)) = u$ for all $u \in (0, 1)$ (with $ℙ[1 - G(\xi) \le u] = 0$ for $u \le 0$ and ${1}$ for $u \ge 1$), proving $1 - G(\xi) \sim \mathrm{U}[0, 1]$. *Counterexample without continuity*: If $\xi \sim \mathop{\mathrm{Bernoulli}}\nolimits(1/2)$, $1 - G(\xi) \in \lbrace0, 1/2\rbrace$ is discrete (anti-conservative: $ℙ[1 - G(\xi) \le u] \ge u$ for all $u \in [0, 1]$, e.g. $= \frac{1}{2} \gt u$ for $u \in [0, \frac{1}{2}){}$) rather than $\mathrm{U}[0, 1]$, and for $T _ {n} := \xi - n^{-1} \xrightarrow{d} \xi$, jump discontinuities of $G$ at ${0}$ and ${1}$ break `Theorem 6.7` since $1 - G(T _ {n}) \in \lbrace1/2, 1\rbrace$ fails even to converge to $1 - G(\xi)$.

**Note.** The paragraph and aligned probability calculation before the conclusion derive the limit under the null. Section 9.7 P-Values. Source passage: Ch_09/Ch_09.md, lines 203-203; proof lines 190-202; manuscript p. 227.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L639-L678). Also: [`result_9_7_uniform_null_limit_p_converse`](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L680-L723)

---

### Procedure (9.7 asymptotic hypothesis testing)

**Depends on:** Definition (9.2 test statistic and critical value), Definition (9.3 significance level and asymptotic critical value), Definition (9.7 asymptotic p-value)

**Statement.**
We now summarize the main features of hypothesis testing.

1. Select a significance level $\alpha$.
2. Select a test statistic $T$ with asymptotic distribution $T \underset{d}{\longrightarrow} \xi$ under $ℍ _ {0}$.
3. Set the asymptotic critical value $c$ so that $1-G(c)=\alpha$, where $G$ is the distribution function of $\xi$.
4. Calculate the asymptotic p-value $p=1-G(T)$.
5. Reject $ℍ _ {0}$ if $T\gt c$, or equivalently $p\lt\alpha$.
6. Accept $ℍ _ {0}$ if $T \leq c$, or equivalently $p \geq \alpha$.
7. Report $p$ to summarize the evidence concerning $ℍ _ {0}$ versus $ℍ _ {1}$.

**Note (addendum).** Mathematical completion: Steps 3–6 are jointly well-posed and equivalent when $\alpha \in (0, 1)$, $T$ is asymptotically pivotal under $ℍ _ {0}$ (`Definition (9.3 asymptotically pivotal statistic)`), and the limit CDF $G$ is continuous on $ℝ$ and strictly increasing on $\lbrace u \in ℝ : 0 \lt G(u) \lt 1\rbrace$ (satisfied by $Z \sim \mathrm{N}(0, 1)$ on $ℝ$, $\vert Z\vert$ on $(0, \infty)$, and $\chi _ {q}^{2}$ on $(0, \infty){}$): then $c = G^{-1}(1 - \alpha)$ uniquely solves $1 - G(c) = \alpha$, $\lbrace T \gt c\rbrace = \lbrace p \lt \alpha\rbrace$ holds identically, and $\lim _ {n \to \infty} ℙ _ {ℍ _ {0}}[p \lt \alpha] = \alpha$ by `Result (9.7 uniform null limit of the p-value)`.

**Note.** Section 9.7 P-Values. Source passage: Ch_09/Ch_09.md, lines 216-224; manuscript p. 228.

---

### Definition (9.8 coefficient t-ratio)

**Depends on:** Definition (9.2 absolute t-statistic)

**Statement.**
Some applied papers (especially older ones) report t-ratios $T=\widehat{\theta} / s(\widehat{\theta})$ instead of standard errors.

**Note (addendum).** Mathematical completion: When both the point estimate $\widehat{\theta} \neq 0$ and the reported t-ratio $T = \widehat{\theta}/s(\widehat{\theta}) \neq 0$ are given without heavy rounding, the standard error is uniquely recovered via $s(\widehat{\theta}) = \widehat{\theta}/T = \vert\widehat{\theta}\vert/\vert T\vert \gt 0$ (whereas if $\widehat{\theta} = 0$, $T = 0$ regardless of $s(\widehat{\theta}) \gt 0$, rendering $s(\widehat{\theta})$ unrecoverable from $(\widehat{\theta}, T)$ alone).

**Note.** Section 9.8 t-ratios and the Abuse of Testing. Source passage: Ch_09/Ch_09.md, lines 230-230; manuscript p. 228.

---

### Definition (9.9 Wald statistic)

**Depends on:** Definition (9.1 point hypothesis)

**Statement.**
The t-test is appropriate when the null hypothesis is a real-valued restriction. More generally there may be multiple restrictions on the coefficient vector $\beta$. Suppose that we have $q\gt1$ restrictions which can be written in the form (9.1). It is natural to estimate $\theta=r(\beta)$ by the plug-in estimator $\widehat{\theta}=r(\widehat{\beta})$. To test $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$ one approach is to measure the magnitude of the discrepancy $\widehat{\theta}-\theta _ {0}$. As this is a vector there is more than one measure of its length. One simple measure is the weighted quadratic form known as the **Wald statistic**. This is (7.37) evaluated at the null hypothesis

$$
    W=W\left(\theta _ {0}\right)=\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}\left(\widehat{\theta}-\theta _ {0}\right) \qquad (9.6)
$$

where $\widehat{𝑽} _ {\widehat{\theta}}=\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹}$ is an estimator of $𝑽 _ {\widehat{\theta}}$ and $\widehat{𝑹}=\frac{\partial}{\partial \beta} r(\widehat{\beta})^{\prime}$. Notice that we can write $W$ alternatively as

$$
    W=n\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\theta}^{-1}\left(\widehat{\theta}-\theta _ {0}\right)
$$

using the asymptotic variance estimator $\widehat{𝑽} _ {\theta}$, or we can write it directly as a function of $\widehat{\beta}$ as

$$
    W=\left(r(\widehat{\beta})-\theta _ {0}\right)^{\prime}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹}\right)^{-1}\left(r(\widehat{\beta})-\theta _ {0}\right) .
$$

Also, when $r(\beta)=𝑹^{\prime} \beta$ is a linear function of $\beta$, then the Wald statistic simplifies to

$$
    W=\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)^{\prime}\left(𝑹^{\prime} \widehat{𝑽} _ {\widehat{\beta}} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right) .
$$

The Wald statistic $W$ is a weighted Euclidean measure of the length of the vector $\widehat{\theta}-\theta _ {0}$. When $q=1$ then $W=T^{2}$, the square of the t-statistic, so hypothesis tests based on $W$ and $\vert T\vert$ are equivalent. The Wald statistic (9.6) is a generalization of the t-statistic to the case of multiple restrictions. As the Wald statistic is symmetric in the argument $\widehat{\theta}-\theta _ {0}$ it treats positive and negative alternatives symmetrically. Thus the inherent alternative is always two-sided.

**Referenced equations:**

$$
    \theta=\theta _ {0} \qquad (9.1)
$$

$$
    W(\theta)=(\widehat{\theta}-\theta)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}(\widehat{\theta}-\theta)=n(\widehat{\theta}-\theta)^{\prime} \widehat{𝑽} _ {\theta}^{-1}(\widehat{\theta}-\theta) . \qquad (7.37)
$$

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of $W(\theta _ {0})$ in (9.6) requires $1 \le q \le k$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, differentiability of $r$ at $\widehat{\beta}$, $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$, and positive definiteness of the $q \times q$ matrix $\widehat{𝑽} _ {\widehat{\theta}} = \widehat{𝑹}^{\prime}\widehat{𝑽} _ {\widehat{\beta}}\widehat{𝑹} \gt 0$ (guaranteed when $\widehat{𝑽} _ {\widehat{\beta}} \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$ by `Theorem A.4`). Under any nonsingular *linear* reparameterization $\widetilde{r}(\beta) - \widetilde{\theta} _ {0} = 𝑨(r(\beta) - \theta _ {0})$ ($𝑨 \in ℝ^{q \times q}$, $\det 𝑨 \neq 0$), $\widehat{\widetilde{𝑹}} = \widehat{𝑹}𝑨^{\prime}$ implies $\widetilde{W} = (r(\widehat{\beta}) - \theta _ {0})^{\prime}𝑨^{\prime}(𝑨\widehat{𝑽} _ {\widehat{\theta}}𝑨^{\prime})^{-1}𝑨(r(\widehat{\beta}) - \theta _ {0}) = W$, so $W$ is invariant to invertible linear transformations of the restrictions, whereas nonlinear diffeomorphisms destroy invariance (`Example (9.17 powers of the mean)`).

**Note.** Section 9.9 Wald Tests. Source passage: Ch_09/Ch_09.md, lines 247-271; manuscript p. 229-230.

---

### Theorem 9.2

**Depends on:** Definition (9.9 Wald statistic), Definition (9.3 asymptotic size), Assumption 7.2, Assumption 7.3, Assumption 7.4, Theorem 7.13

**Regime.** i.i.d. regression, finite fourth moments, positive definite regressor second moment, differentiable full-rank restriction and positive definite contrast covariance under the null; inherited: Assumptions 7.2, 7.3, 7.4

**Delivers.** Chi-square null limit with q degrees of freedom and asymptotic size α for the upper-tail Wald test.

**Statement.**
**Theorem 9.2** Under Assumptions 7.2, 7.3, 7.4, and $ℍ _ {0}: \theta=\theta _ {0} \in ℝ^{q}$, then $W \xrightarrow[d]{ }$ $\chi _ {q}^{2}$. For $c$ satisfying $\alpha=1-G _ {q}(c), ℙ\left(W\gt c \mid ℍ _ {0}\right) \longrightarrow \alpha$ so the test "Reject $ℍ _ {0}$ if $W\gt c$ " has asymptotic size $\alpha$.

**Proof.**
As shown in Theorem 7.13, when $\beta$ satisfies $r(\beta)=\theta _ {0}$ then $W \xrightarrow[d]{ } \chi _ {q}^{2}$, a chi-square random variable with $q$ degrees of freedom. Let $G _ {q}(u)$ denote the $\chi _ {q}^{2}$ distribution function. For a given significance level $\alpha$ the asymptotic critical value $c$ satisfies $\alpha=1-G _ {q}(c)$. For example, the 5\% critical values for $q=1, q=2$, and $q=3$ are 3.84, 5.99, and 7.82, respectively, and in general the level $\alpha$ critical value can be calculated in MATLAB as `chi2inv(1-α,q)`. An asymptotic test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $W\gt c$. As with t-tests, it is conventional to describe a Wald test as "significant" if $W$ exceeds the 5\% asymptotic critical value.

**Note (addendum).** Mathematical completion (exact hypotheses, complete proof, and rank-deficiency counterexamples): (1) *Exact hypotheses and derivation*: Assume `Assumption 7.2`, `Assumption 7.3` ($r$ differentiable on an open neighborhood $U$ of the true $\beta _ {0}$ with $\beta \mapsto \frac{\partial}{\partial\beta}r(\beta)^{\prime}$ continuous at $\beta _ {0}$; no strengthening is needed) ($1 \le q \le k$, $\mathop{\mathrm{rank}}\nolimits(𝑹(\beta _ {0})) = q$), `Assumption 7.4` ($𝑽 _ {\theta} = 𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$), a consistent covariance estimator $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ (`Theorem 7.6` or `Theorem 7.7`), and $ℍ _ {0} : r(\beta _ {0}) = \theta _ {0} \in ℝ^{q}$. By `Theorem 7.9` and `Theorem 7.10`, $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} Z _ {\theta} \sim \mathrm{N}(𝟎, 𝑽 _ {\theta})$ and $\widehat{𝑽} _ {\theta} = \widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} \xrightarrow{p} 𝑽 _ {\theta} \gt 0$; since the positive definite cone is open, $ℙ[\widehat{𝑽} _ {\theta} \gt 0] \to 1$ and $\widehat{𝑽} _ {\theta}^{-1} \xrightarrow{p} 𝑽 _ {\theta}^{-1}$ (`Theorem 6.6`). By Slutsky's theorem (`Theorem 6.7`) and item 5 of `Theorem 5.3` (`hansen_2022_probabilitystatistics :: Theorem 5.19`), $W = \sqrt{n}(\widehat{\theta} - \theta _ {0})^{\prime}\widehat{𝑽} _ {\theta}^{-1}\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} Z _ {\theta}^{\prime}𝑽 _ {\theta}^{-1}Z _ {\theta} \sim \chi _ {q}^{2}$ (`Theorem 7.13`). Because $G _ {q}$ has positive continuous density $g _ {q}(u) = [2^{q/2}\Gamma(q/2)]^{-1}u^{q/2-1}e^{-u/2}$ on $(0, \infty)$, $c = G _ {q}^{-1}(1 - \alpha) \gt 0$ uniquely solves $\alpha = 1 - G _ {q}(c)$ for $\alpha \in (0, 1)$, and Portmanteau convergence (`Definition 6.2`) gives $ℙ[W \gt c \mid ℍ _ {0}] \to 1 - G _ {q}(c) = \alpha$. (2) *Failure of* $\chi _ {q}^{2}$ *convergence when* $\mathop{\mathrm{rank}}\nolimits(𝑹(\beta _ {0})) \lt q$: Full Jacobian rank cannot fail on its own, because `Assumption 7.4` ($𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$) already forces $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$; when the rank drops, $𝑽 _ {\theta}$ is singular, `Assumption 7.4` fails too, and the $\chi _ {q}^{2}$ limit fails even when $𝑽 _ {\beta} \gt 0$: (i) for $k = q = 1$, $r(\beta) = \beta^{2}$ at $\beta _ {0} = 0$ ($\theta _ {0} = 0$) with $\sqrt{n}\widehat{\beta} \xrightarrow{d} \mathrm{N}(0, V _ {\beta})$ and $\widehat{V} _ {\beta} \xrightarrow{p} V _ {\beta} \gt 0$, $\widehat{R} = 2\widehat{\beta}$ yields $W = \frac{n\widehat{\beta}^{4}}{4\widehat{\beta}^{2}\widehat{V} _ {\beta}} = \frac{n\widehat{\beta}^{2}}{4\widehat{V} _ {\beta}} \xrightarrow{d} \frac{1}{4}\chi _ {1}^{2} \neq \chi _ {1}^{2}$; (ii) for $k = 2, q = 1$, testing $r(\beta _ {1}, \beta _ {2}) = \beta _ {1}\beta _ {2} = 0$ at $\beta _ {0} = (0, 0)^{\prime}$ with $𝑽 _ {\beta} = 𝑰 _ {2}$ and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑰 _ {2}$ gives $\widehat{𝑹} = (\widehat{\beta} _ {2}, \widehat{\beta} _ {1})^{\prime}$ and $W = \frac{n\widehat{\beta} _ {1}^{2}\widehat{\beta} _ {2}^{2}}{\widehat{\beta} _ {1}^{2} + \widehat{\beta} _ {2}^{2} + o _ {p}(n^{-1})} \xrightarrow{d} \frac{Z _ {1}^{2}Z _ {2}^{2}}{Z _ {1}^{2} + Z _ {2}^{2}} \le \min(Z _ {1}^{2}, Z _ {2}^{2})$ ($Z _ {1}, Z _ {2} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1){}$), so $\lim _ {n \to \infty}ℙ[W \gt c] \le \alpha^{2} \ll \alpha$ (Glonek (1993, Theorem 1); Drton and Xiao (2016, Theorem 2.3), which gives the exact limit law $\chi^{2} _ {1}/4$; see also Gaffke, Heiligers, and Offinger (2002) and Drton (2009, Theorem 3.2)).

**Note.** The paragraph before the box applies Theorem 7.13 and chooses the upper chi-square critical value. Section 9.9 Wald Tests. Source passage: Ch_09/Ch_09.md, lines 275-275; proof lines 273-273; manuscript p. 230.

**Note (references).** (1) Drton, Mathias (2009): “Likelihood ratio tests and singularities,” *The Annals of Statistics*, 37, 979-1012. · [DOI 10.1214/07-aos571](https://doi.org/10.1214/07-aos571) (2) Gaffke, Norbert, Berthold Heiligers, and Robert Offinger (2002): “On the asymptotic null-distribution of the Wald statistic at singular parameter points,” *Statistics & Decisions*, 20, 379-398. · [DOI 10.1524/strm.2002.20.14.379](https://doi.org/10.1524/strm.2002.20.14.379) (3) Glonek, G. F. V. (1993): “On the behaviour of Wald statistics for the disjunction of two regular hypotheses,” *Journal of the Royal Statistical Society: Series B*, 55, 749-755. · [DOI 10.1111/j.2517-6161.1993.tb01938.x](https://doi.org/10.1111/j.2517-6161.1993.tb01938.x) (4) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L727-L843)

---

### Definition (9.9 F version of Wald statistic)

**Depends on:** Definition (9.9 Wald statistic)

**Statement.**
Some packages (including Stata) and papers report $F$ versions of Wald statistics. For any Wald statistic $W$ which tests a $q$-dimensional restriction, the $F$ version of the test is

$$
    F=W / q .
$$

When $F$ is reported, it is conventional to use $F _ {q, n-k}$ critical values and p-values rather than $\chi _ {q}^{2}$ values. The connection between Wald and F statistics is demonstrated in Section 9.14 where we show that when Wald statistics are calculated using a homoskedastic covariance matrix then $F=W / q$ is identicial to the F statistic of (5.19). While there is no formal justification to using the $F _ {q, n-k}$ distribution for non-homoskedastic covariance matrices, the $F _ {q, n-k}$ distribution provides continuity with the exact distribution theory under normality and is a bit more conservative than the $\chi _ {q}^{2}$ distribution. (Furthermore, the difference is small when $n-k$ is moderately large.)

**Referenced equations:**

$$
    \mathrm{F}=\frac{\left(\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}\right) / q}{\widehat{\sigma}^{2} /(n-k)} . \qquad (5.19)
$$

**Note (addendum).** Mathematical completion (proof of critical-value conservativeness $q F _ {q,n-k}(1 - \alpha) \gt \chi _ {q}^{2}(1 - \alpha)$ and asymptotic equivalence): Let $F _ {q,r} = \frac{Q _ {q}/q}{Q _ {r}/r}$ with independent $Q _ {q} \sim \chi _ {q}^{2}$ and $Q _ {r} \sim \chi _ {r}^{2}$ ($r = n - k \ge 1$, `hansen_2022_probabilitystatistics :: Definition (3.18 F distribution)`). As $n \to \infty$, $Q _ {r}/r \xrightarrow{p} 1$ by the WLLN (`Theorem 6.1`), so $q F _ {q,n-k} \xrightarrow{d} \chi _ {q}^{2}$ (`Theorem 6.7`) and $q c _ {F,q,n-k}(1 - \alpha) \to c _ {\chi _ {q}^{2}}(1 - \alpha)$, ensuring $\lbrace W/q \gt c _ {F,q,n-k}(1 - \alpha)\rbrace$ retains asymptotic size $\alpha$ under the assumptions of `Theorem 9.2`. To prove finite-sample conservativeness, set $S := Q _ {r}/r \gt 0$ ($𝔼[S] = 1$, $\mathop{\mathrm{var}}\nolimits[S] = 2/r \gt 0$); conditioning on $S$ gives $ℙ[q F _ {q,r} \le u] = 𝔼[G _ {q}(u S)]$ for $u \gt 0$. Because the $\chi _ {q}^{2}$ density $g _ {q}(x) \propto x^{q/2-1}e^{-x/2}$ satisfies $g _ {q}^{\prime}(x) = \frac{q - 2 - x}{2x}g _ {q}(x) \lt 0$ for all $x \gt \max(0, q - 2)$, $G _ {q}$ is strictly concave on $(0, \infty)$ when $q \in \lbrace1, 2\rbrace$, so strict Jensen's inequality (`Result (Jensen's Inequality B.27)`) yields $ℙ[q F _ {q,r} \le u] = 𝔼[G _ {q}(u S)] \lt G _ {q}(u𝔼[S]) = G _ {q}(u)$ for every $u \gt 0$ and hence $q c _ {F,q,n-k}(1 - \alpha) \gt c _ {\chi _ {q}^{2}}(1 - \alpha)$ for all $\alpha \in (0, 1)$ when $q \in \lbrace1, 2\rbrace$; for $q \ge 3$ ($G _ {q}$ convex on $(0, q - 2)$ and concave on $(q - 2, \infty){}$), the same inequality $q c _ {F,q,n-k}(1 - \alpha) \gt c _ {\chi _ {q}^{2}}(1 - \alpha)$ holds at all conventional upper-tail levels ${\alpha \le 0.25}$ (where $c _ {\chi _ {q}^{2}}(1 - \alpha) \gt q$, e.g. by Chu (1956, Theorem 1), whereas in the extreme lower tail ${\alpha \to 1}$ for $q \ge 3$ the inequality reverses).

**Note.** Section 9.9 Wald Tests. Source passage: Ch_09/Ch_09.md, lines 281-287; manuscript p. 230-231.

**Note (references).** (1) Chu, J. T. (1956): “Errors in normal approximations to the t, τ, and similar types of distribution,” *The Annals of Mathematical Statistics*, 27, 780-789. · [DOI 10.1214/aoms/1177728184](https://doi.org/10.1214/aoms/1177728184) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (9.10 homoskedastic Wald statistic)

**Depends on:** Definition (9.9 Wald statistic)

**Statement.**
If the error is known to be homoskedastic then it is appropriate to use the homoskedastic Wald statistic (7.38) which replaces $\widehat{𝑽} _ {\widehat{\theta}}$ with the homoskedastic estimator $\widehat{𝑽} _ {\widehat{\theta}}^{0}$. This statistic equals

$$
    \begin{aligned}
    W^{0} & =\left(\widehat{\theta}-\theta _ {0}\right)^{\prime}\left(\widehat{𝑽} _ {\widehat{\theta}}^{0}\right)^{-1}\left(\widehat{\theta}-\theta _ {0}\right) \cr
    & =\left(r(\widehat{\beta})-\theta _ {0}\right)^{\prime}\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} \widehat{𝑹}\right)^{-1}\left(r(\widehat{\beta})-\theta _ {0}\right) / s^{2} .
    \end{aligned}
$$

In the case of linear hypotheses $ℍ _ {0}: 𝑹^{\prime} \beta=\theta _ {0}$ we can write this as

$$
    W^{0}=\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right)^{\prime}\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-\theta _ {0}\right) / s^{2} . \qquad (9.7)
$$

We call $W^{0}$ a **homoskedastic Wald statistic** as it is appropriate when the errors are conditionally homoskedastic.

When $q=1$ then $W^{0}=T^{2}$, the square of the t-statistic where the latter is computed with a homoskedastic standard error.

**Referenced equations:**

$$
    W^{0}(\theta)=(\widehat{\theta}-\theta)^{\prime}\left(\widehat{𝑽} _ {\widehat{\theta}}^{0}\right)^{-1}(\widehat{\theta}-\theta)=n(\widehat{\theta}-\theta)^{\prime}\left(\widehat{𝑽} _ {\theta}^{0}\right)^{-1}(\widehat{\theta}-\theta) . \qquad (7.38)
$$

**Note (printed slip).** In the display defining W⁰ the second expression has its middle factor printed (R′(X′X)⁻¹R̂)⁻¹, with a hat on the second R only; read (R̂′(X′X)⁻¹R̂)⁻¹, with the estimated derivative R̂ in both places.

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of $W^{0}$ requires $n \gt k$ (so $s^{2} = (n - k)^{-1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2}$ is defined), $s^{2} \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q \le k$, which guarantees $\widehat{𝑹}^{\prime}(𝑿^{\prime}𝑿)^{-1}\widehat{𝑹} \gt 0$ (`Theorem A.4`); substituting $\widehat{𝑸} _ {XX} = n^{-1}𝑿^{\prime}𝑿$ into (7.29) reconciles $n(\widehat{𝑽} _ {\theta}^{0})^{-1} = n(s^{2}\widehat{𝑹}^{\prime}\widehat{𝑸} _ {XX}^{-1}\widehat{𝑹})^{-1} = (\widehat{𝑹}^{\prime}(𝑿^{\prime}𝑿)^{-1}\widehat{𝑹})^{-1}/s^{2}$.

**Note.** Section 9.10 Homoskedastic Wald Tests. Source passage: Ch_09/Ch_09.md, lines 303-320; manuscript p. 231.

---

[Next part](part_02.md)
