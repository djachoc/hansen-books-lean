[Probability and Statistics: records](../README.md) / [`ch06`](../ch06.md) / part 3 of 3

### Result (6.17 third moment of the normalized sample mean)

**Depends on:** Definition (6.17 normalized sample mean), Definition 6.1

**Regime.** i.i.d. observations centered at zero, using the third central moment.

**Delivers.** Exact third moment of the normalized sample mean.

**Statement.**
Thus

$$
    𝔼\left[Z _ {n}^{3}\right]=\frac{\mu _ {3}}{n^{1 / 2}} . \qquad (6.2)
$$

This shows that the third moment of the normalized sample mean $Z _ {n}$ is a scale of the third central moment of the observations. If $X$ is skewed, then $Z _ {n}$ will skew in the same direction.

**Proof.**
To calculate higher moments, for simplicity and without loss of generality assume $\mu=0$. The third moment of $Z _ {n}$ is

$$
    𝔼\left[Z _ {n}^{3}\right]=\frac{1}{n^{3 / 2}} \sum _ {i=1}^{n} \sum _ {j=1}^{n} \sum _ {k=1}^{n} 𝔼\left[X _ {i} X _ {j} X _ {k}\right] .
$$

Note that

$$
    𝔼\left[X _ {i} X _ {j} X _ {k}\right]=\left\lbrace\begin{array}{cc}
    𝔼\left[X _ {i}^{3}\right]=\mu _ {3} & \text { if } i=j=k,(n \text { instances }) \cr
    0 & \text { otherwise } .
    \end{array}\right.
$$

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and i.i.d. observations with sharp moment threshold $𝔼\vert X\vert^{3} \lt \infty$. For general $\mu = 𝔼[X] \in ℝ$, define $Y _ {i} = X _ {i} - \mu$; by `Result (6.2 transformations of an i.i.d. sample)`, $Y _ {1}, \dots, Y _ {n}$ are i.i.d. with $𝔼[Y _ {i}] = 0$, $𝔼\vert Y _ {i}\vert^{3} \lt \infty$, $𝔼[Y _ {i}^{3}] = \mu _ {3}$, and $Z _ {n} = n^{-1/2}\sum _ {i=1}^{n}Y _ {i}$ (justifying the reduction to $\mu = 0$), while $\vert Y _ {i}Y _ {j}Y _ {k}\vert \le \frac{1}{3}(\vert Y _ {i}\vert^{3} + \vert Y _ {j}\vert^{3} + \vert Y _ {k}\vert^{3}) \in L^{1}(ℙ)$. Partitioning all $n^{3}$ triples $(i, j, k) \in \lbrace1, \dots, n\rbrace^{3}$ and factoring expectations via mutual independence (Bass (2024, Theorem 21.10)) yields $n$ diagonal triples ($i = j = k$) with $𝔼[Y _ {i}^{3}] = \mu _ {3}$, ${3}n(n - 1)$ two-index triples (e.g., $i = j \ne k$) with $𝔼[Y _ {i}^{2}Y _ {k}] = 𝔼[Y _ {i}^{2}]𝔼[Y _ {k}] = 0$, and $n(n - 1)(n - 2)$ three-distinct-index triples with $𝔼[Y _ {i}]𝔼[Y _ {j}]𝔼[Y _ {k}] = 0$ ($n + 3n(n - 1) + n(n - 1)(n - 2) = n^{3}$), giving $𝔼[Z _ {n}^{3}] = n^{-3/2}(n\mu _ {3}) = \mu _ {3}/n^{1/2}$ (and standardized skewness $𝔼[Z _ {n}^{3}]/\sigma^{3} = (\mu _ {3}/\sigma^{3})/n^{1/2}$ when ${\sigma \gt 0}$).

**Note.** The triple sum and its surviving diagonal terms precede the result. Section 6.17 Higher Moments of Sample Mean. Source passage: Ch_06/Ch_06.md, lines 668-674; proof lines 653-666; manuscript p. 143.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L142-L218)

---

### Result (6.17 fourth moment of the normalized sample mean)

**Depends on:** Definition (6.17 normalized sample mean), Definition 6.1, Definition (2.24 cumulants)

**Regime.** i.i.d. observations centered at zero, using the fourth central moment.

**Delivers.** Exact fourth moment and its fourth-cumulant correction.

**Statement.**
Thus

$$
    𝔼\left[Z _ {n}^{4}\right]=\frac{\mu _ {4}}{n}+3 \sigma^{4}\left(\frac{n-1}{n}\right)=3 \sigma^{4}+\frac{\kappa _ {4}}{n} \qquad (6.3)
$$

where $\kappa _ {4}=\mu _ {4}-3 \sigma^{4}$ is the $4^{t h}$ cumulant of the distribution of $X$ (see Section 2.24 for the definition of the cumulants). Recall that the fourth central moment of $\mathrm{Z} \sim \mathrm{N}\left(0, \sigma^{2}\right)$ is $3 \sigma^{4}$. Thus the fourth moment of $Z _ {n}$ is close to that of the normal distribution, with a deviation depending on the fourth cumulant of $X$.

**Proof.**
The fourth moment of $Z _ {n}$ (again assuming $\mu=0$ ) is

$$
    𝔼\left[Z _ {n}^{4}\right]=\frac{1}{n^{2}} \sum _ {i=1}^{n} \sum _ {j=1}^{n} \sum _ {k=1}^{n} \sum _ {\ell=1}^{n} 𝔼\left[X _ {i} X _ {j} X _ {k} X _ {\ell}\right] .
$$

Note that

$$
    𝔼\left[X _ {i} X _ {j} X _ {k} X _ {\ell}\right]=\left\lbrace\begin{array}{cc}
    𝔼\left[X _ {i}^{4}\right]=\mu _ {4} & \text { if } i=j=k=\ell,(n \text { instances }) \cr
    𝔼\left[X _ {i}^{2}\right] 𝔼\left[X _ {k}^{2}\right]=\sigma^{4} & \text { if } i=j \neq k=\ell,(n(n-1) \text { instances }) \cr
    𝔼\left[X _ {i}^{2}\right] 𝔼\left[X _ {j}^{2}\right]=\sigma^{4} & \text { if } i=k \neq j=\ell,(n(n-1) \text { instances }) \cr
    𝔼\left[X _ {i}^{2}\right] 𝔼\left[X _ {j}^{2}\right]=\sigma^{4} & \text { if } i=\ell \neq j=k,(n(n-1) \text { instances }) \cr
    0 & \text { otherwise. }
    \end{array}\right.
$$

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and i.i.d. observations with sharp moment threshold $𝔼[X^{4}] \lt \infty$ (ensuring $\vert Y _ {i}Y _ {j}Y _ {k}Y _ {\ell}\vert \le \frac{1}{4}(\vert Y _ {i}\vert^{4} + \vert Y _ {j}\vert^{4} + \vert Y _ {k}\vert^{4} + \vert Y _ {\ell}\vert^{4}) \in L^{1}(ℙ)$ for $Y _ {i} = X _ {i} - \mu$). Partitioning all $n^{4}$ quadruples $(i, j, k, \ell) \in \lbrace1, \dots, n\rbrace^{4}$ by index-coincidence pattern and applying Bass (2024, Theorem 21.10) yields: $n$ all-equal quadruples ($i = j = k = \ell$) giving $\mu _ {4}$; ${3}n(n - 1)$ paired ${\lbrace2, 2\rbrace}$-quadruples ($i = j \ne k = \ell$, $i = k \ne j = \ell$, $i = \ell \ne j = k$) giving $𝔼[Y _ {a}^{2}]𝔼[Y _ {b}^{2}] = \sigma^{4}$; ${4}n(n - 1)$ ${\lbrace3, 1\rbrace}$-quadruples giving $𝔼[Y _ {a}^{3}]𝔼[Y _ {b}] = 0$; ${6}n(n - 1)(n - 2)$ ${\lbrace2, 1, 1\rbrace}$-quadruples giving $𝔼[Y _ {a}^{2}]𝔼[Y _ {b}]𝔼[Y _ {c}] = 0$; and $n(n - 1)(n - 2)(n - 3)$ all-distinct ${\lbrace1, 1, 1, 1\rbrace}$-quadruples giving ${0}$ (total $n + 7n(n - 1) + 6n(n - 1)(n - 2) + n(n - 1)(n - 2)(n - 3) = n^{4}$). Dividing $n\mu _ {4} + 3n(n - 1)\sigma^{4}$ by $n^{2}$ yields (6.3) with $\kappa _ {4} = \mu _ {4} - 3\sigma^{4}$ (`Result (2.24 cumulants and central moments)`).

**Note.** The four-index expansion separates the all-equal and the three paired-index configurations. Section 6.17 Higher Moments of Sample Mean. Source passage: Ch_06/Ch_06.md, lines 694-700; proof lines 676-692; manuscript p. 143.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L220-L413)

---

### Result (6.17 cumulants of the normalized sample mean)

**Depends on:** Definition (6.17 normalized sample mean), Definition 6.1, Definition (2.24 cumulant generating function), Definition (2.24 cumulants)

**Regime.** i.i.d. observations centered at zero, using the cumulant generating function and its rth derivative at zero.

**Delivers.** Scaling law for cumulants of the normalized sum.

**Statement.**
Rescaling, we find that the $r^{t h}$ cumulant of $Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right)$ is $\kappa _ {r} / n^{r / 2-1}$.

**Proof.**
For higher moments we can make similar direct yet tedious calculations. A simpler though less intuitive method calculates the moments of $Z _ {n}$ using the cumulant generating function $K(t)=\log (M(t))$ where $M(t)$ is the moment generating function of $X$ (see Section 2.24). Since the observations are independent, the cumulant generating function of $S _ {n}=\sum _ {i=1}^{n} X _ {i}$ is $\log \left(M(t)^{n}\right)=n K(t)$.
It follows that the $r^{t h}$ cumulant of $S _ {n}$ is $n K^{(r)}(0)=n \kappa _ {r}$ where $\kappa _ {r}=K^{(r)}(0)$ is the $r^{t h}$ cumulant of $X$.

**Note (addendum).** Mathematical completion: Two qualifications are essential: (1) *Order restriction* $r \ge 2$ *when* ${\mu \ne 0}$: By `Result (2.24 cumulants and central moments)`, $\kappa _ {1} = 𝔼[X] = \mu$, whereas $Z _ {n} = \sqrt{n}(\bar{X} _ {n} - \mu)$ is centered, so its first cumulant is always $\kappa _ {1}(Z _ {n}) = 𝔼[Z _ {n}] = 0$ (which disagrees with $\kappa _ {1}/n^{1/2-1} = \sqrt{n}\mu$ whenever ${\mu \ne 0}$). For general $\mu \in ℝ$, write $Z _ {n} = n^{-1/2}\sum _ {i=1}^{n}(X _ {i} - \mu)$; shifting by $-\mu$ subtracts $\mu t$ from the cumulant generating function, so $\kappa _ {1}(X - \mu) = 0$ while cumulants of every integer order $r \ge 2$ are shift-invariant ($\kappa _ {r}(X - \mu) = \kappa _ {r}$), yielding $\kappa _ {1}(Z _ {n}) = 0$ and $\kappa _ {r}(Z _ {n}) = \kappa _ {r}/n^{r/2-1}$ for all $r \ge 2$. (2) *Sharp moment condition* $𝔼\vert X\vert^{r} \lt \infty$ *without assuming an MGF*: The printed proof assumes $M(t) = 𝔼[e^{tX}] \lt \infty$ on an open interval around ${0}$, which fails for heavy-tailed laws with finite $r\text{th}$ moment (e.g., Student $t _ {\nu}$ with $\nu \gt r$, `Result (3.14 Student t moments)`). Assuming only $n \ge 1$ and $𝔼\vert X\vert^{r} \lt \infty$ ($r \ge 2$), Bass (2024, Proposition 21.43) (cf. Davidson (1994, Theorem 11.4) and Davidson (1994, Corollary 11.5)) implies that the centered characteristic function $\varphi(t) = 𝔼[e^{it(X - \mu)}]$ belongs to $C^{r}(ℝ)$ with $\varphi(0) = 1$, hence is nonzero on $(-\delta, \delta)$ for some ${\delta \gt 0}$; setting $\Psi(t) = \log\varphi(t) \in C^{r}((-\delta, \delta))$ defines $\kappa _ {m}(X - \mu) = (-i)^{m}\Psi^{(m)}(0)$ ($1 \le m \le r$), and mutual independence (Bass (2024, Proposition 21.38)) yields $\Psi _ {Z _ {n}}(t) = n\Psi(n^{-1/2}t)$ on $(-\sqrt{n}\delta, \sqrt{n}\delta)$; differentiating $m$ times at $t = 0$ proves $\kappa _ {m}(Z _ {n}) = \kappa _ {m}/n^{m/2-1}$ for $2 \le m \le r$.

**Note.** The preceding sentences factor the moment generating function of the independent sum and differentiate its logarithm. The central-moment calculation in this section uses centered observations. Section 2.24 supplies the definition of the cumulants. Section 6.17 Higher Moments of Sample Mean. Source passage: Ch_06/Ch_06.md, lines 704-704; proof lines 702-703; manuscript p. 143.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L468-L538). Also: [`result_6_17_cumulants_normalized_sample_mean_memLp`](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1495-L1582)

---

### Result (6.17 third through sixth moments)

**Depends on:** Definition (6.17 normalized sample mean), Result (6.17 cumulants of the normalized sample mean), Result (2.24 cumulants and central moments)

**Regime.** i.i.d. centered observations, using cumulants through the indicated order.

**Delivers.** Finite-sample formulas for the third through sixth moments.

**Statement.**

$$
    𝔼\left[Z _ {n}^{3}\right]=\kappa _ {3} / n^{1 / 2} \qquad (6.4)
$$

$$
    \begin{aligned}
    & 𝔼\left[Z _ {n}^{4}\right]=\kappa _ {4} / n+3 \kappa _ {2}^{2} \cr
    & 𝔼\left[Z _ {n}^{5}\right]=\kappa _ {5} / n^{3 / 2}-10 \kappa _ {3} \kappa _ {2} / n^{1 / 2}
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝔼\left[Z _ {n}^{6}\right]=\kappa _ {6} / n^{2}+\left(15 \kappa _ {4} \kappa _ {2}+10 \kappa _ {3}^{2}\right) / n+15 \kappa _ {2}^{3} . \qquad (6.5)
    \end{aligned}
$$

Since $\kappa _ {2}=\sigma^{2}$ and $\mu _ {3}=\kappa _ {3}$, the first two expressions are identical to (6.2) and (6.3). The last two give the exact fifth and sixth moments of $Z _ {n}$, expressed in terms of the cumulants of $X$ and the sample size $n$.

**Referenced equations:**

$$
    𝔼\left[Z _ {n}^{3}\right]=\frac{\mu _ {3}}{n^{1 / 2}} . \qquad (6.2)
$$

$$
    𝔼\left[Z _ {n}^{4}\right]=\frac{\mu _ {4}}{n}+3 \sigma^{4}\left(\frac{n-1}{n}\right)=3 \sigma^{4}+\frac{\kappa _ {4}}{n} \qquad (6.3)
$$

**Proof.**
Rescaling, we find that the $r^{t h}$ cumulant of $Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right)$ is $\kappa _ {r} / n^{r / 2-1}$.
Using the relations between central moments and cumulants described in Section 2.24, we deduce that the $3^{r d}$ through $6^{t h}$ moments of $Z _ {n}$ are

$$
    𝔼\left[Z _ {n}^{3}\right]=\kappa _ {3} / n^{1 / 2} \qquad (6.4)
$$

$$
    \begin{aligned}
    & 𝔼\left[Z _ {n}^{4}\right]=\kappa _ {4} / n+3 \kappa _ {2}^{2} \cr
    & 𝔼\left[Z _ {n}^{5}\right]=\kappa _ {5} / n^{3 / 2}-10 \kappa _ {3} \kappa _ {2} / n^{1 / 2}
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝔼\left[Z _ {n}^{6}\right]=\kappa _ {6} / n^{2}+\left(15 \kappa _ {4} \kappa _ {2}+10 \kappa _ {3}^{2}\right) / n+15 \kappa _ {2}^{3} . \qquad (6.5)
    \end{aligned}
$$

**Note (printed slip).** The fifth-moment line prints κ₅/n^(3/2) − 10κ₃κ₂/n^(1/2); read κ₅/n^(3/2) + 10κ₃κ₂/n^(1/2), because the fifth central moment is κ₅ + 10κ₃κ₂ (Section 2.24).

**Note (addendum).** Mathematical completion: For $n \ge 1$ and i.i.d. observations (with arbitrary finite mean $\mu$), the characteristic-function derivation in `Result (6.17 cumulants of the normalized sample mean)` (via Bass (2024, Proposition 21.43)) shows that no MGF assumption is needed, establishing the exact sharp moment thresholds: (6.4) holds under $𝔼\vert X\vert^{3} \lt \infty$, the fourth-moment formula holds under $𝔼[X^{4}] \lt \infty$, the fifth-moment formula holds under $𝔼\vert X\vert^{5} \lt \infty$, and (6.5) holds under $𝔼[X^{6}] \lt \infty$. Explicitly, setting $\tilde{\kappa} _ {1} = \kappa _ {1}(Z _ {n}) = 0$ and $\tilde{\kappa} _ {m} = \kappa _ {m}(Z _ {n}) = \kappa _ {m}/n^{m/2-1}$ ($m \ge 2$) in `Result (2.24 cumulants and central moments)` gives $𝔼[Z _ {n}^{3}] = \tilde{\kappa} _ {3} = \kappa _ {3}/n^{1/2}$, $𝔼[Z _ {n}^{4}] = \tilde{\kappa} _ {4} + 3\tilde{\kappa} _ {2}^{2} = \kappa _ {4}/n + 3\kappa _ {2}^{2}$, $𝔼[Z _ {n}^{5}] = \tilde{\kappa} _ {5} + 10\tilde{\kappa} _ {3}\tilde{\kappa} _ {2} = \kappa _ {5}/n^{3/2} + 10\kappa _ {3}\kappa _ {2}/n^{1/2}$ (with the corrected plus sign noted in the printed slip), and $𝔼[Z _ {n}^{6}] = \tilde{\kappa} _ {6} + 15\tilde{\kappa} _ {4}\tilde{\kappa} _ {2} + 10\tilde{\kappa} _ {3}^{2} + 15\tilde{\kappa} _ {2}^{3} = \kappa _ {6}/n^{2} + (15\kappa _ {4}\kappa _ {2} + 10\kappa _ {3}^{2})/n + 15\kappa _ {2}^{3}$ (which underpin the Edgeworth expansions in Section 9.7 and bootstrap refinements in `hansen_2022_econometrics :: Result (10.20 bootstrap quantile accuracy)`).

**Note.** The argument starts with the rescaling formula from the immediately preceding cumulant result, then applies the moment–cumulant relations through the four displayed expressions. Section 6.17 Higher Moments of Sample Mean. Source passage: Ch_06/Ch_06.md, lines 707-724; proof lines 704-722; manuscript p. 143.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L540-L633). Also: [`result_6_17_third_through_sixth_moments_memLp`](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1584-L1668), [`result_6_17_third_through_sixth_moments_fifth_memLp`](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1670-L1725)

---

### Result (6.17 odd and even higher moments)

**Depends on:** Result (6.17 cumulants of the normalized sample mean), Definition (6.17 normalized sample mean)

**Regime.** i.i.d. centered observations, using cumulants up to the moment order r.

**Delivers.** Powers of the sample size in the odd and even central moments.

**Statement.**
This technique can be used to calculate any non-negative integer moment of $Z _ {n}$.
For odd $r$ the moments take the form

$$
    𝔼\left[Z _ {n}^{r}\right]=\sum _ {j=0}^{(r-3) / 2} a _ {r j} n^{-1 / 2-j}
$$

and for even $r$

$$
    𝔼\left[Z _ {n}^{r}\right]=(r-1)!!\sigma^{2 r}+\sum _ {j=1}^{(r-2) / 2} b _ {r j} n^{-j}
$$

where $a _ {r j}$ and $b _ {r j}$ are the sum of constants multiplied by the products of cumulants whose indices sum to $r$. These are the exact (finite sample) moments of $Z _ {n}$. The centered moments of $\bar{X} _ {n}$ are found by rescaling.

**Proof.** Not proved in source.

**Note (printed slip).** The formula for even r prints its leading term as (r − 1)!!σ^(2r); read (r − 1)!!σ^r, which gives 3σ⁴ for r = 4 as in equation (6.3) and 15σ⁶ for r = 6 as in equation (6.5).

**Note (addendum).** Mathematical completion (omitted proof of `Result (6.17 odd and even higher moments)`): Assume $n \ge 1$, integer $r \ge 1$, and i.i.d. observations with sharp moment threshold $𝔼\vert X\vert^{r} \lt \infty$ (treating empty sums as ${0}$, so $r = 1$ gives $𝔼[Z _ {n}] = 0$ and $r = 2$ gives $𝔼[Z _ {n}^{2}] = 1!!\sigma^{2} = \sigma^{2}$). By `Result (6.17 cumulants of the normalized sample mean)` and Bass (2024, Proposition 21.43) (cf. Davidson (1994, Corollary 11.5)), $Z _ {n}$ has cumulants $\tilde{\kappa} _ {1} = 0$ and $\tilde{\kappa} _ {m} = \kappa _ {m}/n^{m/2-1}$ for $2 \le m \le r$, with $C^{r}$ Taylor expansion $\sum _ {m=0}^{r}𝔼[Z _ {n}^{m}]\frac{(it)^{m}}{m!} = \exp(\sum _ {\ell=2}^{r}\tilde{\kappa} _ {\ell}\frac{(it)^{\ell}}{\ell!}) + o(\vert t\vert^{r})$ as $t \to 0$. Expanding the exponential via Faà di Bruno's formula (complete exponential Bell polynomials) expresses $𝔼[Z _ {n}^{r}]$ as a sum over the set $\Pi _ {\ge 2}(r)$ of all partitions $\pi$ of $\lbrace1, \dots, r\rbrace$ into blocks $B$ of size $\vert B\vert \ge 2$ (partitions containing singletons vanish because $\tilde{\kappa} _ {1} = 0$): $𝔼[Z _ {n}^{r}] = \sum _ {\pi \in \Pi _ {\ge 2}(r)}\prod _ {B \in \pi}\tilde{\kappa} _ {\vert B\vert} = \sum _ {\pi \in \Pi _ {\ge 2}(r)}\prod _ {B \in \pi}(\kappa _ {\vert B\vert}n^{1-\vert B\vert/2}) = \sum _ {\pi \in \Pi _ {\ge 2}(r)}n^{\vert\pi\vert-r/2}\prod _ {B \in \pi}\kappa _ {\vert B\vert}$, since $\sum _ {B \in \pi}\vert B\vert = r$. Every $\pi \in \Pi _ {\ge 2}(r)$ with $m = \vert\pi\vert$ blocks satisfies $2m \le \sum _ {B \in \pi}\vert B\vert = r$ (and $m \ge 1$ for $r \ge 2$). If $r \ge 3$ is odd, $2m \le r$ forces $1 \le m \le (r - 1)/2$; indexing by $j = (r - 1)/2 - m \in \lbrace0, \dots, (r - 3)/2\rbrace$ gives $m - r/2 = -1/2 - j$, proving $𝔼[Z _ {n}^{r}] = \sum _ {j=0}^{(r-3)/2}a _ {rj}n^{-1/2-j}$ with $a _ {rj} = \sum _ {\pi \in \Pi _ {\ge 2}(r),\thinspace \vert\pi\vert=(r-1)/2-j}\prod _ {B \in \pi}\kappa _ {\vert B\vert}$. If $r \ge 2$ is even, $1 \le m \le r/2$; at the maximal block count $m = r/2$, ${2}m = r$ forces every block of $\pi$ to be a pair ($\vert B\vert = 2$), and since $\lbrace1, \dots, r\rbrace$ has exactly $\frac{r!}{2^{r/2}(r/2)!} = (r - 1)!!$ pair partitions (`Result (A.3 double factorial identities)`) each contributing $n^{0}\kappa _ {2}^{r/2} = \sigma^{r}$, the $m = r/2$ term equals $(r - 1)!!\sigma^{r}$ (matching the corrected printed slip and the Gaussian even moment in Theorem 5.6), while indexing $1 \le m \le r/2 - 1$ by $j = r/2 - m \in \lbrace1, \dots, (r - 2)/2\rbrace$ gives $m - r/2 = -j$ and $\sum _ {j=1}^{(r-2)/2}b _ {rj}n^{-j}$ with $b _ {rj} = \sum _ {\pi \in \Pi _ {\ge 2}(r),\thinspace \vert\pi\vert=r/2-j}\prod _ {B \in \pi}\kappa _ {\vert B\vert}$. Finally, $\bar{X} _ {n} - \mu = n^{-1/2}Z _ {n}$ yields $𝔼[(\bar{X} _ {n} - \mu)^{r}] = n^{-r/2}𝔼[Z _ {n}^{r}]$.

**Note.** The coefficients are described in terms of products of the cumulants introduced in Section 2.24. Section 6.17 Higher Moments of Sample Mean. Source passage: Ch_06/Ch_06.md, lines 726-739; manuscript p. 144.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L892-L1116)

---

### Definition (6.18 normal sampling model)

**Depends on:** Definition 6.2

**Statement.**
Let $\left\lbrace X _ {1}, X _ {2}, \ldots, X _ {n}\right\rbrace$ be a random sample from $\mathrm{N}\left(\mu, \sigma^{2}\right)$. This is called the **normal sampling model**.

**Note (addendum).** Mathematical completion: Assumes $n \ge 1$, $\mu \in ℝ$, and $\sigma^{2} \gt 0$ for a non-degenerate normal density (`Definition (3.12 normal distribution)`, Theorem 5.2; companion `hansen_2022_econometrics :: Definition (5.2 univariate normal distribution)` and `hansen_2022_econometrics :: Definition (5.5 normal regression model)`); specifically, ${\sigma \gt 0}$ and $n \ge 2$ are required in Sections 6.20-6.21 whenever dividing by $\sigma$ or forming $s^{2}$ and $t _ {n-1}$.

**Note.** Section 6.18 Normal Sampling Model. Source passage: Ch_06/Ch_06.md, lines 745-745; manuscript p. 144.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 6.11

**Depends on:** Definition (6.18 normal sampling model), Definition 6.7, Theorem 6.1, Theorem 6.3, Definition (6.9 population mean and variance), Theorem 5.15

**Regime.** i.i.d. univariate normal observations.

**Delivers.** Exact normal distribution of the sample mean.

**Statement.**
**Theorem 6.11** If $X _ {i}$ are i.i.d. $\mathrm{N}\left(\mu, \sigma^{2}\right)$ then $\bar{X} _ {n} \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2} / n\right)$.

**Proof.**
Consider the sample mean $\bar{X} _ {n}$. It is a linear function of the observations. Theorem 5.15 showed that linear functions of multivariate normal random vectors are normally distributed. Thus $\bar{X} _ {n}$ is normally distributed. We already know that the sample mean $\bar{X} _ {n}$ has expectation $\mu$ and variance $\sigma^{2} / n$.
We conclude that $\bar{X} _ {n}$ is distributed as $\mathrm{N}\left(\mu, \sigma^{2} / n\right)$.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and $\sigma^{2} \gt 0$ (also valid under the degenerate MGF convention $\mathrm{N}(\mu, 0) = \delta _ {\mu}$). To bridge from mutually independent univariate normal variables $X _ {1}, \dots, X _ {n} \sim \mathrm{N}(\mu, \sigma^{2})$ to Theorem 5.15, note that for $X = (X _ {1}, \dots, X _ {n})^{\prime} \in ℝ^{n}$ and any $t \in ℝ^{n}$, mutual independence factors the joint MGF (`Theorem 4.6` iterated over the independent scalars $t _ {i}X _ {i}$, with `Theorem 5.3` for each factor and `Theorem 5.14` identifying the product; cf. Bass (2024, Proposition 21.41) and Bass (2024, Proposition 21.45)) as $𝔼[\exp(t^{\prime}X)] = \prod _ {i=1}^{n}𝔼[\exp(t _ {i}X _ {i})] = \prod _ {i=1}^{n}\exp(\mu t _ {i} + \frac{1}{2}\sigma^{2}t _ {i}^{2}) = \exp(t^{\prime}(\mu 𝟏 _ {n}) + \frac{1}{2}t^{\prime}(\sigma^{2}𝑰 _ {n})t)$, establishing joint multivariate normality $X \sim \mathrm{N}(\mu 𝟏 _ {n}, \sigma^{2}𝑰 _ {n})$. Applying Theorem 5.15 with $𝒂 = 0$ and $𝑩 = \frac{1}{n}𝟏 _ {n}^{\prime}$ then gives $\bar{X} _ {n} = 𝑩X \sim \mathrm{N}(\mu, \sigma^{2}/n)$ (the intercept-only $k = 1$ case of `hansen_2022_econometrics :: Theorem 5.2` and `hansen_2022_econometrics :: Theorem 5.4`).

**Note.** The preceding paragraph applies normality of a linear function and identifies its mean and variance. Section 6.18 Normal Sampling Model. Source passage: Ch_06/Ch_06.md, lines 750-750; proof lines 747-748; manuscript p. 144.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1120-L1149)

---

### Definition (6.19 residuals)

**Depends on:** Definition 6.7

**Statement.**
Define the **residuals** $\widehat{e} _ {i}=X _ {i}-\bar{X} _ {n}$. These are the observations centered at their mean.

**Note (addendum).** Mathematical completion: For $n \ge 1$ and $X = (X _ {1}, \dots, X _ {n})^{\prime} \in ℝ^{n}$, the residual vector $\widehat{e} = (\widehat{e} _ {1}, \dots, \widehat{e} _ {n})^{\prime}$ equals the orthogonal projection $\widehat{e} = 𝑴X$, where $𝑴 = 𝑰 _ {n} - \frac{1}{n}𝟏 _ {n}𝟏 _ {n}^{\prime}$ is symmetric and idempotent ($𝑴^{\prime} = 𝑴$, $𝑴^{2} = 𝑴$) with $𝑴𝟏 _ {n} = 𝟎$ and $\mathop{\mathrm{rank}}\nolimits(𝑴) = \mathop{\mathrm{tr}}\nolimits(𝑴) = n - 1$, so $\sum _ {i=1}^{n}\widehat{e} _ {i} = 0$ holds deterministically on every sample (the intercept-only $𝑿 = 𝟏 _ {n}$ special case of `hansen_2022_econometrics :: Definition (3.8 fitted value and residual)` and `hansen_2022_econometrics :: Result (3.8 residual orthogonality and zero mean)`).

**Note.** Section 6.19 Normal Residuals. Source passage: Ch_06/Ch_06.md, lines 756-756; manuscript p. 144.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (6.19 independence of residuals and sample mean)

**Depends on:** Definition (6.18 normal sampling model), Definition (6.19 residuals), Theorem 6.1, Theorem 6.3

**Regime.** i.i.d. normal observations.

**Delivers.** Independence of the sample mean and functions of the residual vector.

**Statement.**
Since $\widehat{e} _ {i}$ and $\bar{X} _ {n}$ are jointly normal this means they are independent.
This means that any function of the residuals (including the variance estimator) is independent of $\bar{X} _ {n}$.

**Proof.**
Since the residuals are a linear function of the normal vector $X=\left(X _ {1}, X _ {2}, \ldots, X _ {n}\right)^{\prime}$, they are also normally distributed. They are mean zero since

$$
    𝔼\left[\widehat{e} _ {i}\right]=𝔼\left[X _ {i}\right]-𝔼\left[\bar{X} _ {n}\right]=\mu-\mu=0 .
$$

Their covariance with $\bar{X} _ {n}$ is zero, since

$$
    \begin{aligned}
    \mathop{\mathrm{cov}}\nolimits\left(\widehat{e} _ {i}, \bar{X} _ {n}\right) & =𝔼\left[\widehat{e} _ {i}\left(\bar{X} _ {n}-\mu\right)\right] \cr
    & =𝔼\left[\left(X _ {i}-\mu\right)\left(\bar{X} _ {n}-\mu\right)\right]-𝔼\left[\left(\bar{X} _ {n}-\mu\right)^{2}\right] \cr
    & =\frac{\sigma^{2}}{n}-\frac{\sigma^{2}}{n}=0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Two subtle gaps in the printed proof must be filled to deduce that *joint* functions of the entire residual vector $\widehat{e} = (\widehat{e} _ {1}, \dots, \widehat{e} _ {n})^{\prime}$ (such as $s^{2} = \frac{1}{n - 1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2}$) are independent of $\bar{X} _ {n}$ (companion `hansen_2022_econometrics :: Theorem 5.6`): (1) *Vector joint normality vs. coordinatewise independence, and singular covariance*: Pairwise independence of each scalar $\widehat{e} _ {i}$ with $\bar{X} _ {n}$ does not by itself imply independence of the vector $\widehat{e}$ from $\bar{X} _ {n}$, and Theorem 5.13's joint-density proof cannot be applied directly to $(\widehat{e}^{\prime}, \bar{X} _ {n})^{\prime}$ because $\sum _ {i=1}^{n}\widehat{e} _ {i} = 0$ makes $\Sigma _ {\widehat{e}} = \sigma^{2}𝑴$ singular ($\mathop{\mathrm{rank}}\nolimits(𝑴) = n - 1$). Instead, since $X = (X _ {1}, \dots, X _ {n})^{\prime} \sim \mathrm{N}(\mu 𝟏 _ {n}, \sigma^{2}𝑰 _ {n})$ ($n \ge 1$, $\sigma^{2} \ge 0$) and $(\widehat{e}^{\prime}, \bar{X} _ {n})^{\prime}$ is the linear image of $X$ under $[𝑴;\thinspace \frac{1}{n}𝟏 _ {n}^{\prime}]$ with cross-covariance $\sigma^{2}𝑴(\frac{1}{n}𝟏 _ {n}) = 𝟎$, for every $s \in ℝ^{n}$ and $t \in ℝ$ the joint MGF factors as $𝔼[\exp(s^{\prime}\widehat{e} + t\bar{X} _ {n})] = 𝔼[\exp((𝑴s + \frac{t}{n}𝟏 _ {n})^{\prime}X)] = \exp(t\mu + \frac{1}{2}\sigma^{2}s^{\prime}𝑴s + \frac{1}{2}\frac{\sigma^{2}}{n}t^{2}) = 𝔼[\exp(s^{\prime}\widehat{e})]\thinspace 𝔼[\exp(t\bar{X} _ {n})]$ because $(𝑴s)^{\prime}𝟏 _ {n} = 0$, proving $\widehat{e} \perp \bar{X} _ {n}$ (equivalently, for $n \ge 2$ and $\sigma^{2} \gt 0$, by the spectral theorem of Horn and Johnson (2012, Theorem 4.1.5) and Gupta and Nagar (1999, Theorem 3.3.6), an orthogonal Helmert matrix $𝑯 = [n^{-1/2}𝟏 _ {n},\thinspace 𝑯 _ {2}^{\prime}]^{\prime}$ with $𝑯 _ {2}𝟏 _ {n} = 𝟎$ and $𝑯 _ {2}𝑯 _ {2}^{\prime} = 𝑰 _ {n-1}$ maps $X$ to independent components $\sqrt{n}\bar{X} _ {n}$ and $W _ {2} = 𝑯 _ {2}X$ by Theorem 5.13, with $\widehat{e} = 𝑯 _ {2}^{\prime}W _ {2}$). (2) *Measurability and Gaussian characterization*: Any Borel-measurable function $h : ℝ^{n} \to ℝ^{k}$ of $\widehat{e}$ is $\sigma(\widehat{e})$-measurable and hence independent of $\bar{X} _ {n}$ (Bass (2024, Definition (independent sigma-fields))); conversely, by Lukacs (1942), among all i.i.d. laws with $n \ge 2$ and $0 \lt \sigma^{2} \lt \infty$, independence $\bar{X} _ {n} \perp s^{2}$ holds *only* for the normal distribution.

**Note.** The section establishes joint normality and calculates the covariance of each residual with the mean. Section 6.19 Normal Residuals. Source passage: Ch_06/Ch_06.md, lines 773-774; proof lines 757-771; manuscript p. 144.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (5) Lukacs, Eugene (1942): “A characterization of the normal distribution,” *The Annals of Mathematical Statistics*, 13, 91-93. · [DOI 10.1214/aoms/1177731647](https://doi.org/10.1214/aoms/1177731647)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1151-L1202)

---

### Theorem 6.12

**Depends on:** Definition (6.18 normal sampling model), Theorem 6.11, Result (6.19 independence of residuals and sample mean), Definition (6.7 plug-in variance and standard deviation), Definition (6.13 bias-corrected variance estimator), Result (6.13 decomposition of the sample variance), Theorem 4.6, Theorem 3.2

**Regime.** i.i.d. univariate normal observations.

**Delivers.** Exact normal and chi-square laws for the sample mean and scaled sample variance, with independence.

**Statement.**
**Theorem 6.12** If $X _ {i}$ are i.i.d. $\mathrm{N}\left(\mu, \sigma^{2}\right)$ then

1. $\bar{X} _ {n} \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2} / n\right)$.
2. $\frac{n \widehat{\sigma}^{2}}{\sigma^{2}}=\frac{(n-1) s^{2}}{\sigma^{2}} \sim \chi _ {n-1}^{2}$.
3. The above two statistics are independent.

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\sigma}^{2} & =\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2}-\left(\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)\right)^{2} \cr
    & =\widetilde{\sigma}^{2}-\left(\bar{X} _ {n}-\mu\right)^{2}
    \end{aligned}
    \qquad (6.1)
$$

**Proof.**
Recall the variance estimator $s^{2}=(n-1)^{-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2}$. We can write it (6.1) as

$$
    s^{2}=(n-1)^{-1} \sum _ {i-1}^{n}\left(X _ {i}-\mu\right)^{2}-\left(\bar{X} _ {n}-\mu\right)^{2} .
$$

Let $Z _ {i}=\left(X _ {i}-\mu\right) / \sigma$. Then

$$
    Q=\frac{(n-1) s^{2}}{\sigma^{2}}=\sum _ {i-1}^{n} Z _ {i}^{2}-n \bar{Z} _ {n}^{2}=Q _ {n}-Q _ {1},
$$

say, or $Q _ {n}=Q+Q _ {1}$. Since $Z _ {i}$ are i.i.d. $\mathrm{N}(0,1)$ then the sum of their squares $Q _ {n}$ is distributed $\chi _ {n}^{2}$, the chi-square distribution with $n$ degrees of freedom. Since $\sqrt{n} \bar{Z} _ {n} \sim \mathrm{\nobreakspace N}(0,1)$ then $n \bar{Z} _ {n}^{2} \sim \chi _ {1}^{2}$. The random variables $Q$ and $Q _ {1}$ are independent because $Q$ is a function only of the normal residuals while $Q _ {1}$ is a function only of $\bar{X} _ {n}$ and the two are independent.

We compute the MGF of $Q _ {n}=Q+Q _ {1}$ using Theorem 4.6 given the independence of $Q$ and $Q _ {1}$ to find

$$
    𝔼\left[\exp \left(t Q _ {n}\right)\right]=𝔼[\exp (t Q)] 𝔼\left[\exp \left(t Q _ {1}\right)\right] .
$$

This implies

$$
    𝔼[\exp (t Q)]=\frac{𝔼\left[\exp \left(t Q _ {n}\right)\right]}{𝔼\left[\exp \left(t Q _ {1}\right)\right]}=\frac{(1-2 t)^{-n / 2}}{(1-2 t)^{-1 / 2}}=(1-2 t)^{-(n-1) / 2} .
$$

The second equality uses the expression for the chi-square MGF from Theorem 3.2. The final term is the MGF of $\chi _ {n-1}^{2}$. This establishes that $Q$ is distributed as $\chi _ {n-1}^{2}$. Recall that $Q$ is independent of $\bar{X} _ {n}$ since $Q$ is a function only of the normal residuals.

**Note (printed slip).** In the derivation, the sums in the displays for s² and for Q are printed with the lower limit i−1; read i = 1.

**Note (printed slip).** The first display of the derivation prints s² = (n − 1)⁻¹ Σ (Xᵢ − μ)² − (X̄ₙ − μ)²; the last term needs the factor n/(n − 1), which is what equation (6.1) gives after multiplication by n/(n − 1) and what the next display, with n Z̄ₙ², uses.

**Note (addendum).** Mathematical completion: Omitted hypotheses: requires $n \ge 2$ and $\sigma^{2} \gt 0$ (at $n = 1$, $s^{2} = 0/0$ is undefined, $n\widehat{\sigma}^{2}/\sigma^{2} = 0$ identically, and $\chi _ {0}^{2}$ has zero degrees of freedom; when $\sigma^{2} = 0$, dividing by $\sigma^{2}$ is undefined; companion `hansen_2022_econometrics :: Theorem 5.7` at $k = 1$). In the MGF proof of part 2, note first that $Q _ {n} = \sum _ {i=1}^{n}Z _ {i}^{2} \sim \chi _ {n}^{2}$ and $Q _ {1} = (\sqrt{n}\bar{Z} _ {n})^{2} \sim \chi _ {1}^{2}$ follow from Theorem 5.18, and second that the chi-square MGF formula $(1 - 2t)^{-r/2}$ of Theorem 3.2 is finite only on $t \in (-\infty, \frac{1}{2})$ (for $t \ge \frac{1}{2}$ both numerator and denominator equal $+\infty$, making $\infty/\infty$ indeterminate). Restricting to $t \in (-\infty, \frac{1}{2})$, $0 \lt 𝔼[\exp(tQ _ {1})] = (1 - 2t)^{-1/2} \lt \infty$ and $𝔼[\exp(tQ _ {n})] = (1 - 2t)^{-n/2} \lt \infty$; since $Q \ge 0$ and $Q _ {1} \ge 0$ are independent by `Result (6.19 independence of residuals and sample mean)`, Theorem 4.6 shows $𝔼[\exp(tQ)]$ is finite on $(-\infty, \frac{1}{2})$ and equals $(1 - 2t)^{-(n-1)/2}$ on the open neighborhood $(-\frac{1}{2}, \frac{1}{2})$ of ${0}$, uniquely identifying $Q \sim \chi _ {n-1}^{2}$ by `Result (2.23 MGF characterizes the distribution)`. (Alternatively, without MGFs, choosing an $(n - 1) \times n$ Helmert block $𝑯 _ {2}$ with $𝑯 _ {2}𝟏 _ {n} = 𝟎$ and $𝑯 _ {2}𝑯 _ {2}^{\prime} = 𝑰 _ {n-1}$ via Horn and Johnson (2012, Theorem 4.1.5) and Gupta and Nagar (1999, Theorem 3.3.6) gives $U _ {(2)} = 𝑯 _ {2}Z \sim \mathrm{N}(𝟎, 𝑰 _ {n-1})$ independent of $\bar{Z} _ {n}$, and $Q = Z^{\prime}(𝑰 _ {n} - \frac{1}{n}𝟏 _ {n}𝟏 _ {n}^{\prime})Z = Z^{\prime}𝑯 _ {2}^{\prime}𝑯 _ {2}Z = U _ {(2)}^{\prime}U _ {(2)} \sim \chi _ {n-1}^{2}$ directly by Theorem 5.18.)

**Note.** The section decomposes the sum of squared standardized observations and identifies the residual sum’s law by its moment generating function. The decomposition in (6.1) is referred to Exercise 6.8, which is UNVERIFIED as a posed exercise. Section 6.20 Normal Variance Estimation. Source passage: Ch_06/Ch_06.md, lines 808-812; proof lines 778-804; manuscript p. 145.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1204-L1370)

---

### Definition (6.21 studentized ratio)

**Depends on:** Definition 6.7, Definition (6.13 bias-corrected variance estimator), Definition (6.9 population mean and variance)

**Statement.**
An important statistic is the **studentized ratio** or $t$ ratio

$$
    T=\frac{\sqrt{n}\left(\bar{X} _ {n}-\mu\right)}{s} .
$$

Sometime authors describe this as a **t-statistic**. Others use the term **z-statistic**.

**Note (addendum).** Mathematical completion: Well-definedness of $T = \sqrt{n}(\bar{X} _ {n} - \mu)/s$ requires $n \ge 2$ (so $s = \sqrt{s^{2}}$ is defined) and $s \gt 0$ (not all $X _ {i}$ equal; companion `hansen_2022_econometrics :: Definition (5.9 t-ratio)` and `hansen_2022_econometrics :: Definition (5.9 studentization)`). When $n \ge 2$ and $F$ is continuous, $ℙ(s = 0) = ℙ(X _ {1} = \dots = X _ {n}) = 0$ so $T$ is well-defined almost surely; for discrete distributions (e.g., $\mathrm{Bernoulli}(p)$ with $p \in (0, 1)$, where $ℙ(s = 0) = p^{n} + (1 - p)^{n} \gt 0$), $s = 0$ occurs with positive probability in every finite sample.

**Note.** Section 6.21 Studentized Ratio. Source passage: Ch_06/Ch_06.md, lines 818-824; manuscript p. 145.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 6.13

**Depends on:** Definition (6.21 studentized ratio), Theorem 6.12

**Regime.** i.i.d. univariate normal observations.

**Delivers.** Exact Student t distribution with n−1 degrees of freedom.

**Statement.**
**Theorem 6.13** If $X _ {i}$ are i.i.d. $\mathrm{N}\left(\mu, \sigma^{2}\right)$ then

$$
    T=\frac{\sqrt{n}\left(\bar{X} _ {n}-\mu\right)}{s} \sim t _ {n-1}
$$

a student $t$ distribution with $n-1$ degrees of freedom.

**Proof.**
We can write it as

$$
    \frac{\sqrt{n}\left(\bar{X} _ {n}-\mu\right) / \sigma}{\sqrt{s^{2} / \sigma^{2}}} .
$$

From Theorem 6.12, $\sqrt{n}\left(\bar{X} _ {n}-\mu\right) / \sigma \sim \mathrm{N}(0,1)$ and $s^{2} / \sigma^{2} \sim \chi _ {n-1}^{2} /(n-1)$, and the two are independent. Therefore $T$ has the distribution

$$
    T \sim \frac{\mathrm{\nobreakspace N}(0,1)}{\sqrt{\chi _ {n-1}^{2} /(n-1)}} \sim t _ {n-1}
$$

a student $t$ distribution with $n-1$ degrees of freedom.

**Note (addendum).** Mathematical completion: Omitted hypotheses: requires $n \ge 2$ and $\sigma^{2} \gt 0$ (${\sigma \gt 0}$; Gosset (1908), companion `hansen_2022_econometrics :: Theorem 5.8` and `hansen_2022_econometrics :: Theorem 5.3` item 7 at $k = 1$). Under these conditions, Theorem 6.12 gives $Z := \sqrt{n}(\bar{X} _ {n} - \mu)/\sigma \sim \mathrm{N}(0, 1)$ and $Q := (n - 1)s^{2}/\sigma^{2} \sim \chi _ {n-1}^{2}$ independent; since $n - 1 \ge 1$, $\chi _ {n-1}^{2}$ is absolutely continuous on $(0, \infty)$ (`Definition (3.16 chi-square distribution)`), so $ℙ(Q \gt 0) = ℙ(s \gt 0) = 1$, making the scale-cancelling algebraic identity $T = Z / \sqrt{Q/(n - 1)}$ valid almost surely, and Theorem 5.20 with $r = n - 1 \ge 1$ yields $T \sim t _ {n-1}$ (establishing that $T$ is an exact location-and-scale pivotal quantity in the sense of `hansen_2022_econometrics :: Definition (5.9 pivotal distribution)`).

**Note.** The preceding passage writes the statistic as a standard normal divided by the square root of an independent scaled chi-square variable. Theorem 6.12 uses the variance identity associated with Exercise 6.8, which is UNVERIFIED as a posed exercise. Section 6.21 Studentized Ratio. Source passage: Ch_06/Ch_06.md, lines 840-846; proof lines 826-838; manuscript p. 146.

**Note (references).** (1) Gosset, William S. (a.k.a. “Student”) (1908): “The probable error of a mean,” *Biometrika*, 6, 1-25. · [DOI 10.2307/2331554](https://doi.org/10.2307/2331554) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1372-L1435)

---

### Definition (6.22 multivariate normal sampling model)

**Depends on:** Definition 6.2

**Statement.**
Let $\left\lbrace X _ {1}, X _ {2}, \ldots, X _ {n}\right\rbrace$ be a random sample from $\mathrm{N}(\mu, \Sigma) \in ℝ^{m}$. This is called the **multivariate normal sampling model**.

**Note (addendum).** Mathematical completion: Assumes $n \ge 1$, $m \ge 1$, $\mu \in ℝ^{m}$, and symmetric positive semidefinite $\Sigma \in ℝ^{m \times m}$ (${\Sigma \gt 0}$ when a Lebesgue density on $ℝ^{m}$ is required as in Definition 5.5 and Theorem 5.11). Stacking the transposed observations as rows of $𝑿 _ {\mathrm{mat}} = [X _ {1}, \dots, X _ {n}]^{\prime} \in ℝ^{n \times m}$ places $𝑿 _ {\mathrm{mat}}$ in the matrix normal model $\mathrm{N} _ {n,m}(𝟏 _ {n}\mu^{\prime}, 𝑰 _ {n} \otimes \Sigma)$ (Gupta and Nagar (1999, Definition 2.2.1) when ${\Sigma \gt 0}$; companion `hansen_2022_econometrics :: Definition (11.17 multivariate matrix normal distribution)`).

**Note.** Section 6.22 Multivariate Normal Sampling. Source passage: Ch_06/Ch_06.md, lines 852-852; manuscript p. 146.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 6.14

**Depends on:** Definition (6.22 multivariate normal sampling model), Definition (6.15 multivariate sample mean), Result (6.15 properties of multivariate sample means)

**Regime.** i.i.d. multivariate normal observations in m dimensions.

**Delivers.** Exact multivariate normal distribution of the sample mean.

**Statement.**
**Theorem 6.14** If $X _ {i}$ are i.i.d. $\mathrm{N}(\mu, \Sigma) \in ℝ^{m}$ then $\bar{X} _ {n} \sim \mathrm{\nobreakspace N}\left(\mu, \frac{1}{n} \Sigma\right)$.

**Proof.**
The sample mean $\bar{X} _ {n}$ is a linear function of independent normal random vectors. Therefore it is normally distributed as well.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $m \ge 1$, $\mu \in ℝ^{m}$, and symmetric positive semidefinite $\Sigma \in ℝ^{m \times m}$ (${\Sigma \gt 0}$ under Chapter 5's density convention). To supply the omitted step in the proof, stack the observations into $𝑿 = (X _ {1}^{\prime}, \dots, X _ {n}^{\prime})^{\prime} \in ℝ^{nm}$; for any $t = (t _ {1}^{\prime}, \dots, t _ {n}^{\prime})^{\prime} \in ℝ^{nm}$ ($t _ {i} \in ℝ^{m}$), mutual independence factors the joint MGF (Theorem 5.14; `Theorem 4.6` iterated over the independent scalars $t _ {i}^{\prime}X _ {i}$) as $𝔼[\exp(t^{\prime}𝑿)] = \prod _ {i=1}^{n}𝔼[\exp(t _ {i}^{\prime}X _ {i})] = \prod _ {i=1}^{n}\exp(t _ {i}^{\prime}\mu + \frac{1}{2}t _ {i}^{\prime}\Sigma t _ {i}) = \exp(t^{\prime}(𝟏 _ {n} \otimes \mu) + \frac{1}{2}t^{\prime}(𝑰 _ {n} \otimes \Sigma)t)$, so $𝑿 \sim \mathrm{N}(𝟏 _ {n} \otimes \mu,\thinspace 𝑰 _ {n} \otimes \Sigma)$ is jointly multivariate normal. Applying Theorem 5.15 (`hansen_2022_econometrics :: Theorem 5.2`) with $𝒂 = 𝟎$ and $𝑩 = \frac{1}{n}(𝟏 _ {n}^{\prime} \otimes 𝑰 _ {m})$ via Kronecker product multiplication (Magnus and Neudecker (2019, Result (Eq. 2.3))) yields $\bar{X} _ {n} = 𝑩𝑿 \sim \mathrm{N}(\mu, \frac{1}{n}\Sigma)$. For the Wishart remark immediately below the theorem (note that "Section 11.15 of *Econometrics*" corresponds to Section 11.17 in the companion volume: `hansen_2022_econometrics :: Definition 11.2`, `hansen_2022_econometrics :: Theorem 11.10`, and `hansen_2022_econometrics :: Theorem 11.12`), when $n \ge 2$ an orthogonal Helmert transformation (Gupta and Nagar (1999, Definition 3.2.1) and Gupta and Nagar (1999, Theorem 3.3.6) for $n \gt m$ and ${\Sigma \gt 0}$; for general $n \ge 2$ and ${\Sigma \ge 0}$, with $W _ {m}$ defined via $𝒀^{\prime}𝒀$, `hansen_2022_econometrics :: Definition 11.2` and `hansen_2022_econometrics :: Theorem 11.10`) establishes $(n - 1)\widehat{\Sigma} = \sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})(X _ {i} - \bar{X} _ {n})^{\prime} \sim W _ {m}(n - 1, \Sigma)$ (equivalently $\widehat{\Sigma} \sim W _ {m}(n - 1, \frac{1}{n - 1}\Sigma){}$) *independent* of $\bar{X} _ {n}$, with $\widehat{\Sigma} \gt 0$ a.s. if and only if ${\Sigma \gt 0}$ and $n \gt m$ (Gupta and Nagar (1999, Theorem 3.2.1)).

**Note.** The preceding paragraph invokes normality of a linear function of independent normal random vectors. Section 6.22 Multivariate Normal Sampling. Source passage: Ch_06/Ch_06.md, lines 856-856; proof lines 854-854; manuscript p. 146.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1437-L1493)

---

### Definition (6.23 exercise sampling notation)

**Depends on:** Definition 6.2, Definition 6.7, Definition (6.7 plug-in variance and standard deviation), Definition (6.13 bias-corrected variance estimator)

**Statement.**
Most of the problems assume a random sample $\left\lbrace X _ {1}, X _ {2}, \ldots, X _ {n}\right\rbrace$ from a common distribution $F$ with density $f$ such that $𝔼[X]=\mu$ and $\mathop{\mathrm{var}}\nolimits[X]=\sigma^{2}$ for a generic random variable $X \sim F$. The sample mean and variances are denoted $\bar{X} _ {n}$ and $\widehat{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2}$, with the bias-corrected variance $s^{2}=(n-1)^{-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2}$.

**Note (addendum).** Mathematical completion: Across Section 6.23, $\bar{X} _ {n}$ and $\widehat{\sigma}^{2}$ require $n \ge 1$, whereas every exercise referencing $s^{2}$ implicitly requires $n \ge 2$; $\mathop{\mathrm{var}}\nolimits[X] = \sigma^{2} \lt \infty$ assumes $𝔼[X^{2}] \lt \infty$ (while exercises involving higher moments require finite higher moments specified individually); and although a density $f$ is mentioned here, only the order-statistic density parts of Exercise 6.16 and Exercise 6.17 require absolute continuity of $F$ (for example, Exercise 6.11 is discrete).

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 862-862; manuscript p. 146.

---

[Previous part](part_02.md) · End of [`ch06`](../ch06.md)
