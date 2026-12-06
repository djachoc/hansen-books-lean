[Econometrics: records](../README.md) / [`ch12`](../ch12.md) / part 11 of 14

### Definition (12.31 overidentification restriction)

**Depends on:** Definition 12.1, Definition (12.5 included and excluded exogenous variables and identification order)

**Statement.**
When $\ell\gt k$ the model is **overidentified** meaning that there are more moments than free parameters. This is a restriction and is testable. Such tests are called **overidentification tests**.

The instrumental variables model specifies $𝔼[Z e]=0$. Equivalently, since $e=Y-X^{\prime} \beta$ this is

$$
    𝔼[Z Y]-𝔼\left[Z X^{\prime}\right] \beta=0 .
$$

This is an ${\ell \times 1}$ vector of restrictions on the moment matrices $𝔼[Z Y]$ and $𝔼\left[Z X^{\prime}\right]$. Yet since $\beta$ is of dimension $k$ which is less than $\ell$ it is not certain if indeed such a $\beta$ exists.

**Note (addendum).** Mathematical completion: Geometrically, under $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, $𝔼\Vert Z\Vert^{2} \lt \infty$, and $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {ZX}) = k$ with $\ell \gt k$, the image $\mathop{\mathrm{col}}\nolimits(𝑸 _ {ZX}) = \lbrace 𝑸 _ {ZX}b : b \in ℝ^{k}\rbrace$ is a proper $k$-dimensional linear subspace of $ℝ^{\ell}$ of codimension $\ell - k \ge 1$. A structural parameter $\beta \in ℝ^{k}$ satisfying $𝔼[Z(Y - X^{\prime}\beta)] = 0$ exists in the population if and only if $𝔼[ZY] \in \mathop{\mathrm{col}}\nolimits(𝑸 _ {ZX})$, equivalently $𝑴 _ {𝑸 _ {Z X}}𝔼[Z Y] = 0$ where $𝑴 _ {𝑸 _ {Z X}}$ projects onto $\mathop{\mathrm{col}}\nolimits(𝑸 _ {ZX})^{\perp}$ ($\dim\mathop{\mathrm{col}}\nolimits(𝑸 _ {ZX})^{\perp} = \ell - k$). Crucial identification/power limitation (Newey (1985, Section 3)): an overidentification test only tests whether $𝔼[ZY] \in \mathop{\mathrm{col}}\nolimits(𝑸 _ {ZX})$, *not* whether $𝔼[Z e] = 0$! Whenever instrument invalidity is proportional to first-stage relevance—i.e., $𝔼[Ze] = 𝑸 _ {ZX}\delta$ for some $\delta \in ℝ^{k} \setminus \lbrace0\rbrace$—the pseudo-parameter $\beta^{\ast} := \beta + \delta$ satisfies $𝔼[Z(Y - X^{\prime}\beta^{\ast})] = 𝔼[Ze] - 𝑸 _ {ZX}\delta = 0$ *identically*, so *every* overidentification test has zero non-trivial power (asymptotic rejection rate equal to nominal size $\alpha$) against alternatives in $\mathop{\mathrm{col}}\nolimits(𝑸 _ {ZX})$!

**Note.** Explains why $𝔼[ZY] - 𝔼[ZX']\beta = 0$ imposes $\ell - k$ testable overidentifying restrictions when $\ell \gt k$. Section 12.31 OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2191-2199; manuscript p. 376.

**Note (references).** (1) Newey, Whitney K. (1985): “Generalized method of moments specification testing,” *Journal of Econometrics*, 29, 229-256. · [DOI 10.1016/0304-4076(85)90154-x](https://doi.org/10.1016/0304-4076%2885%2990154-x)

---

### Definition (12.31 Sargan and Basmann overidentification test statistics)

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.31 overidentification restriction)

**Statement.**
For a general overidentification test the null and alternative hypotheses are $ℍ _ {0}: 𝔼[Z e]=0$ against $ℍ _ {1}: 𝔼[Z e] \neq 0$. We will also add the conditional homoskedasticity assumption

$$
    𝔼\left[e^{2} \mid Z\right]=\sigma^{2} . \qquad (12.65)
$$

To avoid (12.65) it is best to take a GMM approach which we defer until Chapter 13.

To implement a test of $ℍ _ {0}$ consider a linear regression of the error $e$ on the instruments $Z$

$$
    e=Z^{\prime} \alpha+\nu \qquad (12.66)
$$

with $\alpha=\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1} 𝔼[Z e]$. We can rewrite $ℍ _ {0}$ as $\alpha=0$. While $e$ is not observed we can replace it with the 2SLS residual $\widehat{e} _ {i}$ and estimate $\alpha$ by least squares regression, e.g. $\widehat{\alpha}=\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆}$. Sargan (1958) proposed testing $ℍ _ {0}$ via a score test, which equals

$$
    S=\widehat{\alpha}^{\prime}(\widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\alpha}])^{-} \widehat{\alpha}=\frac{\widehat{𝒆}^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆}}{\widehat{\sigma}^{2}} . \qquad (12.67)
$$

where $\widehat{\sigma}^{2}=\frac{1}{n} \widehat{𝒆}^{\prime} \widehat{𝒆}$. Basmann (1960) independently proposed a Wald statistic for $ℍ _ {0}$, which is $S$ with $\widehat{\sigma}^{2}$ replaced with $\widetilde{\sigma}^{2}=n^{-1} \widehat{\boldsymbol{\nu}}^{\prime} \widehat{\boldsymbol{\nu}}$ where $\widehat{\boldsymbol{\nu}}=\widehat{𝒆}-𝒁 \widehat{\alpha}$. By the equivalence of homoskedastic score and Wald tests (see Section 9.16) Basmann's statistic is a monotonic function of Sargan's statistic and hence they yield equivalent tests. Sargan's version is more typically reported.

The Sargan test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $S\gt c$ for some critical value $c$. An asymptotic test sets $c$ as the $1-\alpha$ quantile of the $\chi _ {\ell-k}^{2}$ distribution. This is justified by the asymptotic null distribution of $S$ which we now derive.

**Note (addendum).** Mathematical completion: Two algebraic identities clarify (12.67) and the exact monotonic equivalence with Basmann's (1960) statistic: (1) *Why* $(\widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\alpha}])^{-}$ *requires a generalized inverse*: Because the 2SLS normal equations enforce $\widehat{𝑿}^{\prime}\widehat{𝒆} = 𝑿^{\prime}𝑷 _ {𝒁}𝒁\widehat{\alpha} = 𝑿^{\prime}𝒁\widehat{\alpha} = 0$, $\widehat{\alpha} = (𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}(𝑰 _ {n} - 𝑿(𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}𝑿^{\prime}𝑷 _ {𝒁})𝒆$ has conditional homoskedastic asymptotic variance estimator $\widehat{𝑽} _ {\widehat{\alpha}} := \widehat{\sigma}^{2}(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}(𝑰 _ {n} - 𝑷 _ {\widehat{𝑿}})𝒁(𝒁^{\prime}𝒁)^{-1}$ (where $𝑷 _ {\widehat{𝑿}} := \widehat{𝑿}(\widehat{𝑿}^{\prime}\widehat{𝑿})^{-1}\widehat{𝑿}^{\prime} \le 𝑷 _ {𝒁}$), which has *deficient rank* $\ell - k \lt \ell$! Choosing the reflexive generalized inverse $\widehat{𝑽} _ {\widehat{\alpha}}^{-} := \widehat{\sigma}^{-2}(𝒁^{\prime}𝒁)$ (verify $\widehat{𝑽} _ {\widehat{\alpha}}\widehat{𝑽} _ {\widehat{\alpha}}^{-}\widehat{𝑽} _ {\widehat{\alpha}} = \widehat{𝑽} _ {\widehat{\alpha}}$ since $(𝑰 _ {n} - 𝑷 _ {\widehat{𝑿}})𝑷 _ {𝒁}(𝑰 _ {n} - 𝑷 _ {\widehat{𝑿}}) = 𝑷 _ {𝒁} - 𝑷 _ {\widehat{𝑿}}$!) or the Moore–Penrose pseudoinverse (`Definition (A.6 Moore-Penrose generalized inverse)`) evaluates $\widehat{\alpha}^{\prime}\widehat{𝑽} _ {\widehat{\alpha}}^{-}\widehat{\alpha} = \widehat{𝒆}^{\prime}𝑷 _ {𝒁}\widehat{𝒆}/\widehat{\sigma}^{2} = S$ in (12.67) (which also equals $n R _ {\widehat{e} \mid Z}^{2}$, $n$ times the uncentered $R^{2}$ from regressing $\widehat{𝒆}$ on $𝒁$, Sargan (1958, Section 5)). (2) *Exact monotonic formula for Basmann's statistic*: Since $\widehat{\boldsymbol{\nu}} = (𝑰 _ {n} - 𝑷 _ {𝒁})\widehat{𝒆}$, orthogonality gives $\widehat{\boldsymbol{\nu}}^{\prime}\widehat{\boldsymbol{\nu}} = \widehat{𝒆}^{\prime}\widehat{𝒆} - \widehat{𝒆}^{\prime}𝑷 _ {𝒁}\widehat{𝒆} = n\widehat{\sigma}^{2}(1 - S/n)$, so on $\lbrace\widehat{\boldsymbol{\nu}} \neq 0\rbrace$ ($0 \le S \lt n$) we have $\widetilde{\sigma}^{2} = \widehat{\sigma}^{2}(1 - S/n)$ and Basmann's statistic is $B := \frac{\widehat{𝒆}^{\prime}𝑷 _ {𝒁}\widehat{𝒆}}{\widetilde{\sigma}^{2}} = \frac{S}{1 - S/n}$ (or Basmann's degrees-of-freedom-adjusted version $B _ {\mathrm{df}} := \frac{(n - \ell)S}{n - S}$), where $s \mapsto \frac{s}{1 - s/n}$ is strictly increasing on $[0, n)$.

**Note.** Defines Sargan's (1958) homoskedastic score statistic $S = \widehat{𝒆}'𝒁(𝒁'𝒁)^{-1}𝒁'\widehat{𝒆} / \widehat{\sigma}^2$ in (12.67) and Basmann's (1960) monotonically equivalent Wald version. Section 12.31 OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2219-2241; manuscript p. 377.

**Note (references).** (1) Basmann, Robert L. (1960): “On finite sample distributions of generalized classical linear identifiability test statistics,” *Journal of the American Statistical Association*, 55, 650-659. · [DOI 10.1080/01621459.1960.10483365](https://doi.org/10.1080/01621459.1960.10483365) (2) Sargan, J. Dennis (1958): “The estimation of economic relationships using instrumental variables,” *Econometrica, 2*6, 393-415. · [DOI 10.2307/1907619](https://doi.org/10.2307/1907619)

---

### Theorem 12.16

**Depends on:** Assumption 12.2, Theorem 12.1, Theorem 12.2, Definition (12.31 Sargan and Basmann overidentification test statistics)

**Regime.** i.i.d. with conditional homoskedasticity E[e^2 &#124; Z] = sigma^2 under H_0: E[Ze] = 0; inherited: Assumption 12.2

**Delivers.** asymptotic null distribution S ->\_d chi^2\_{ell - k} and asymptotic size alpha of the Sargan overidentification test

**Statement.**
**Theorem 12.16** Under Assumption 12.2 and $𝔼\left[e^{2} \mid Z\right]=\sigma^{2}$, then as $n \rightarrow \infty$, $S \rightarrow _ {d} \chi _ {\ell-k}^{2}$. For $c$ satisfying $\alpha=1-G _ {\ell-k}(c), ℙ\left[S\gt c \mid ℍ _ {0}\right] \rightarrow \alpha$ so the test "Reject $ℍ _ {0}$ if $S\gt c$ " has asymptotic size $\alpha$.

**Proof.**
We now prove Theorem 12.16. The statistic $S$ is invariant to rotations of $𝒁$ (replacing $𝒁$ with $𝒁 𝑪$ ) so without loss of generality we assume $𝔼\left[Z Z^{\prime}\right]=𝑰 _ {\ell}$. As $n \rightarrow \infty, n^{-1 / 2} 𝒁^{\prime} 𝒆 \xrightarrow[d]{ } \sigma Z$ where $Z \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {\ell}\right)$. Also $\frac{1}{n} 𝒁^{\prime} 𝒁 \xrightarrow[p]{ } 𝑰 _ {\ell}$ and $\frac{1}{n} 𝒁^{\prime} 𝑿 \xrightarrow[p]{ } 𝑸$, say. Then

$$
    \begin{aligned}
    n^{-1 / 2} 𝒁^{\prime} \widehat{𝒆} & =\left(𝑰 _ {\ell}-\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\left(\frac{1}{n} 𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\right) n^{-1 / 2} 𝒁^{\prime} 𝒆 \cr
    & \xrightarrow[d]{ } \sigma\left(𝑰 _ {\ell}-𝑸\left(𝑸^{\prime} 𝑸\right)^{-1} 𝑸^{\prime}\right) \mathrm{Z} .
    \end{aligned}
$$

Since $\widehat{\sigma}^{2} \xrightarrow[p]{ } \sigma^{2}$ it follows that

$$
    S \underset{d}{\longrightarrow} \mathrm{Z}^{\prime}\left(𝑰 _ {\ell}-𝑸\left(𝑸^{\prime} 𝑸\right)^{-1} 𝑸^{\prime}\right) \mathrm{Z} \sim \chi _ {\ell-k}^{2} .
$$

The distribution is $\chi _ {\ell-k}^{2}$ because $𝑰 _ {\ell}-𝑸\left(𝑸^{\prime} 𝑸\right)^{-1} 𝑸^{\prime}$ is idempotent with rank $\ell-k$.

**Note (addendum).** Mathematical completion: Exact `Mathlib` hypotheses for `Theorem 12.16` include overidentification **$\ell \gt k$** (omitted from the printed statement: if $\ell = k$, (12.25) gives $𝒁^{\prime}\widehat{𝒆} = 0$ identically so $S \equiv 0$, whereas $\chi _ {0}^{2}$ is degenerate at ${0}$ without a continuous positive quantile!), `Assumption 12.2`, and conditional homoskedasticity $𝔼[e^{2} \mid Z] = \sigma^{2}$ (note that part 4 of `Assumption 12.2`, $\Omega = 𝔼[ZZ^{\prime}e^{2}] = \sigma^{2}𝑸 _ {ZZ} \gt 0$, automatically forces $\sigma^{2} \gt 0$!). Complete verification of every proof step: (1) *Invariance to* $\mathrm{GL} _ {\ell}(ℝ)$: Replacing $𝒁$ with $𝒁𝑪$ ($𝑪 := 𝑸 _ {ZZ}^{-1/2} \in \mathrm{GL} _ {\ell}(ℝ)$, `Definition (A.13 matrix square root)`) leaves $𝑷 _ {𝒁}$, $\widehat{\beta} _ {2\mathrm{sls}}$, $\widehat{𝒆}$, $\widehat{\sigma}^{2}$, and $S$ identically unchanged while normalizing $𝔼[ZZ^{\prime}] = 𝑰 _ {\ell}$ and $\Omega = \sigma^{2}𝑰 _ {\ell}$. (2) *Quadratic-form rank and Slutsky*: Under $𝔼[ZZ^{\prime}] = 𝑰 _ {\ell}$, $𝑸 := 𝔼[ZX^{\prime}] \in ℝ^{\ell \times k}$ has $\mathop{\mathrm{rank}}\nolimits(𝑸) = k$ (part 6 of `Assumption 12.1`), so $𝑸^{\prime}𝑸 \gt 0$ (`Theorem A.4`) and $𝑴 _ {𝑸} := 𝑰 _ {\ell} - 𝑸(𝑸^{\prime}𝑸)^{-1}𝑸^{\prime}$ is symmetric idempotent with $\mathop{\mathrm{rank}}\nolimits(𝑴 _ {𝑸}) = \mathop{\mathrm{tr}}\nolimits(𝑴 _ {𝑸}) = \ell - \mathop{\mathrm{tr}}\nolimits((𝑸^{\prime}𝑸)^{-1}𝑸^{\prime}𝑸) = \ell - k \ge 1$ (`Theorem A.2`). By `Theorem 12.2` and `Theorem 12.3`, $n^{-1/2}𝒁^{\prime}𝒆 \xrightarrow{d} \sigma\mathrm{Z}$ ($\mathrm{Z} \sim \mathrm{N}(0, 𝑰 _ {\ell}){}$) and $\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2} \gt 0$, so `Theorem 6.6`, Slutsky's theorem (`hansen_2022_probabilitystatistics :: Theorem 8.7`) and `Theorem 6.7` give $S \xrightarrow{d} \mathrm{Z}^{\prime}𝑴 _ {𝑸}\mathrm{Z} \sim \chi _ {\ell - k}^{2}$ (`Theorem 5.3`), and continuity of $G _ {\ell - k}$ on $ℝ$ for $\ell - k \ge 1$ gives $ℙ(S \gt c \mid ℍ _ {0}) \to \alpha$. (3) *Failure under heteroskedasticity versus Hansen's* $J$ *test*: When $𝔼[e^{2} \mid Z]$ varies with $Z$ so $\Omega \neq \sigma^{2}𝑰 _ {\ell}$, the exact same algebra yields $S \xrightarrow{d} \sigma^{-2}\xi^{\prime}𝑴 _ {𝑸}\xi$ where $\xi \sim \mathrm{N}(0, \Omega)$, a non-pivotal weighted sum $\sum _ {j=1}^{\ell - k}\lambda _ {j}\chi _ {1,j}^{2}$ of independent $\chi _ {1}^{2}$ variables whose tail probability differs from $\chi _ {\ell - k}^{2}$; valid overidentification testing under heteroskedasticity requires Hansen's two-step GMM $J$ statistic (`Theorem 13.14`; Hansen (1982, Theorem 4.1); Newey and McFadden (1994, Result (the chi-square limit of the overidentification test statistic))).

**Note.** The proof via instrument rotation and idempotent quadratic form of rank $\ell - k$ appears near the end of Section 12.31. In the manuscript paragraph following the proof (p. 378), the Stata command is printed as `ivregres liml` (missing the final `s`); read `ivregress liml`. Section 12.31 OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2243-2243; proof lines 2256-2271; manuscript p. 377.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Hansen, Lars Peter (1982): “Large sample properties of generalized method of moments estimators,” *Econometrica*, 50, 1029-1054. · [DOI 10.2307/1912775](https://doi.org/10.2307/1912775) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/EndogeneityAndOveridentification.lean#L3181-L3224)

---

### Definition (12.32 Newey and difference-in-Sargan subset overidentification statistics)

**Depends on:** Definition (12.31 Sargan and Basmann overidentification test statistics)

**Statement.**
Partition $Z=\left(Z _ {a}, Z _ {b}\right)$ with dimensions $\ell _ {a}$ and $\ell _ {b}$, respectively, where $Z _ {a}$ contains the instruments which are believed to be uncorrelated with $e$ and $Z _ {b}$ contains the instruments which may be correlated with $e$. It is necessary to select this partition so that $\ell _ {a}\gt k$, or equivalently $\ell _ {b}\lt\ell-k$. This means that the model with just the instruments $Z _ {a}$ is over-identified, or that $\ell _ {b}$ is smaller than the number of overidentifying restrictions. (If $\ell _ {a}=k$ then the tests described here exist but reduce to the Sargan test so are not interesting.) Hence the tests require that $\ell-k\gt1$, that the number of overidentifying restrictions exceeds one.

Given this partition the maintained hypothesis is $𝔼\left[Z _ {a} e\right]=0$. The null and alternative hypotheses are $ℍ _ {0}: 𝔼\left[Z _ {b} e\right]=0$ against $ℍ _ {1}: 𝔼\left[Z _ {b} e\right] \neq 0$. That is, the null hypothesis is that the full set of moment conditions are valid while the alternative hypothesis is that the instrument subset $Z _ {b}$ is correlated with $e$ and thus an invalid instrument. Rejection of $ℍ _ {0}$ in favor of $ℍ _ {1}$ is then interpreted as evidence that $Z _ {b}$ is misspecified as an instrument.

Based on the same reasoning as described in the previous section, to test $ℍ _ {0}$ against $ℍ _ {1}$ we consider a partitioned version of the regression (12.66)

$$
    e=Z _ {a}^{\prime} \alpha _ {a}+Z _ {b}^{\prime} \alpha _ {b}+\nu
$$

but now focus on the coefficient $\alpha _ {b}$. Given $𝔼\left[Z _ {a} e\right]=0, ℍ _ {0}$ is equivalent to $\alpha _ {b}=0$. The equation is estimated by least squares replacing the unobserved $e _ {i}$ with the 2SLS residual $\widehat{e} _ {i}$. The estimate of $\alpha _ {b}$ is

$$
    \widehat{\alpha} _ {b}=\left(𝒁 _ {b}^{\prime} 𝑴 _ {a} 𝒁 _ {b}\right)^{-1} 𝒁 _ {b}^{\prime} 𝑴 _ {a} \widehat{𝒆}
$$

where $𝑴 _ {a}=𝑰 _ {n}-𝒁 _ {a}\left(𝒁 _ {a}^{\prime} 𝒁 _ {a}\right)^{-1} 𝒁 _ {a}^{\prime}$. Newey (1985) showed that an optimal (asymptotically most powerful) test of $ℍ _ {0}$ against $ℍ _ {1}$ is to reject for large values of the score statistic

$$
    N=\widehat{\alpha} _ {b}^{\prime}\left(\widehat{\mathop{\mathrm{var}}\nolimits}\left[\widehat{\alpha} _ {b}\right]\right)^{-} \widehat{\alpha} _ {b}=\frac{\widehat{𝒆}^{\prime} 𝑹\left(𝑹^{\prime} 𝑹-𝑹^{\prime} \widehat{𝑿}\left(\widehat{𝑿}^{\prime} \widehat{𝑿}\right)^{-1} \widehat{𝑿}^{\prime} 𝑹\right)^{-1} 𝑹^{\prime} \widehat{𝒆}}{\widehat{\sigma}^{2}}
$$

where $\widehat{𝑿}=𝑷 𝑿, 𝑷=𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime}, 𝑹=𝑴 _ {a} 𝒁 _ {b}$, and $\widehat{\sigma}^{2}=\frac{1}{n} \widehat{𝒆}^{\prime} \widehat{𝒆}$.

Independently from Newey (1985), Eichenbaum, L. Hansen, and Singleton (1988) proposed a test based on the difference of Sargan statistics. Let $S$ be the Sargan test statistic (12.67) based on the full instrument set and $S _ {a}$ be the Sargan statistic based on the instrument set $Z _ {a}$. The Sargan difference statistic is $C=S-S _ {a}$. Specifically, let $\widetilde{\beta} _ {2 \text { sls }}$ be the 2SLS estimator using the instruments $Z _ {a}$ only, set $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta} _ {2 \text { sls }}$, and set $\widetilde{\sigma}^{2}=\frac{1}{n} \widetilde{𝒆}^{\prime} \widetilde{𝒆}$. Then

$$
    S _ {a}=\frac{\widetilde{𝒆}^{\prime} 𝒁 _ {a}\left(𝒁 _ {a}^{\prime} 𝒁 _ {a}\right)^{-1} 𝒁 _ {a}^{\prime} \widetilde{𝒆}}{\widetilde{\sigma}^{2}} .
$$

An advantage of the $C$ statistic is that it is quite simple to calculate from the standard regression output.

At this point it is useful to reflect on our stated requirement that $\ell _ {a}\gt k$. Indeed, if $\ell _ {a}\lt k$ then $Z _ {a}$ fails the order condition for identification and $\widetilde{\beta} _ {2 \text { sls }}$ cannot be calculated. Thus $\ell _ {a} \geq k$ is necessary to compute $S _ {a}$ and hence $S$. Furthermore, if $\ell _ {a}=k$ then model $a$ is just identified so while $\widetilde{\beta} _ {2 \text { sls }}$ can be calculated, the statistic $S _ {a}=0$ so $C=S$. Thus when $\ell _ {a}=k$ the subset test equals the full overidentification test so there is no gain from considering subset tests.

The $C$ statistic $S _ {a}$ is asymptotically equivalent to replacing $\widetilde{\sigma}^{2}$ in $S _ {a}$ with $\widehat{\sigma}^{2}$, yielding the statistic

$$
    C^{\ast}=\frac{\widehat{𝒆}^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆}}{\widehat{\sigma}^{2}}-\frac{\widetilde{𝒆}^{\prime} 𝒁 _ {a}\left(𝒁 _ {a}^{\prime} 𝒁 _ {a}\right)^{-1} 𝒁 _ {a}^{\prime} \tilde{𝒆}}{\widehat{\sigma}^{2}} .
$$

It turns out that this is Newey's statistic $N$. These tests have chi-square asymptotic distributions.

Let $c$ satisfy $\alpha=1-G _ {\ell _ {b}}(c)$.

**Referenced equations:**

$$
    e=Z^{\prime} \alpha+\nu \qquad (12.66)
$$

$$
    S=\widehat{\alpha}^{\prime}(\widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\alpha}])^{-} \widehat{\alpha}=\frac{\widehat{𝒆}^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆}}{\widehat{\sigma}^{2}} . \qquad (12.67)
$$

**Note (printed slip).** In the order-condition discussion, the text prints 'Thus $\ell _ a \geq k$ is necessary to compute $S _ a$ and hence $S$'; read 'and hence $C$' (since $C = S - S _ a$, whereas $S$ uses the full instrument vector $Z$).

**Note (printed slip).** In the discussion of $C^\ast$, the text prints 'The $C$ statistic $S _ a$ is asymptotically equivalent to replacing $\widetilde{\sigma}^2$ in $S _ a$ with $\widehat{\sigma}^2$'; delete the extraneous $\text{'}S _ a$' after 'The $C$ statistic'.

**Note (addendum).** Mathematical completion: In Newey's (1985) subset score statistic $N$, observe that although the first expression writes a generalized inverse $(\widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\alpha} _ {b}])^{-}$, the second expression uses an *ordinary* $\ell _ {b} \times \ell _ {b}$ matrix inverse $(𝑹^{\prime}𝑹 - 𝑹^{\prime}\widehat{𝑿}(\widehat{𝑿}^{\prime}\widehat{𝑿})^{-1}\widehat{𝑿}^{\prime}𝑹)^{-1}$! Let us prove that this $\ell _ {b} \times \ell _ {b}$ matrix is indeed **strictly positive definite** whenever $𝒁^{\prime}𝒁 \gt 0$ and the subset-instrument 2SLS matrix $𝑿^{\prime}𝑷 _ {a}𝑿 \gt 0$ ($\ell _ {a} \ge k$ and $\mathop{\mathrm{rank}}\nolimits(𝑷 _ {a}𝑿) = k$): Form the $(\ell _ {b} + k) \times (\ell _ {b} + k)$ symmetric block matrix $𝑩 := \bigl[\substack{𝑹^{\prime}𝑹\cr \widehat{𝑿}^{\prime}𝑹}\mkern4mu \substack{𝑹^{\prime}\widehat{𝑿}\cr \widehat{𝑿}^{\prime}\widehat{𝑿}}\bigr]$. Since $𝒁^{\prime}𝒁 \gt 0$, $𝑹^{\prime}𝑹 = 𝒁 _ {b}^{\prime}𝑴 _ {a}𝒁 _ {b} \gt 0$, and the Schur complement of $𝑹^{\prime}𝑹$ in $𝑩$ is $\widehat{𝑿}^{\prime}\widehat{𝑿} - \widehat{𝑿}^{\prime}𝑷 _ {𝑹}\widehat{𝑿} = 𝑿^{\prime}(𝑷 - 𝑷 _ {𝑹})𝑿 = 𝑿^{\prime}𝑷 _ {a}𝑿 \gt 0$ (`Result (A.6 partitioned matrix inverse)`; Horn and Johnson (2012, Section 0.8.5))! Therefore $𝑩 \gt 0$, which forces the *opposite* Schur complement $𝑹^{\prime}𝑹 - 𝑹^{\prime}\widehat{𝑿}(\widehat{𝑿}^{\prime}\widehat{𝑿})^{-1}\widehat{𝑿}^{\prime}𝑹 \gt 0$ to be strictly positive definite as well! This immediately proves $C^{\ast} = N \ge 0$ in every finite sample. By contrast, in $C = S - S _ {a}$ with separate variance denominators $\widehat{\sigma}^{2}$ and $\widetilde{\sigma}^{2}$, because neither 2SLS estimator minimizes the residual sum of squares, $\widetilde{\sigma}^{2} \lt \widehat{\sigma}^{2}$ can occur in finite samples and make $C \lt 0$ unless the common denominator $\widehat{\sigma}^{2}$ ($C^{\ast} = N$) is used (Hayashi (2000, Section 3.6); Eichenbaum, Hansen, and Singleton (1988, Appendix C) gives the heteroskedasticity-robust $\text{difference-in-}J$ GMM counterpart).

**Note.** Section 12.32 Subset OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2285-2327; manuscript p. 379-380.

**Note (references).** (1) Eichenbaum, Martin S., Lars Peter Hansen, and Kenneth J. Singleton (1988): “A time series analysis of representative agent models of consumption and leisure choice under uncertainty,” *The Quarterly Journal of Economics*, 103, 51-78. · [DOI 10.2307/1882642](https://doi.org/10.2307/1882642) (2) Eichenbaum, Martin S., Lars Peter Hansen, and Kenneth J. Singleton (1988): “A time series analysis of representative agent models of consumption and leisure choice,” *The Quarterly Journal of Economics*, 103, 51-78. · [DOI 10.2307/1882642](https://doi.org/10.2307/1882642) (3) Hayashi, Fumio (2000): *Econometrics*, Princeton University Press. · [ISBN 0-691-01018-8](https://press.princeton.edu/books/hardcover/9780691010182/econometrics) (4) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (5) Newey, Whitney K. (1985): “Generalized method of moments specification testing,” *Journal of Econometrics*, 29, 229-256. · [DOI 10.1016/0304-4076(85)90154-x](https://doi.org/10.1016/0304-4076%2885%2990154-x)

---

### Theorem 12.17

**Depends on:** Assumption 12.2, Definition (12.31 Sargan and Basmann overidentification test statistics), Theorem 12.16, Definition (12.32 Newey and difference-in-Sargan subset overidentification statistics)

**Regime.** deterministic algebra for N = C*; i.i.d. with conditional homoskedasticity E[e^2 &#124; Z] = sigma^2 under H_0: E[Ze] = 0 (with ell_a >= k) for chi^2\_{ell_b} limits; inherited: Assumption 12.2

**Delivers.** exact algebraic identity N = C* and asymptotic null convergence N ->\_d chi^2\_{ell_b} and C ->\_d chi^2\_{ell_b}

**Statement.**
**Theorem 12.17** Algebraically, $N=C^{\ast}$. Under Assumption 12.2 and $𝔼\left[e^{2} \mid Z\right]=$ $\sigma^{2}$, as $n \rightarrow \infty, N \xrightarrow[d]{ } \chi _ {\ell _ {b}}^{2}$ and $C \xrightarrow[d]{ } \chi _ {\ell _ {b}}^{2}$. Thus the tests "Reject $ℍ _ {0}$ if $N\gt c$ " and "Reject $ℍ _ {0}$ if $C\gt c$ " are asymptotically equivalent and have asymptotic size $\alpha$.

**Proof.**
We now prove the results in Theorem 12.17.

We first show that $N=C^{\ast}$. Define $𝑷 _ {a}=𝒁 _ {a}\left(𝒁 _ {a}^{\prime} 𝒁 _ {a}\right)^{-1} 𝒁 _ {a}^{\prime}$ and $𝑷 _ {𝑹}=𝑹\left(𝑹^{\prime} 𝑹\right)^{-1} 𝑹^{\prime}$. Since $\left[𝒁 _ {a}, 𝑹\right]$ span $𝒁$ we find $𝑷=𝑷 _ {𝑹}+𝑷 _ {a}$ and $𝑷 _ {𝑹} 𝑷 _ {a}=0$. It will be useful to note that

$$
    \begin{gathered}
    𝑷 _ {𝑹} \widehat{𝑿}=𝑷 _ {𝑹} 𝑷 𝑿=𝑷 _ {𝑹} 𝑿 \cr
    \widehat{𝑿}^{\prime} \widehat{𝑿}-\widehat{𝑿}^{\prime} 𝑷 _ {𝑹} \widehat{𝑿}=𝑿^{\prime}\left(𝑷-𝑷 _ {𝑹}\right) 𝑿=𝑿^{\prime} 𝑷 _ {a} 𝑿 .
    \end{gathered}
$$

The fact that $𝑿^{\prime} 𝑷 \widehat{𝒆}=\widehat{𝑿}^{\prime} \widehat{𝒆}=0$ implies $𝑿^{\prime} 𝑷 _ {𝑹} \widehat{𝒆}=-𝑿^{\prime} 𝑷 _ {a} \widehat{𝒆}$. Finally, since $𝒀=𝑿 \widehat{\beta}+\widehat{𝒆}$,

$$
    \widetilde{𝒆}=\left(𝑰 _ {n}-𝑿\left(𝑿^{\prime} 𝑷 _ {a} 𝑿\right)^{-1} 𝑿^{\prime} 𝑷 _ {a}\right) \widehat{𝒆}
$$

so

$$
    \widetilde{𝒆}^{\prime} 𝑷 _ {a} \widetilde{𝒆}=\widehat{𝒆}^{\prime}\left(𝑷 _ {a}-𝑷 _ {a} 𝑿\left(𝑿^{\prime} 𝑷 _ {a} 𝑿\right)^{-1} 𝑿^{\prime} 𝑷 _ {a}\right) \widehat{𝒆} .
$$

Applying the Woodbury matrix equality to the definition of $N$ and the above algebraic relationships,

$$
    \begin{aligned}
    N & =\frac{\widehat{𝒆}^{\prime} 𝑷 _ {𝑹} \widehat{𝒆}+\widehat{𝒆}^{\prime} 𝑷 _ {𝑹} \widehat{𝑿}\left(\widehat{𝑿}^{\prime} \widehat{𝑿}-\widehat{𝑿}^{\prime} 𝑷 _ {𝑹} \widehat{𝑿}\right)^{-1} \widehat{𝑿}^{\prime} 𝑷 _ {𝑹} \widehat{𝒆}}{\widehat{\sigma}^{2}} \cr
    & =\frac{\widehat{𝒆}^{\prime} 𝑷 \widehat{𝒆}-\widehat{𝒆}^{\prime} 𝑷 _ {a} \widehat{𝒆}+\widehat{𝒆}^{\prime} 𝑷 _ {a} 𝑿\left(𝑿^{\prime} 𝑷 _ {a} 𝑿\right)^{-1} 𝑿^{\prime} 𝑷 _ {a} \widehat{𝒆}}{\widehat{\sigma}^{2}} \cr
    & =\frac{\widehat{𝒆}^{\prime} 𝑷 \widehat{𝒆}-\widetilde{𝒆}^{\prime} 𝑷 _ {a} \widetilde{𝒆}}{\widehat{\sigma}^{2}} \cr
    & =C^{\ast}
    \end{aligned}
$$

as claimed.

We next establish the asymptotic distribution. Since $𝒁 _ {a}$ is a subset of $𝒁, 𝑷 𝑴 _ {a}=𝑴 _ {a} 𝑷$, thus $𝑷 𝑹=𝑹$ and $𝑹^{\prime} 𝑿=𝑹^{\prime} \widehat{𝑿}$. Consequently

$$
    \begin{aligned}
    \frac{1}{\sqrt{n}} 𝑹^{\prime} \widehat{𝒆} & =\frac{1}{\sqrt{n}} 𝑹^{\prime}(𝒀-𝑿 \widehat{\boldsymbol{\beta}}) \cr
    & =\frac{1}{\sqrt{n}} 𝑹^{\prime}\left(𝑰 _ {n}-𝑿\left(\widehat{𝑿}^{\prime} \widehat{𝑿}\right)^{-1} \widehat{𝑿}^{\prime}\right) 𝒆 \cr
    & =\frac{1}{\sqrt{n}} 𝑹^{\prime}\left(𝑰 _ {n}-\widehat{𝑿}\left(\widehat{𝑿}^{\prime} \widehat{𝑿}\right)^{-1} \widehat{𝑿}^{\prime}\right) 𝒆 \cr
    & \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {2}\right)
    \end{aligned}
$$

where

$$
    𝑽 _ {2}=\mathop{\mathrm{plim}}\nolimits _ {n \rightarrow \infty}\left(\frac{1}{n} 𝑹^{\prime} 𝑹-\frac{1}{n} 𝑹^{\prime} \widehat{𝑿}\left(\frac{1}{n} \widehat{𝑿}^{\prime} \widehat{𝑿}\right)^{-1} \frac{1}{n} \widehat{𝑿}^{\prime} 𝑹\right) .
$$

It follows that $N=C^{\ast} \xrightarrow[d]{ } \chi _ {\ell _ {b}}^{2}$ as claimed. Since $C=C^{\ast}+o _ {p}(1)$ it has the same limiting distribution.

**Note (printed slip).** In the second part of the proof, the display for $n^{-1/2}𝑹'\widehat{𝒆}$ prints $\mathrm{N}(0, 𝑽 _ 2)$ without the variance factor $\sigma^2$; read $\mathrm{N}(0, \sigma^2 𝑽 _ 2)$ (the factor $\sigma^2$ cancels with $\widehat{\sigma}^2$ in the denominator of $N$).

**Note (addendum).** Mathematical completion: **Critical omitted subset-identification hypothesis**: In addition to `Assumption 12.2` and $𝔼[e^{2} \mid Z] = \sigma^{2}$, `Theorem 12.17` requires **full-rank relevance of the maintained instrument subset $Z _ {a}$**, namely $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {a}X^{\prime}]) = k$ (requiring $\ell _ {a} \ge k$; `Assumption 12.2` only assumes $\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}]) = k$ for the full vector $Z$)! Counterexample if $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {a}X^{\prime}]) = k$ is omitted: take $k = 1, \ell _ {a} = 2, \ell _ {b} = 1$, orthonormal $Z = (Z _ {a1}, Z _ {a2}, Z _ {b})^{\prime}$ with $𝔼[ZZ^{\prime}] = 𝑰 _ {3}$, $𝔼[Z _ {a}X] = (0, 0)^{\prime}$, and $𝔼[Z _ {b}X] = 1$; then `Assumption 12.2` holds ($\mathop{\mathrm{rank}}\nolimits(𝔼[ZX]) = 1$), yet $𝑹 = 𝒁 _ {b}$, $\mathop{\mathrm{plim}}\nolimits n^{-1}𝑹^{\prime}𝑹 = 1$, $\mathop{\mathrm{plim}}\nolimits n^{-1}𝑹^{\prime}\widehat{𝑿} = 1$, and $\mathop{\mathrm{plim}}\nolimits n^{-1}\widehat{𝑿}^{\prime}\widehat{𝑿} = 1$, making $𝑽 _ {2} = 1 - 1\cdot 1^{-1}\cdot 1 = 0$ identically singular and $\widetilde{\beta} _ {2\mathrm{sls}}$ unidentified! Complete verification under $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {a}X^{\prime}]) = k$ and $\ell _ {b} \ge 1$: (1) *Exact algebraic steps for* $N = C^{\ast}$ (requiring sample $𝒁^{\prime}𝒁 \gt 0$, $𝑿^{\prime}𝑷 _ {a}𝑿 \gt 0$, and $\widehat{\sigma}^{2} \gt 0$): Applying `Result (A.6 Woodbury matrix identity)` $(𝑨 - 𝑼𝑫^{-1}𝑽)^{-1} = 𝑨^{-1} + 𝑨^{-1}𝑼(𝑫 - 𝑽𝑨^{-1}𝑼)^{-1}𝑽𝑨^{-1}$ to $𝑨 = 𝑹^{\prime}𝑹$, $𝑼 = 𝑹^{\prime}\widehat{𝑿}$, $𝑫 = \widehat{𝑿}^{\prime}\widehat{𝑿}$, $𝑽 = \widehat{𝑿}^{\prime}𝑹$ yields the first line of the display for $N$. Next, using $𝑷 _ {𝑹}\widehat{𝑿} = 𝑷 _ {𝑹}𝑿$ and $𝑿^{\prime}(𝑷 _ {a} + 𝑷 _ {𝑹})\widehat{𝒆} = 𝑿^{\prime}𝑷\widehat{𝒆} = 0 \implies 𝑿^{\prime}𝑷 _ {𝑹}\widehat{𝒆} = -𝑿^{\prime}𝑷 _ {a}\widehat{𝒆}$, together with $\widetilde{𝒆} = 𝒀 - 𝑿(𝑿^{\prime}𝑷 _ {a}𝑿)^{-1}𝑿^{\prime}𝑷 _ {a}(𝑿\widehat{\beta} + \widehat{𝒆}) = (𝑰 _ {n} - 𝑿(𝑿^{\prime}𝑷 _ {a}𝑿)^{-1}𝑿^{\prime}𝑷 _ {a})\widehat{𝒆}$, every step of $N = C^{\ast}$ holds identically. (2) *Proof that* $𝑽 _ {2} \gt 0$, $N \xrightarrow{d} \chi _ {\ell _ {b}}^{2}$*, and* $C = C^{\ast} + o _ {p}(1)$: Orthonormalize without loss of generality so $𝔼[Z _ {a}Z _ {a}^{\prime}] = 𝑰 _ {\ell _ {a}}$, $𝔼[\widetilde{Z} _ {b}\widetilde{Z} _ {b}^{\prime}] = 𝑰 _ {\ell _ {b}}$, and $𝔼[Z _ {a}\widetilde{Z} _ {b}^{\prime}] = 0$, with $𝑸 _ {a} := 𝔼[Z _ {a}X^{\prime}]$ ($\mathop{\mathrm{rank}}\nolimits(𝑸 _ {a}) = k \implies 𝑸 _ {a}^{\prime}𝑸 _ {a} \gt 0$) and $𝑸 _ {b} := 𝔼[\widetilde{Z} _ {b}X^{\prime}]$. By `Result (A.6 Woodbury matrix identity)`, $𝑽 _ {2} = 𝑰 _ {\ell _ {b}} - 𝑸 _ {b}(𝑸 _ {a}^{\prime}𝑸 _ {a} + 𝑸 _ {b}^{\prime}𝑸 _ {b})^{-1}𝑸 _ {b}^{\prime} = \big(𝑰 _ {\ell _ {b}} + 𝑸 _ {b}(𝑸 _ {a}^{\prime}𝑸 _ {a})^{-1}𝑸 _ {b}^{\prime}\big)^{-1} \gt 0$! Under $ℍ _ {0}$ and $𝔼[e^{2} \mid Z] = \sigma^{2} \gt 0$, $n^{-1/2}𝑹^{\prime}\widehat{𝒆} = (𝑰 _ {\ell _ {b}}, -𝑸 _ {b}(𝑸^{\prime}𝑸)^{-1}𝑸^{\prime})n^{-1/2}(\widetilde{𝒁} _ {b}, 𝒁)^{\prime}𝒆 + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, \sigma^{2}𝑽 _ {2})$ (Newey (1985, Proposition 2)), so $N = C^{\ast} \xrightarrow{d} \chi _ {\ell _ {b}}^{2}$ (`Theorem 5.3`). Finally, under $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {a}) = k$ and $ℍ _ {0}$, `Theorem 12.1` and `Theorem 12.3` applied to $Z _ {a}$ give $\widetilde{\beta} _ {2\mathrm{sls}} \xrightarrow{p} \beta$ and $\widetilde{\sigma}^{2} \xrightarrow{p} \sigma^{2}$, while $S _ {a} = O _ {p}(1)$ (`Theorem 12.16` if $\ell _ {a} \gt k$, or $S _ {a} \equiv 0$ if $\ell _ {a} = k$), so $C - C^{\ast} = S _ {a}(\widetilde{\sigma}^{2}/\widehat{\sigma}^{2} - 1) = O _ {p}(1)\cdot o _ {p}(1) = o _ {p}(1)$.

**Note.** The two-part proof (Woodbury matrix identity for $N = C^\ast$ followed by the asymptotic distribution) appears at the end of Section 12.32. Section 12.32 Subset OverIdentification Tests. Source passage: Ch_12/Ch_12.md, lines 2329-2329; proof lines 2337-2390; manuscript p. 380.

**Note (references).** (1) Newey, Whitney K. (1985): “Generalized method of moments specification testing,” *Journal of Econometrics*, 29, 229-256. · [DOI 10.1016/0304-4076(85)90154-x](https://doi.org/10.1016/0304-4076%2885%2990154-x)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/EndogeneityAndOveridentification.lean#L3562-L5063)

---

### Procedure (12.33 recentered bootstrap Sargan overidentification test)

**Depends on:** Procedure (12.23 pairs bootstrap for 2SLS), Definition (12.31 Sargan and Basmann overidentification test statistics)

**Statement.**
For the 2SLS estimator the standard overidentification test is based on the Sargan statistic

$$
    \begin{aligned}
    & S=n \frac{\widehat{𝒆}^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆}}{\widehat{𝒆}^{\prime} \widehat{𝒆}} \cr
    & \widehat{𝒆}=𝒀-𝑿 \widehat{\beta} _ {2 \mathrm{sls}} .
    \end{aligned}
$$

The recentered bootstrap analog is

$$
    \begin{aligned}
    S^{\ast \ast} & =n \frac{\left(\widehat{𝒆}^{\ast \prime} 𝒁^{\ast}-𝒁^{\prime} \widehat{𝒆}\right)\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1}\left(𝒁^{\ast \prime} \widehat{𝒆}^{\ast}-𝒁^{\prime} \widehat{𝒆}\right)}{\widehat{𝒆}^{\ast \prime} \widehat{𝒆}^{\ast}} \cr
    \widehat{𝒆}^{\ast} & =𝒀^{\ast}-𝑿^{\ast} \widehat{\beta} _ {2 \mathrm{sls}}^{\ast} .
    \end{aligned}
$$

On each bootstrap sample $S^{\ast \ast}(b)$ is calculated and stored. The bootstrap p-value is

$$
    p^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace S^{\ast \ast}(b)\gt S\right\rbrace .
$$

This bootstrap p-value is valid because the statistic $S^{\ast \ast}$ satisfies the overidentified moment conditions.

**Note (addendum).** Mathematical completion: Two remarkable asymptotic properties govern the recentered bootstrap Sargan test $S^{\ast\ast}$ ($\ell \gt k$, `Assumption 12.2`): (1) *First-order conditional bootstrap validity EVEN UNDER CONDITIONAL HETEROSKEDASTICITY*: Without loss of generality set $𝑸 _ {ZZ} = 𝑰 _ {\ell}$ and $𝑸 := 𝔼[ZX^{\prime}]$. As shown under `Theorem 12.16`, under general heteroskedasticity $\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0$ (without assuming $𝔼[e^{2} \mid Z] = \sigma^{2}$!), the sample Sargan statistic converges to the non-pivotal weighted chi-square law $S \xrightarrow{d} \sigma^{-2}\xi^{\prime}𝑴 _ {𝑸}\xi$ where $\xi \sim \mathrm{N}(0, \Omega)$, $\sigma^{2} = 𝔼[e^{2}] \gt 0$, and $𝑴 _ {𝑸} = 𝑰 _ {\ell} - 𝑸(𝑸^{\prime}𝑸)^{-1}𝑸^{\prime}$. In the bootstrap sample, substituting $\widehat{𝒆}^{\ast} = 𝒆^{\ast} - 𝑿^{\ast}(\widehat{\beta} _ {2\mathrm{sls}}^{\ast} - \widehat{\beta} _ {2\mathrm{sls}})$ and invoking (12.45)–(12.47) of `Theorem 12.8` gives $n^{-1/2}(𝒁^{\ast\prime}\widehat{𝒆}^{\ast} - 𝒁^{\prime}\widehat{𝒆}) = n^{-1/2}(𝒁^{\ast\prime}𝒆^{\ast} - 𝒁^{\prime}\widehat{𝒆}) - (n^{-1}𝒁^{\ast\prime}𝑿^{\ast})\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}}^{\ast} - \widehat{\beta} _ {2\mathrm{sls}}) \xrightarrow{d^{\ast}} 𝑴 _ {𝑸}\xi^{\ast}$ with $\xi^{\ast} \sim \mathrm{N}(0, \Omega)$, while $n^{-1}\widehat{𝒆}^{\ast\prime}\widehat{𝒆}^{\ast} \xrightarrow{p^{\ast}} \sigma^{2}$! Hence $S^{\ast\ast} \xrightarrow{d^{\ast}} \sigma^{-2}\xi^{\ast\prime}𝑴 _ {𝑸}\xi^{\ast}$ replicates the *exact* first-order null distribution of $S$ even under arbitrary conditional heteroskedasticity (so as $n, B \to \infty$, $ℙ(p^{\ast} \le \alpha \mid ℍ _ {0}) \to \alpha$ by Polya's theorem since $\sigma^{-2}\xi^{\prime}𝑴 _ {𝑸}\xi$ has a continuous CDF for $\ell - k \ge 1$)! Conversely, omitting the recentering $-𝒁^{\prime}\widehat{𝒆}$ adds the $O _ {p}(1)$ drift $n^{-1/2}𝒁^{\prime}\widehat{𝒆}$ to $𝑴 _ {𝑸}\xi^{\ast}$, causing the uncentered bootstrap statistic to over-accept inconsistently (`Section 13.23`; Brown and Newey (2002, Section 3)). (2) *Hall–Horowitz second-order refinement*: For an $O(n^{-1})$ Edgeworth refinement under conditional homoskedasticity (or for the asymptotically pivotal two-step GMM $J$ statistic), Hall and Horowitz (1996, Theorem 3) replace $\widehat{\beta} _ {2\mathrm{sls}}^{\ast}$ inside $\widehat{𝒆}^{\ast}$ with the recentered estimator $\widehat{\beta} _ {2\mathrm{sls}}^{\ast\ast}$ from `Definition (12.23 Hall-Horowitz recentered bootstrap 2SLS estimator)` so that $𝑿^{\ast\prime}𝒁^{\ast}(𝒁^{\ast\prime}𝒁^{\ast})^{-1}(𝒁^{\ast\prime}\widehat{𝒆}^{\ast\ast} - 𝒁^{\prime}\widehat{𝒆}) = 0$ holds *identically* in every bootstrap sample without the $O _ {p^{\ast}}(n^{-1/2})$ remainder from (12.47).

**Note.** Defines the moment-recentered bootstrap Sargan statistic $S^{\ast\ast}$ and bootstrap p-value $p^\ast = B^{-1}\sum _ {b=1}^B \mathbb{1}\lbrace S^{\ast\ast}(b) \gt S\rbrace$. Section 12.33 Bootstrap Overidentification Tests. Source passage: Ch_12/Ch_12.md, lines 2396-2420; manuscript p. 382.

**Note (references).** (1) Brown, Bryan W. and Whitney K. Newey (2002): “Generalized method of moments, efficient bootstrapping, and improved inference,” *Journal of Business and Economic Statistics*, 20, 507-517. · [DOI 10.1198/073500102288618649](https://doi.org/10.1198/073500102288618649) (2) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimation,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849)

---

[Previous part](part_10.md) · [Next part](part_12.md)
