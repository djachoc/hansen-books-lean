[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Theorem 18.8

**Depends on:** Definition (18.3 empirical distribution function), Definition (18.6 stochastic process), Definition (18.6 normalized empirical distribution function), Definition 18.6, Definition 18.7, Theorem 18.3, Definition (18.6 bracketing integral), Theorem 18.4, Example (18.4 EDF bracketing and covering numbers), Theorem 8.3, Theorem 8.5

**Regime.** i.i.d. scalar observations X_i with arbitrary distribution function F(theta); no continuity or moment condition

**Delivers.** convergence in distribution of the empirical process nu_n = sqrt(n)*(F_n - F) to a mean-zero Gaussian process with covariance F(theta_1 wedge theta_2) - F(theta_1)*F(theta_2)

**Statement.**
**Theorem 18.8 Donsker**. If $X _ {i}$ are i.i.d. with distribution function $F(\theta)$ then $\nu _ {n} \xrightarrow[d]{ } \nu$ where $\nu$ is a stochastic process whose marginal distributions are $\nu(\theta) \sim \mathrm{N}(0, F(\theta)(1-F(\theta)))$ with covariance function

$$
    𝔼\left[\nu\left(\theta _ {1}\right) \nu\left(\theta _ {2}\right)\right]=F\left(\theta _ {1} \wedge \theta _ {2}\right)-F\left(\theta _ {1}\right) F\left(\theta _ {2}\right) .
$$

**Referenced equations:**

$$
    \nu _ {n}(\theta)=\sqrt{n}\left(F _ {n}(\theta)-F(\theta)\right) . \qquad (18.5)
$$

**Proof.**
First, we verify Condition 1 of Theorem 18.3. For any $\theta$

$$
    \nu _ {n}(\theta)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\left(\mathbb{1}\left\lbrace X _ {i} \leq \theta\right\rbrace-𝔼\left[\mathbb{1}\left\lbrace X _ {i} \leq \theta\right\rbrace\right]\right)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} U _ {i}
$$

where $U _ {i}$ is i.i.d., mean zero, and has variance $F(\theta)(1-F(\theta))$. By the CLT

$$
    \nu _ {n}(\theta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, F(\theta)(1-F(\theta))) \text {. }
$$

For any pair of points $\left(\theta _ {1}, \theta _ {2}\right)$.

$$
    \binom{\nu _ {n}\left(\theta _ {1}\right)}{\nu _ {n}\left(\theta _ {2}\right)}=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\binom{\left(\mathbb{1}\left\lbrace X _ {i} \leq \theta _ {1}\right\rbrace-F\left(\theta _ {1}\right)\right)}{\left(\mathbb{1}\left\lbrace X _ {i} \leq \theta _ {2}\right\rbrace-F\left(\theta _ {2}\right)\right)}=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} U _ {i}
$$

where $U _ {i}$ is i.i.d., mean zero, and has covariance matrix

$$
    𝔼\left[U _ {i} U _ {i}^{\prime}\right]=\left(\begin{array}{cc}
    F\left(\theta _ {1}\right)\left(1-F\left(\theta _ {1}\right)\right) & F\left(\theta _ {1} \wedge \theta _ {2}\right)-F\left(\theta _ {1}\right) F\left(\theta _ {2}\right) \cr
    F\left(\theta _ {1} \wedge \theta _ {2}\right)-F\left(\theta _ {1}\right) F\left(\theta _ {2}\right) & F\left(\theta _ {2}\right)\left(1-F\left(\theta _ {2}\right)\right)
    \end{array}\right) .
$$

Thus by the multivariate CLT

$$
    \binom{\nu _ {n}\left(\theta _ {1}\right)}{\nu _ {n}\left(\theta _ {2}\right)} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0,\left(\begin{array}{cc}
    F\left(\theta _ {1}\right)\left(1-F\left(\theta _ {1}\right)\right) & F\left(\theta _ {1} \wedge \theta _ {2}\right)-F\left(\theta _ {1}\right) F\left(\theta _ {2}\right) \cr
    F\left(\theta _ {1} \wedge \theta _ {2}\right)-F\left(\theta _ {1}\right) F\left(\theta _ {2}\right) & F\left(\theta _ {2}\right)\left(1-F\left(\theta _ {2}\right)\right)
    \end{array}\right)\right) .
$$

This extends to any set of points $\left(\theta _ {1}, \theta _ {2}, \ldots, \theta _ {m}\right)$. Hence Condition 1 is satisfied.

Second, we verify Condition 2 of Theorem 18.3 (asymptotic equicontinuity). From the discussion at the end of Section 18.4 we know that for any distribution function $F(\theta)$ the bracketing numbers satisfy the polynomial rate $N _ {[]}\left(\epsilon, L _ {2}\right) \leq 2 \epsilon^{-2}$. Thus the bracketing integral is finite. By Theorem 18.4, $\nu _ {n}(\theta)$ is asymptotically equicontinuous. This establishes Donsker's theorem.

**Note (addendum).** Mathematical completion: (1) *Uniqueness and Gaussian law of the limit process*: Marginal normality $\nu(\theta) \sim \mathrm{N}(0, F(\theta)(1 - F(\theta)))$ and pairwise covariances alone do not uniquely specify a stochastic process unless $\nu$ is stated to be a **mean-zero Gaussian process**—that is, every finite-dimensional vector $(\nu(\theta _ {1}), \dots, \nu(\theta _ {m}))$ is jointly multivariate normal (interpreting $\mathrm{N}(0, 0)$ as the point mass $\delta _ {0}$ wherever $F(\theta) \in \lbrace0, 1\rbrace$)—realized as a tight Borel random element $\nu = B \circ F$ in $(\ell^{\infty}(ℝ), \rho)$, where $B$ is a standard Brownian bridge on $[0, 1]$ (`Definition (18.8 Brownian bridge)`), with weak convergence understood via outer expectation (Definition 18.6; compare van der Vaart (1998, Theorem 19.3), Billingsley (1999, Theorem 14.3), and the bootstrap counterpart in Kosorok (2008, Theorem 10.4) and `hansen_2022_econometrics :: Definition (10.9 bootstrap distribution)`). (2) *Completing the proof steps*: In the first part, $\mathbb{1}\lbrace X _ {i} \le \theta _ {1}\rbrace\mathbb{1}\lbrace X _ {i} \le \theta _ {2}\rbrace = \mathbb{1}\lbrace X _ {i} \le \theta _ {1} \wedge \theta _ {2}\rbrace$ has expectation $F(\theta _ {1} \wedge \theta _ {2})$, so expanding $𝔼[(\mathbb{1}\lbrace X _ {i} \le \theta _ {1}\rbrace - F(\theta _ {1}))(\mathbb{1}\lbrace X _ {i} \le \theta _ {2}\rbrace - F(\theta _ {2}))]$ gives $F(\theta _ {1} \wedge \theta _ {2}) - F(\theta _ {1})F(\theta _ {2})$. For any $m$ points $(\theta _ {1}, \dots, \theta _ {m}) \in ℝ^{m}$, the i.i.d. bounded vectors $U _ {i} = (\mathbb{1}\lbrace X _ {i} \le \theta _ {1}\rbrace - F(\theta _ {1}), \dots, \mathbb{1}\lbrace X _ {i} \le \theta _ {m}\rbrace - F(\theta _ {m}))^{\prime}$ satisfy $𝔼[U _ {i}] = 0$ and $𝔼\Vert U _ {i}\Vert^{2} \le m \lt \infty$ with positive semidefinite covariance matrix $\Sigma _ {jk} = F(\theta _ {j} \wedge \theta _ {k}) - F(\theta _ {j})F(\theta _ {k})$; for every $𝒂 \in ℝ^{m}$, $n^{-1/2}\sum _ {i=1}^{n}𝒂^{\prime}U _ {i} \xrightarrow{d} \mathrm{N}(0, 𝒂^{\prime}\boldsymbol{\Sigma}𝒂)$ by Theorem 8.3 when $𝒂^{\prime}\boldsymbol{\Sigma}𝒂 \gt 0$ (and equals ${0}$ a.s. when $𝒂^{\prime}\boldsymbol{\Sigma}𝒂 = 0$), so the Cramér-Wold device (`Theorem 8.4`) gives finite-dimensional convergence to $\mathrm{N} _ {m}(𝟎, \boldsymbol{\Sigma})$. In the second part, for general $F$ (possibly with atoms) the corrected strict-upper-indicator brackets in `Example (18.4 EDF bracketing and covering numbers)` satisfy $0 \le \ell _ {j} \le u _ {j} \le 1$ (hence $\ell _ {j}, u _ {j} \in L _ {2}(F){}$) and $N _ {[]}(\epsilon, L _ {2}(F)) \le \lceil \epsilon^{-2} \rceil \le 2\epsilon^{-2}$ for $\epsilon \in (0, 1]$, giving $J _ {[]}(1, L _ {2}) \lt \infty$; Theorem 18.4 then yields asymptotic equicontinuity with respect to the intrinsic semimetric $d _ {2}(\theta _ {1}, \theta _ {2}) = \vert F(\theta _ {1}) - F(\theta _ {2})\vert^{1/2}$, under which $(ℝ, d _ {2})$ is totally bounded since $F(ℝ) \subset [0, 1]$, and the totally-bounded-semimetric form of Theorem 18.3 yields $\nu _ {n} \rightsquigarrow \nu$ in $(\ell^{\infty}(ℝ), \rho)$.

**Note.** The two-part derivation immediately preceding the theorem verifies Conditions 1 and 2 of Theorem 18.3 using the multivariate CLT, the EDF bracketing bound from Section 18.4, and Theorem 18.4. Section 18.8 Donsker's Theorem. Source passage: Ch_18/Ch_18.md, lines 381-385; proof lines 341-379; manuscript p. 368.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch18/DonskerAndKS.lean#L233-L335). Also: [`theorem_18_8_weakConvergesOuter_congr_ae`](../../../lean/Hansen_PSE/Ch18/DonskerAndKS.lean#L337-L349), [`theorem_18_8_of_aemeasurable`](../../../lean/Hansen_PSE/Ch18/DonskerAndKS.lean#L351-L382)
