[Econometrics: records](../README.md) / [`ch24`](../ch24.md) / part 3 of 3

### Definition (24.8 quantile regression covariance matrix estimators)

**Depends on:** Definition (24.6 quantile regression estimator), Definition (24.7 quantile regression error density), Definition (24.7 quantile independence)

**Statement.**
There are multiple methods to estimate the asymptotic covariance matrix $𝑽 _ {\tau}$. The easiest is based on the quantile independence assumption, leading to

$$
    \begin{aligned}
    \widehat{𝑽} _ {\tau}^{0} & =\tau(1-\tau) \widehat{f} _ {\tau}(0)^{-2} \widehat{𝑸}^{-1} \cr
    \widehat{𝑸} & =\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} .
    \end{aligned}
$$

where $\widehat{f} _ {\tau}(0)^{-2}$ is a nonparametric estimator of $f _ {\tau}(0)^{-2}$. For the latter there are several proposed methods. One uses a difference in the distribution function of $Y$. A second uses a nonparametric estimator of $f _ {\tau}(0)$.

An estimator of $𝑽 _ {\tau}^{c}$ assuming correct specification is

$$
    \widehat{𝑽} _ {\tau}^{c}=\tau(1-\tau) \widehat{𝑸} _ {\tau}^{-1} \widehat{𝑸} \widehat{𝑸} _ {\tau}^{-1}
$$

where $\widehat{𝑸} _ {\tau}$ is a nonparametric estimator of $𝑸 _ {\tau}$. A feasible choice given a bandwidth $h$ is

$$
    \widehat{𝑸} _ {\tau}=\frac{1}{2 n h} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mathbb{1}\left\lbrace\left\vert\widehat{e} _ {i}\right\vert\lt h\right\rbrace .
$$

An estimator of $𝑽 _ {\tau}$ allowing misspecification is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\tau} &=\widehat{𝑸} _ {\tau}^{-1} \widehat{\Omega} _ {\tau} \widehat{𝑸} _ {\tau}^{-1} \cr
    \widehat{\Omega} _ {\tau} &=\frac{1}{h} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\psi} _ {i \tau}^{2} \cr
    \widehat{\psi} _ {i \tau} &=\tau-\mathbb{1}\left\lbrace Y _ {i}\lt X _ {i}^{\prime} \widehat{\beta} _ {\tau}\right\rbrace .
    \end{aligned}
$$

**Note (printed slip).** The display for the misspecification-robust estimator prints $\text{"}\widehat{\Omega} _ {\tau}=\frac{1}{h} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\psi} _ {i \tau}^{2}$"; read $\text{"}\frac{1}{n}$" in place of $\text{"}\frac{1}{h}$", as $\Omega _ {\tau}=𝔼[X X^{\prime}\psi _ {\tau}^{2}]$ involves no kernel bandwidth.

**Note (addendum).** Mathematical completion (PSD structure and consistency rates for Powell's sandwich estimator): Both $\widehat{𝑸} _ {\tau} \ge 0$ and (correcting $\frac{1}{h}$ to $\frac{1}{n}$) $\widehat{\Omega} _ {\tau} = n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\widehat{\psi} _ {i\tau}^{2} \ge 0$ are symmetric positive semidefinite, with $\widehat{𝑸} _ {\tau}$ nonsingular w.p.a. 1 whenever $\widehat{𝑸} _ {\tau} \xrightarrow{p} 𝑸 _ {\tau} \gt 0$. Under `Theorem 24.4` plus $𝔼\Vert X\Vert^{4} \lt \infty$, write Powell's (1991) rectangular-kernel Hessian estimator with bandwidth $h = h _ {n} \gt 0$ as $\widehat{𝑸} _ {\tau} = \widetilde{𝑸} _ {\tau} + (\widehat{𝑸} _ {\tau} - \widetilde{𝑸} _ {\tau})$ where $\widetilde{𝑸} _ {\tau} := (2nh _ {n})^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\mathbb{1}\lbrace\vert e _ {i}\vert \lt h _ {n}\rbrace$. First, as $h _ {n} \to 0$, continuity of $u \mapsto f _ {\tau}(u \mid X) \le D$ at ${0}$ and DCT give $𝔼[\widetilde{𝑸} _ {\tau}] = 𝔼\bigl[XX^{\prime}(2h _ {n})^{-1}\int _ {-h _ {n}}^{h _ {n}}f _ {\tau}(u \mid X)\thinspace du\bigr] \to 𝑸 _ {\tau}$, while $\mathop{\mathrm{var}}\nolimits(\widetilde{Q} _ {\tau,j\ell}) \le (4nh _ {n}^{2})^{-1}𝔼[\Vert X\Vert^{4}ℙ[\vert e\vert \lt h _ {n} \mid X]] \le D𝔼\Vert X\Vert^{4}/(2nh _ {n}) \to 0$ whenever $nh _ {n} \to \infty$, so $\widetilde{𝑸} _ {\tau} \xrightarrow{p} 𝑸 _ {\tau}$. Second, since $\vert\mathbb{1}\lbrace\vert\widehat{e} _ {i}\vert \lt h _ {n}\rbrace - \mathbb{1}\lbrace\vert e _ {i}\vert \lt h _ {n}\rbrace\vert \le \mathbb{1}\bigl\lbrace\bigl\vert\vert e _ {i}\vert - h _ {n}\bigr\vert \le \Vert X _ {i}\Vert\Vert\widehat{\beta} _ {\tau} - \beta _ {\tau}\Vert\bigr\rbrace$ and $\Vert\widehat{\beta} _ {\tau} - \beta _ {\tau}\Vert = O _ {p}(n^{-1/2})$, on $\lbrace\Vert\widehat{\beta} _ {\tau} - \beta _ {\tau}\Vert \le Mn^{-1/2}\rbrace$ Markov's inequality bounds $\Vert\widehat{𝑸} _ {\tau} - \widetilde{𝑸} _ {\tau}\Vert$ in expectation by $(2h _ {n})^{-1}𝔼[\Vert X\Vert^{2}\cdot 4DMn^{-1/2}\Vert X\Vert] = 2DM𝔼\Vert X\Vert^{3}/(\sqrt{n}h _ {n}) \to 0$ under $h _ {n} \to 0$ and $nh _ {n}^{2} \to \infty$ (Powell (1991); compare Newey and McFadden (1994, Theorem 7.4)); using VC-subgraph maximal inequalities on $\lbrace\mathbb{1}\lbrace\vert Y - X^{\prime}\beta\vert \lt h\rbrace\rbrace$ and the interval-width identity $(2h _ {n})^{-1}\int _ {-h _ {n}+X^{\prime}b}^{h _ {n}+X^{\prime}b}f _ {\tau}(u \mid X)\thinspace du \to f _ {\tau}(0 \mid X)$ as $h _ {n}, \Vert b\Vert \to 0$ relaxes the rate to $h _ {n} \to 0$ and $nh _ {n}/\log n \to \infty$ (Kato (2012, Theorem 1)). Finally, under $𝔼\Vert X\Vert^{2} \lt \infty$ and $ℙ[e = 0 \mid X] = 0$ a.s., $\vert\widehat{\psi} _ {i\tau}^{2} - \psi _ {i\tau}^{2}\vert \le 2\mathbb{1}\lbrace\vert e _ {i}\vert \le \Vert X _ {i}\Vert\Vert\widehat{\beta} _ {\tau} - \beta _ {\tau}\Vert\rbrace$ yields $\widehat{\Omega} _ {\tau} \xrightarrow{p} \Omega _ {\tau}$, so `Theorem 6.6` gives $\widehat{𝑽} _ {\tau} \xrightarrow{p} 𝑽 _ {\tau}$ and (under correct specification) $\widehat{𝑽} _ {\tau}^{c} \xrightarrow{p} 𝑽 _ {\tau}^{c}$.

**Note.** Here $\widehat{e} _ {i}$ in $\widehat{𝑸} _ {\tau}$ denotes the quantile regression residual $\widehat{e} _ {i}(\tau)=Y _ {i}-X _ {i}^{\prime}\widehat{\beta} _ {\tau}$. Section 24.8 Covariance Matrix Estimation. Source passage: Ch_24/Ch_24.md, lines 372-403; manuscript p. 799-800.

**Note (references).** (1) Kato, Kengo (2012): “Asymptotic normality of Powell's kernel estimator,” *Annals of the Institute of Statistical Mathematics*, 64, 255-273. · [DOI 10.1007/s10463-010-0310-9](https://doi.org/10.1007/s10463-010-0310-9) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) Powell, James L. (1991): “Estimation of monotonic regression models under quantile restrictions,” in William A. Barnett, James Powell, and George Tauchen (editors) *Nonparametric and Semiparametric Methods in Econometrics and Statistics*, Cambridge University Press. · [ISBN 0-521-37090-6](https://openlibrary.org/isbn/0521370906)

---

### Definition (24.9 cluster-robust quantile regression covariance estimator)

**Depends on:** Definition (24.8 quantile regression covariance matrix estimators)

**Statement.**
Under clustered dependence the asymptotic covariance matrix changes. In the formula $𝑽 _ {\tau}=𝑸 _ {\tau}^{-1} \Omega _ {\tau} 𝑸 _ {\tau}^{-1}$ the matrix $𝑸 _ {\tau}$ is unaltered but $\Omega _ {\tau}$ changes to

$$
    \Omega _ {\tau}^{\text {cluster }}=\lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {g=1}^{G} 𝔼\left[\left(\sum _ {\ell=1}^{n _ {g}} X _ {\ell g} \psi _ {\ell g \tau}\right)\left(\sum _ {\ell=1}^{n _ {g}} X _ {\ell g} \psi _ {\ell g \tau}\right)^{\prime}\right] .
$$

This can be estimated as

$$
    \widehat{\Omega} _ {\tau}^{\text {cluster }}=\frac{1}{n} \sum _ {g=1}^{G}\left[\left(\sum _ {\ell=1}^{n _ {g}} X _ {\ell g} \widehat{\psi} _ {\ell g \tau}\right)\left(\sum _ {\ell=1}^{n _ {g}} X _ {\ell g} \widehat{\psi} _ {\ell g \tau}\right)^{\prime}\right] .
$$

This leads to the cluster-robust asymptotic covariance matrix estimator $\widehat{𝑽} _ {\tau}^{\text {cluster }}=\widehat{𝑸} _ {\tau}^{-1} \widehat{\Omega} _ {\tau}^{\text {cluster }} \widehat{𝑸} _ {\tau}^{-1}$.

**Note (addendum).** Mathematical completion: Formally, $n = \sum _ {g=1}^{G}n _ {g}$ observations are partitioned into $G$ mutually independent clusters with unrestricted within-cluster dependence. Writing $s _ {g\tau} := \sum _ {\ell=1}^{n _ {g}}X _ {\ell g}\psi _ {\ell g\tau}$ and $\widehat{s} _ {g\tau} := \sum _ {\ell=1}^{n _ {g}}X _ {\ell g}\widehat{\psi} _ {\ell g\tau}$, $\widehat{\Omega} _ {\tau}^{\text{cluster}} = n^{-1}\sum _ {g=1}^{G}\widehat{s} _ {g\tau}\widehat{s} _ {g\tau}^{\prime} \ge 0$ is always positive semidefinite with $\mathop{\mathrm{rank}}\nolimits(\widehat{\Omega} _ {\tau}^{\text{cluster}}) \le G$ ($G \ge k$ is necessary for nonsingularity). Identifying $\Omega _ {\tau}^{\text{cluster}}$ with the asymptotic variance of $n^{-1/2}\sum _ {g=1}^{G}s _ {g\tau}$ requires cluster-sum orthogonality $𝔼[s _ {g\tau}] = 0$ (e.g. identical marginal laws with $𝔼[X _ {\ell g}\psi _ {\ell g\tau}] = 0$ and $ℙ[e _ {\ell g} = 0 \mid X _ {\ell g}] = 0$), while if marginal laws vary across clusters the expected Hessian generalizes by linearity of expectation to $𝑸 _ {\tau} = \lim _ {n \to \infty} n^{-1}\sum _ {g=1}^{G}\sum _ {\ell=1}^{n _ {g}}𝔼[X _ {\ell g}X _ {\ell g}^{\prime}f _ {\ell g\tau}(0 \mid X _ {\ell g})]$; asymptotic normality and consistency $\widehat{\Omega} _ {\tau}^{\text{cluster}} \xrightarrow{p} \Omega _ {\tau}^{\text{cluster}}$ require $G \to \infty$ with non-dominating cluster sizes such as $(\max _ {1 \le g \le G} n _ {g}^{2})/n \to 0$ under uniform $L^{2+\delta}$ regressor bounds (Hansen and Lee (2019, Theorem 2) and Hansen and Lee (2019, Theorem 3); Parente and Santos Silva (2016)).

**Note.** Section 24.9 Clustered Dependence. Source passage: Ch_24/Ch_24.md, lines 415-427; manuscript p. 800.

**Note (references).** (1) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (2) Parente, Paulo M. D. C. and J. M. C. Santos Silva (2016): “Quantile regression with clustered data,” *Journal of Econometric Methods*, 5, 1-15. · [DOI 10.1515/jem-2014-0011](https://doi.org/10.1515/jem-2014-0011)

---

### Definition (24.11 quantile treatment effect and quantile regression derivative)

**Depends on:** Definition 24.2, Definition (24.4 quantile regression function)

**Statement.**
Recall that the treatment response model is $Y=h(D, X, U)$ where $Y$ is the outcome, $D$ is the treatment variable, $X$ are controls, and $U$ is an unobserved structural random error. For simplicity take the case that $D$ is binary. For concreteness let $Y$ be wage, $D$ college attendence, and $U$ unobserved ability.

In this framework, the causal effect of $D$ on $Y$ is

$$
    C(X, U)=h(1, X, U)-h(0, X, U) .
$$

In general this is heterogeneous. While the average causal effect is the expectation of this random variable, the **quantile treatment effect** is its $\tau^{th}$ conditional quantile

$$
    Q _ {\tau}(x)=ℚ _ {\tau}[C(X, U) \mid X=x] .
$$

From observational data we can estimate the quantile regression function

$$
    q _ {\tau}(d, x)=ℚ _ {\tau}[Y \mid D=d, X=x]=ℚ _ {\tau}[h(D, X, U) \mid D=d, X=x]
$$

and its implied effect of $D$ on $Y$ :

$$
    D _ {\tau}(x)=q _ {\tau}(1, x)-q _ {\tau}(0, x) .
$$

**Note (addendum).** Mathematical completion: Two structural distinctions are crucial for formalization: (1) *Overlap*: Well-posedness of both $q _ {\tau}(1, x)$ and $q _ {\tau}(0, x)$ at $X = x$ requires common support (positivity) $0 \lt ℙ[D = 1 \mid X = x] \lt 1$ for $P _ {X}$-a.e. $x$ so neither conditioning event $\lbrace D = d, X = x\rbrace$ ($d \in \lbrace0, 1\rbrace$) has conditional probability zero. (2) *Quantile of treatment effects vs difference of marginal potential-outcome quantiles*: Because $ℚ _ {\tau}$ is nonlinear, the $\tau$-quantile of individual gains $Q _ {\tau}(x) := ℚ _ {\tau}[h(1, X, U) - h(0, X, U) \mid X = x]$ defined here generally differs from the marginal quantile treatment effect $\Delta _ {\tau}(x) := ℚ _ {\tau}[h(1, X, U) \mid X = x] - ℚ _ {\tau}[h(0, X, U) \mid X = x]$ studied in Doksum (1974) and Chernozhukov and Hansen (2005); conditional independence $D \perp U \mid X$ and overlap alone suffice for $D _ {\tau}(x) = \Delta _ {\tau}(x)$, whereas equating $D _ {\tau}(x)$ to $Q _ {\tau}(x)$ additionally requires comonotonicity of $h(0, x, \cdot)$, $h(1, x, \cdot)$, and $C(x, \cdot)$ in scalar $U$ (`Assumption 24.1`; Heckman, Smith, and Clements (1997)).

**Note.** Section 24.11 Quantile Causal Effects. Source passage: Ch_24/Ch_24.md, lines 477-489, 493-503; manuscript p. 803.

**Note (references).** (1) Chernozhukov, Victor and Christian B. Hansen (2005): “An IV model of quantile treatment effects,” *Econometrica*, 73, 245-261. · [DOI 10.1111/j.1468-0262.2005.00570.x](https://doi.org/10.1111/j.1468-0262.2005.00570.x) (2) Doksum, Kjell (1974): “Empirical probability plots and statistical inference for nonlinear models in the two-sample case,” *The Annals of Statistics*, 2, 267-277. · [DOI 10.1214/aos/1176342662](https://doi.org/10.1214/aos/1176342662) (3) Heckman, James J., Jeffrey Smith, and Nancy Clements (1997): “Making the most out of programme evaluations and social experiments: Accounting for heterogeneity in programme impacts,” *The Review of Economic Studies*, 64, 487-535. · [DOI 10.2307/2971729](https://doi.org/10.2307/2971729)

---

### Assumption 24.1

**Depends on:** Definition (24.11 quantile treatment effect and quantile regression derivative)

**Regime.** binary treatment response model Y = h(D, X, U) with scalar unobserved error U, causal effect C(x, u) and response h(D, X, u) monotonically increasing in u, and D independent of U given X

**Statement.**
**Assumption 24.1 Conditions for Quantile Causal Effect**

1. The error $U$ is real valued.
2. The causal effect $C(x, u)$ is monotonically increasing in $u$.
3. The treatment response $h(D, X, u)$ is monotonically increasing in $u$.
4. Conditional on $X$ the random variables $D$ and $U$ are independent.

**Note (addendum).** Mathematical completion: Rigorous application of `Assumption 24.1` in `Theorem 24.5` additionally requires: (1) $\tau \in (0, 1)$ and overlap $0 \lt ℙ[D = 1 \mid X = x] \lt 1$ ($P _ {X}$-a.s.) so conditional quantiles given $(D = d, X = x)$ are uniquely defined for both $d \in \lbrace0, 1\rbrace$; and (2) nothing beyond the monotonicity in parts 2 and 3, with no continuity of $u \mapsto C(x, u)$ or $u \mapsto h(d, x, u)$ ($d \in \lbrace0, 1\rbrace$): left-continuity of these maps under the generalized quantile $ℚ _ {\tau}$ (or strict monotonicity together with continuous strictly increasing $F _ {U \mid X}(\cdot \mid x)$ under `Definition 24.2`) is needed only for the book's intermediate display lines that apply `Result (24.4 monotone equivariance of conditional quantiles)`, because with $q := ℚ _ {\tau}[U \mid X = x]$ every nondecreasing $\varphi : ℝ \to ℝ$ has $ℚ _ {\tau}[\varphi(U) \mid X = x] = \varphi(q)$ if $F _ {U \mid X}(q- \mid x) \lt \tau$ and $ℚ _ {\tau}[\varphi(U) \mid X = x] = \varphi(q-)$ if $F _ {U \mid X}(q- \mid x) = \tau$, and both values are additive in $\varphi$. Algebraically, since $h(1, x, u) = h(0, x, u) + C(x, u)$, nondecreasingness of $u \mapsto h(0, x, u)$ and $u \mapsto C(x, u)$ automatically implies nondecreasingness of $u \mapsto h(1, x, u)$, whereas $h(0, x, u)$ and $h(1, x, u)$ can both be strictly increasing while $C(x, u)$ is strictly decreasing (e.g., $h(0, x, u) = 2u$ and $h(1, x, u) = u + 1$ give $C(x, u) = 1 - u$).

**Note.** Subsequent commentary refers to Assumptions 24.1.2 and 24.1.3 as monotonicity conditions (noting that while a single monotonicity assumption is similar to a normalization, the two together are a substantive restriction) and to Assumption 24.1.4 as conditional independence. Section 24.11 Quantile Causal Effects. Source passage: Ch_24/Ch_24.md, lines 507-512; manuscript p. 803.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L598-L610)

---

### Theorem 24.5

**Depends on:** Result (24.4 monotone equivariance of conditional quantiles), Definition (24.11 quantile treatment effect and quantile regression derivative), Assumption 24.1

**Regime.** inherited: Assumption 24.1

**Delivers.** exact identification identity D_tau(x) = Q_tau(x) equating the conditional quantile regression difference to the quantile treatment effect

**Statement.**
**Theorem 24.5 Quantile Causal Effect** If Assumption 24.1 holds then $D _ {\tau}(x)=$ $Q _ {\tau}(x)$, the quantile regression derivative equals the quantile treatment effect.

**Proof.**
By the definition of the quantile treatment effect, monotonicity of causal effect (Assumption 24.1.2), definition of the causal effect, monotonicity of the treatment response (Assumption 24.1.3), and the definition of the quantile regression function, we find that

$$
    \begin{aligned}
    Q _ {\tau}(x) & =ℚ _ {\tau}[C(X, U) \mid X=x] \cr
    & =C\left(x, ℚ _ {\tau}[U \mid X=x]\right) \cr
    & =h\left(1, x, ℚ _ {\tau}[U \mid X=x]\right)-h\left(0, x, ℚ _ {\tau}[U \mid X=x]\right) \cr
    & =ℚ _ {\tau}[h(1, X, U) \mid X=x]-ℚ _ {\tau}[h(0, X, U) \mid X=x] \cr
    & =q _ {\tau}(1, x)-q _ {\tau}(0, x) \cr
    & =D _ {\tau}(x)
    \end{aligned}
$$

as claimed.

**Note (addendum).** Mathematical completion: Assume $\tau \in (0, 1)$, overlap $0 \lt ℙ[D = 1 \mid X = x] \lt 1$, Borel measurability of $h$, and nondecreasing functions $u \mapsto C(x, u)$ and $u \mapsto h(d, x, u)$ ($d \in \lbrace0, 1\rbrace$), with no continuity requirement, under the generalized conditional quantile $ℚ _ {\tau}[W \mid \cdot] = \inf\lbrace w \in ℝ : ℙ[W \le w \mid \cdot] \ge \tau\rbrace$ (without left-continuity the book's second and fourth equalities can fail, e.g. for $U \sim \mathrm{Uniform}[0, 1] \perp (D, X)$, $h(0, x, u) = 0$, $h(1, x, u) = \mathbb{1}\lbrace u \ge 0.5\rbrace$ at $\tau = 0.5$, although the theorem still holds there with $D _ {\tau}(x) = Q _ {\tau}(x) = 0$, while omitting part 2 of `Assumption 24.1` falsifies the theorem for $h(0, x, u) = 2u$, $h(1, x, u) = u + 1$, where $D _ {\tau}(x) = 1 - \tau \ne \tau = Q _ {\tau}(x)$ for ${\tau \ne 0.5}$). In the proof display, lines 2 and 4 apply `Result (24.4 monotone equivariance of conditional quantiles)` conditionally on $X = x$ to $u \mapsto C(x, u)$ and $u \mapsto h(d, x, u)$. Without left-continuity, lines 2–4 are replaced by the following lemma. Let $q := ℚ _ {\tau}[U \mid X = x]$ and $F := F _ {U \mid X}(\cdot \mid x)$, so $F(u) \lt \tau$ for $u \lt q$ and $F(q-) \le \tau \le F(q)$. Then every nondecreasing $\varphi : ℝ \to ℝ$ has $ℚ _ {\tau}[\varphi(U) \mid X = x] = \varphi(q)$ if $F(q-) \lt \tau$, because $ℙ[\varphi(U) \le \varphi(q) \mid X = x] \ge F(q) \ge \tau$ while for $z \lt \varphi(q)$ we have $\lbrace\varphi(U) \le z\rbrace \subset \lbrace U \lt q\rbrace$, of conditional probability $F(q-) \lt \tau$. It has $ℚ _ {\tau}[\varphi(U) \mid X = x] = \varphi(q-)$ if $F(q-) = \tau$, because $ℙ[\varphi(U) \le \varphi(q-) \mid X = x] \ge F(q-) = \tau$ while each $z \lt \varphi(q-)$ admits $u _ {0} \lt q$ with $\varphi(u _ {0}) \gt z$, so $\lbrace\varphi(U) \le z\rbrace \subset \lbrace U \lt u _ {0}\rbrace$, of conditional probability at most $F(u _ {0}) \lt \tau$. Which case applies depends only on $F$, and both values are additive in $\varphi$. With $h(1, x, \cdot) = h(0, x, \cdot) + C(x, \cdot)$ and line 5, this gives $D _ {\tau}(x) = ℚ _ {\tau}[h(1, x, U) \mid X = x] - ℚ _ {\tau}[h(0, x, U) \mid X = x] = ℚ _ {\tau}[C(x, U) \mid X = x] = Q _ {\tau}(x)$. For line 5 ($ℚ _ {\tau}[h(d, X, U) \mid X = x] = q _ {\tau}(d, x){}$), for each $d \in \lbrace0, 1\rbrace$ and $y \in ℝ$, on $\lbrace D = d, X = x\rbrace$ we have $Y = h(D, X, U) = h(d, x, U)$, and conditional independence $D \perp U \mid X$ (part 4 of `Assumption 24.1`) with $ℙ[D = d \mid X = x] \gt 0$ gives $ℙ[h(D, X, U) \le y \mid D = d, X = x] = ℙ[h(d, x, U) \le y \mid D = d, X = x] = ℙ[h(d, x, U) \le y \mid X = x]$; equality of the conditional CDFs for all $y \in ℝ$ implies $q _ {\tau}(d, x) = ℚ _ {\tau}[h(d, x, U) \mid X = x]$ (compare Chernozhukov and Hansen (2005, Theorem 1) and Jin et al. (2026, Proposition 2.1)).

**Note.** In the proof display, passing from $ℚ _ {\tau}[h(d, X, U) \mid X=x]$ to $q _ {\tau}(d, x)=ℚ _ {\tau}[h(D, X, U) \mid D=d, X=x]$ uses conditional independence of $D$ and $U$ given $X$ (Assumption 24.1.4). Section 24.11 Quantile Causal Effects. Source passage: Ch_24/Ch_24.md, lines 518-518; proof lines 722-735; manuscript p. 804.

**Note (references).** (1) Chernozhukov, Victor and Christian B. Hansen (2005): “An IV model of quantile treatment effects,” *Econometrica*, 73, 245-261. · [DOI 10.1111/j.1468-0262.2005.00570.x](https://doi.org/10.1111/j.1468-0262.2005.00570.x) (2) Jin, Zequn, Gaoqian Xu, Zixin Yang, and Zhengyu Zhang (2026): “Uniform inference on quantile effects under network interference,” arXiv:2608.22286 [econ.EM]. · [DOI 10.48550/arXiv.2608.22286](https://doi.org/10.48550/arXiv.2608.22286)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L612-L669)

---

### Definition (24.12 random coefficient representation)

**Depends on:** Definition 24.2, Definition (24.4 linear quantile regression model)

**Statement.**
Similarly when the conditional distribution $F(y \mid x)$ of $Y$ given $X$ is invertible, the probability integral transformation is $U=F(Y \mid X) \sim U[0,1]$ which is independent of $X$. Here, $U$ is the relative rank of $Y$ within the conditional distribution. Inverting, we obtain $Y=q _ {U}(X)$. There is no additional error term $e$ as the randomness is captured by $U$. The equation $Y=q _ {U}(X)$ is a representation of the conditional distribution of $Y$ given $X$, not a structural model. However it does imply a mechanism by which we can generate $Y$. First, draw $U \sim U[0,1]$. Second, draw $X$ from its marginal distibution. Third, set $Y=q _ {U}(X)$.

In the linear quantile regression model $ℚ _ {\tau}[Y \mid X]=X^{\prime} \beta _ {\tau}$, the random coefficient ${ }^{3}$ representation is $Y=X^{\prime} \beta _ {U}$.

**Note (addendum).** Mathematical completion: Distinguish the two directions of the probability integral / Skorohod representation (van der Vaart (1998, Lemma 21.1)): (1) *Forward rank transformation*: If $y \mapsto F(y \mid x)$ is continuous for $P _ {X}$-a.e. $x$, then $ℙ[F(Y \mid X) \le u \mid X = x] = u$ for all $u \in [0, 1]$, so $U := F(Y \mid X) \sim \mathrm{Uniform}[0, 1]$ is independent of $X$, and using $q _ {\tau}(x) := \inf\lbrace y : F(y \mid x) \ge \tau\rbrace$ yields $Y = q _ {U}(X)$ almost surely (since flat intervals of $F(\cdot \mid x)$ carry zero conditional probability, and if $F(\cdot \mid x)$ is strictly increasing on $ℝ$, $F(\cdot \mid x) : ℝ \to (0, 1)$ is a bijection). (2) *Generative representation for arbitrary* $F(\cdot \mid x)$: Even when $F(\cdot \mid x)$ is discontinuous, drawing $U \sim \mathrm{Uniform}(0, 1)$ independent of $X$ and setting $\widetilde{Y} := q _ {U}(X)$ satisfies $ℙ[\widetilde{Y} \le y \mid X = x] = ℙ[U \le F(y \mid x) \mid X = x] = F(y \mid x)$ by the Galois equivalence $q _ {u}(x) \le y \iff u \le F(y \mid x)$. In the linear model $Y = X^{\prime}\beta _ {U}$, this requires $u \mapsto X^{\prime}\beta _ {u}$ to be nondecreasing on $(0, 1)$ for $P _ {X}$-a.e. $X$.

**Note.** Footnote 3 notes that in $Y=X^{\prime}\beta _ {U}$ the coefficients depend on $U$ so are random, which differs from a random coefficient model in which each individual's coefficient is an independent random vector. Section 24.12 Random Coefficient Representation. Source passage: Ch_24/Ch_24.md, lines 530-530, 534-534; manuscript p. 804.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition (24.13 series quantile regression approximation)

**Depends on:** Definition (24.4 quantile regression model)

**Statement.**
The nonparametric quantile regression model is

$$
    \begin{aligned}
    Y & =q _ {\tau}(X)+e \cr
    ℚ _ {\tau}[e \mid X] & =0 .
    \end{aligned}
$$

The function $q _ {\tau}(x)$ can be approximated by a series regression as described in Chapter 20. For example, a polynomial approximation is

$$
    \begin{aligned}
    Y & =\beta _ {0}+\beta _ {1} X+\beta _ {2} X^{2}+\cdots+\beta _ {K} X^{K}+e _ {K} \cr
    ℚ _ {\tau}\left[e _ {K} \mid X\right] & \simeq 0 .
    \end{aligned}
$$

A spline approximation is defined similarly.

**Note (addendum).** Mathematical completion: Let $p _ {K}(x) = (p _ {1K}(x), \dots, p _ {KK}(x))^{\prime}$ denote the polynomial or B-spline basis (of dimension $k _ {n} = K + 1$ for $\text{degree-}K$ polynomials) and $\widehat{q} _ {\tau, K}(x) := p _ {K}(x)^{\prime}\widehat{\beta} _ {\tau, K}$. Notice the residual $ℚ _ {\tau}[e _ {K} \mid X] = q _ {\tau}(X) - p _ {K}(X)^{\prime}\beta _ {\tau, K}$ vanishes only asymptotically as the uniform approximation error $\sup _ {x \in 𝒳}\vert q _ {\tau}(x) - p _ {K}(x)^{\prime}\beta _ {\tau, K}\vert \to 0$. Under i.i.d. sampling on compact support $𝒳$, bounded conditional density $f _ {e \mid X}(\cdot \mid x)$ bounded away from ${0}$ near ${0}$, eigenvalues of $𝔼[p _ {K}(X)p _ {K}(X)^{\prime}]$ bounded away from ${0}$ and $\infty$, and basis bound $\zeta _ {K} := \sup _ {x \in 𝒳}\Vert p _ {K}(x)\Vert$, uniform consistency and Bahadur linearization of $\widehat{q} _ {\tau, K}$ require $K \to \infty$ with $\zeta _ {K}^{2}K\log n / n \to 0$ (Belloni, Chernozhukov, Chetverikov, and Fernández-Val (2019, Theorem 1)); while Gaussian least-squares AIC does not apply, Asymmetric Laplace quasi-likelihood criteria of the form $2n\log M _ {n}(\widehat{\beta} _ {\tau, K}; \tau) + c _ {n}k _ {n}$ have been analyzed by Machado (1993) and Koenker, Ng, and Portnoy (1994).

**Note.** Section 24.13 Nonparametric Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 541-559; manuscript p. 805.

**Note (references).** (1) Belloni, Alexandre, Victor Chernozhukov, Denis Chetverikov, and Iván Fernández-Val (2019): “Conditional quantile processes based on series or many regressors,” *Journal of Econometrics*, 213, 4-29. · [DOI 10.1016/j.jeconom.2019.04.003](https://doi.org/10.1016/j.jeconom.2019.04.003) (2) Koenker, Roger, Pin Ng, and Stephen Portnoy (1994): “Quantile smoothing splines,” *Biometrika*, 81, 673-680. · [DOI 10.1093/biomet/81.4.673](https://doi.org/10.1093/biomet/81.4.673) (3) Machado, José A. F. (1993): “Robust model selection and M-estimation,” *Econometric Theory*, 9, 478-493. · [DOI 10.1017/s0266466600007775](https://doi.org/10.1017/s0266466600007775)

---

### Procedure (24.14 Canay two-step panel quantile estimator)

**Depends on:** Definition (24.6 quantile regression estimator), Definition (24.12 random coefficient representation)

**Statement.**
Canay's estimator takes the following steps.

1. Estimate $\alpha _ {i}$ by fixed effects $\widehat{\alpha} _ {i}$ as in (17.51). [Estimate $\theta$ by the within estimator $\widehat{\theta}$ and $\alpha _ {i}$ by taking averages of $Y _ {i t}-X _ {i t}^{\prime} \widehat{\theta}$ for each individual.]
2. Estimate $\beta(\tau)$ by quantile regression of $Y _ {i t}-\widehat{\alpha} _ {i}$ on $X _ {i t}$.

**Referenced equations:**

$$
    \widehat{u} _ {i}=\frac{1}{T _ {i}} \sum _ {t \in S _ {i}}\left(Y _ {i t}-X _ {i t}^{\prime} \widehat{\beta} _ {\mathrm{fe}}\right)=\bar{Y} _ {i}-\bar{X} _ {i}^{\prime} \widehat{\beta} _ {\mathrm{fe}} . \qquad (17.51)
$$

**Proof.**
There have been several proposals to deal with this issue but none are particularly satisfactory. We present here a method due to Canay (2011) which has the advantage of simplicity and wide applicability. The substantive assumption is that the individual effect is common across quantiles: $\alpha _ {i \tau}=\alpha _ {i}$. Thus $\alpha _ {i}$ shifts the quantile regressions up and down uniformly. This is a sensible assumption when $\alpha _ {i}$ represents omitted time-invariant variables with coefficients which do not vary across quantiles.

Given this assumption we can write the quantile regression model as

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta(\tau)+\alpha _ {i}+e _ {i t} .
$$

We can also use the random coefficient representation of Section 24.12 to write

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta\left(U _ {i \tau}\right)+\alpha _ {i}
$$

where $U _ {i \tau} \sim U[0,1]$ is independent of ( $X _ {i t}, \alpha _ {i}$ ). Taking conditional expectations we obtain the model

$$
    Y _ {i t}=X _ {i t}^{\prime} \theta+\alpha _ {i}+u _ {i t}
$$

where $\theta=𝔼\left[\beta\left(U _ {i \tau}\right)\right]$ and $u _ {i t}$ is conditionally mean zero. The coefficient $\theta$ is a weighted average of the quantile regression coefficients $\beta(\tau)$.

**Note (printed slip).** The random-coefficient panel representation prints $\text{"}U _ {i\tau}$" in $\text{"}Y _ {i t}=X _ {i t}^{\prime} \beta(U _ {i \tau})+\alpha _ {i}$", $\text{"}U _ {i \tau} \sim U[0,1]$", and $\text{"}\theta=𝔼[\beta(U _ {i \tau})]$"; read $\text{"}U _ {i t}$" (indexed by time period $t$ rather than quantile $\tau$).

**Note (addendum).** Mathematical completion: Three regularity conditions are essential for both the motivating derivation and consistency of Canay's estimator (Canay (2011, Theorem 3.1) and Canay (2011, Theorem 3.2)): (1) *Existence of the conditional mean equation*: Passing from $Y _ {it} = X _ {it}^{\prime}\beta(U _ {it}) + \alpha _ {i}$ (requiring strict exogeneity $U _ {it} \sim \mathrm{Uniform}[0, 1]$ independent of $(X _ {i1}, \dots, X _ {iT}, \alpha _ {i})$, not merely contemporaneous $(X _ {it}, \alpha _ {i})$, so the within estimator $\widehat{\theta}$ is consistent) to $𝔼[Y _ {it} \mid X _ {i1}, \dots, X _ {iT}, \alpha _ {i}] = X _ {it}^{\prime}\theta + \alpha _ {i}$ requires integrability $\int _ {0}^{1}\Vert\beta(u)\Vert\thinspace du = 𝔼\Vert\beta(U _ {it})\Vert \lt \infty$ (failing for heavy-tailed Cauchy errors) and within-regressor full rank $𝔼[\sum _ {t=1}^{T}(X _ {it} - \bar{X} _ {i})(X _ {it} - \bar{X} _ {i})^{\prime}] \gt 0$ ($T \ge 2$). (2) *Large-*$T$ *requirement (fixed-*$T$ *inconsistency)*: Because $\widehat{\alpha} _ {i} - \alpha _ {i} = \bar{u} _ {i} - \bar{X} _ {i}^{\prime}(\widehat{\theta} - \theta) = O _ {p}(T^{-1/2})$ contains the $\text{finite-}T$ average $\bar{u} _ {i}$, for fixed $T$ as $N \to \infty$ the generated dependent variable $Y _ {it} - \widehat{\alpha} _ {i} = X _ {it}^{\prime}\beta(\tau) + e _ {it}(\tau) - \bar{u} _ {i} + o _ {p}(1)$ has conditional $\tau$-quantile shifted away from $X _ {it}^{\prime}\beta(\tau)$, rendering Canay's estimator *inconsistent* for fixed $T$; consistency requires $N, T \to \infty$ jointly, and $\sqrt{NT}$-asymptotic normality requires $N^{a}/T \to 0$ for some $a \gt 1$ (so the $O _ {p}(T^{-1})$ bias from $\widehat{\alpha} _ {i}$ is $o _ {p}((N T)^{-1/2}){}$). (3) *Two-step variance adjustment*: Because $\sum _ {i=1}^{N}\sum _ {t=1}^{T}X _ {it}f _ {e \mid X}(0 \mid X _ {it})\bar{u} _ {i} = \sum _ {i=1}^{N}\bar{\mu} _ {i}\sum _ {t=1}^{T}u _ {it}$ is $O _ {p}(\sqrt{NT})$, plugging in $\widehat{\alpha} _ {i}$ adds a non-vanishing first-step term to the $\sqrt{NT}$-asymptotic influence function, invalidating naive second-step QR standard errors without adjustment or panel bootstrap.

**Note.** The motivating model under location-shift individual effects $\alpha _ {i\tau}=\alpha _ {i}$ and its conditional expectation derivation precede the two-step recipe in Section 24.14. Scope caveat stated by the text: Canay's two-step procedure relies on the restrictive assumption that the fixed effect $\alpha _ {i}$ does not vary across quantiles $\tau$. Section 24.14 Panel Data. Source passage: Ch_24/Ch_24.md, lines 602-605; proof lines 580-600; manuscript p. 806-807.

**Note (references).** (1) Canay, Ivan A. (2011): “A simple approach to quantile regression for panel data,” *Econometrics Journal*, 14, 368-386. · [DOI 10.1111/j.1368-423x.2011.00349.x](https://doi.org/10.1111/j.1368-423x.2011.00349.x)

---

### Definition (24.15 IV quantile regression model)

**Depends on:** Definition 24.2, Definition (24.4 check function)

**Statement.**
The model is

$$
    \begin{aligned}
    Y & =X^{\prime} \beta _ {\tau}+e \cr
    ℚ _ {\tau}[e \mid Z] & =0
    \end{aligned}
$$

where $X$ and $\beta _ {\tau}$ are $k \times 1, Z$ is ${\ell \times 1}$, amd $\ell \geq k$. The difference with the conventional quantile regression model is that the second equation is conditional on $Z$ rather than $X$.

The assumption on the error implies that $𝔼\left[\psi _ {\tau}(e) \mid Z\right]=0$. This holds by the same derivation as for the quantile regression model. This is a conditional moment equation. It implies the unconditional moment equation ${ }^{5} 𝔼\left[Z \psi _ {\tau}(e)\right]=0$. Written as a function of the observations and parameters

$$
    𝔼\left[Z \psi _ {\tau}\left(Y-X^{\prime} \beta _ {\tau}\right)\right]=0 .
$$

**Note (addendum).** Mathematical completion: Passing from $ℚ _ {\tau}[e \mid Z] = 0$ ($P _ {Z}$-a.s.) to $𝔼[\psi _ {\tau}(e) \mid Z] = 0$ ($P _ {Z}$-a.s.) requires conditional continuity at zero $ℙ[e = 0 \mid Z] = 0$ $P _ {Z}$-a.s., and passing to the unconditional moment equation $𝔼[Z\psi _ {\tau}(Y - X^{\prime}\beta _ {\tau})] = 0$ via `Theorem 2.1` and `Theorem 2.3` requires $𝔼\Vert Z\Vert \lt \infty$ (since $\vert\psi _ {\tau}\vert \le 1 \implies \Vert Z\psi _ {\tau}(e)\Vert \le \Vert Z\Vert \in L^{1}$, with no moment condition needed on $Y$ or $X$). Unlike linear IV (`Chapter 12`), $\ell \ge k$ and $\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}]) = k$ do not suffice for identification because $\beta \mapsto 𝔼[Z\psi _ {\tau}(Y - X^{\prime}\beta)] = \tau 𝔼[Z] - 𝔼[ZF _ {Y \mid X, Z}(X^{\prime}\beta \mid X, Z)]$ is nonlinear: local identification at $\beta _ {\tau}$ requires full column rank $\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}f _ {e \mid X, Z}(0 \mid X, Z)]) = k$ (under bounded conditional density and $𝔼[\Vert Z\Vert\Vert X\Vert] \lt \infty$), while global point identification requires global univalence/injectivity conditions on the conditional distribution map (Chernozhukov and Hansen (2005, Theorem 2); Chernozhukov and Hansen (2006)).

**Note.** Footnote 5 notes that $ℚ _ {\tau}[e \mid Z]=0$ implies $𝔼[\phi(Z)\psi _ {\tau}(e)]=0$ for any function $\phi$, and that the desired transformations are assumed already incorporated into the instrument vector $Z$. Section 24.15 IV Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 613-628; manuscript p. 807.

**Note (references).** (1) Chernozhukov, Victor and Christian B. Hansen (2005): “An IV model of quantile treatment effects,” *Econometrica*, 73, 245-261. · [DOI 10.1111/j.1468-0262.2005.00570.x](https://doi.org/10.1111/j.1468-0262.2005.00570.x) (2) Chernozhukov, Victor and Christian Hansen (2006): “Instrumental quantile regression inference for structural and treatment effect models,” *Journal of Econometrics*, 132, 491-525. · [DOI 10.1016/j.jeconom.2005.02.009](https://doi.org/10.1016/j.jeconom.2005.02.009)

---

[Previous part](part_02.md) · End of [`ch24`](../ch24.md)
