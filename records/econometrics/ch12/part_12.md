[Econometrics: records](../README.md) / [`ch12`](../ch12.md) / part 12 of 14

### Definition (12.34 potential outcomes and complier types for binary IV)

**Depends on:** none

**Statement.**
We will restrict attention to the case that the endogenous regressor $X$ and excluded instrument $Z$ are binary variables. We write the model as a pair of potential outcome functions. The dependent variable $Y$ is a function of the regressor and an unobservable vector $U, Y=h(X, U)$, and the endogenous regressor $X$ is a function of the instrument $Z$ and $U, X=g(Z, U)$. By specifying $U$ as a vector there is no loss of generality in letting both equations depend on $U$.

In this framework the outcomes are determined by the random vector $U$ and the exogenous instrument $Z$. This determines $X$ which determines $Y$. To put this in the context of the college proximity example the variable $U$ is everything specific about an individual. Given college proximity $Z$ the person decides to attend college or not. The person's wage is determined by the individual attributes $U$ as well as college attendence $X$ but is not directly affected by college proximity $Z$.

We can omit the random variable $U$ from the notation as follows. An individual has a realization $U$. We then set $Y(x)=h(x, U)$ and $X(z)=g(z, U)$. Also, given a realization $Z$ the observables are $X=X(Z)$ and $Y=Y(X)$.

In this model the causal effect of college for an individual is $C=Y(1)-Y(0)$. As discussed in Section 2.30, this is individual-specific and random.

We would like to learn about the distribution of the causal effects, or at least features of the distribution. A common feature of interest is the average treatment effect (ATE)

$$
    \mathrm{ATE}=𝔼[C]=𝔼[Y(1)-Y(0)] .
$$

This, however, it typically not feasible to estimate allowing for endogenous $X$ without strong assumptions (such as that the causal effect $C$ is constant across individuals). The treatment effect literature has explored what features of the distribution of $C$ can be estimated.

One particular feature of interest emphasized by Imbens and Angrist (1994) is the local average treatment effect (LATE). Roughly, this is the average effect upon those effected by the instrumental variable. To understand LATE, consider the college proximity example. In the potential outcomes framework each person is fully characterized by their individual unobservable $U$. Given $U$, their decision to attend college is a function of the proximity indicator $Z$. For some students, proximity has no effect on their decision. For other students, it has an effect in the specific sense that given $Z=1$ they choose to attend college while if $Z=0$ they choose to not attend. We can summarize the possibilites with the following chart which is based on labels developed by Angrist, Imbens and Rubin (1996).

$$
    \begin{array}{ccc}
    & X(0)=0 & X(0)=1 \cr
    X(1)=0 & \text { Never Takers } & \text { Defiers } \cr
    X(1)=1 & \text { Compliers } & \text { Always Takers }
    \end{array}
$$

The columns indicate the college attendence decision given $Z=0$ (not close to a college). The rows indicate the college attendence decision given $Z=1$ (close to a college). The four entries are labels for the four types of individuals based on these decisions. The upper-left entry are the individuals who do not attend college regardless of $Z$. They are called "Never Takers". The lower-right entry are the individuals who conversely attend college regardless of $Z$. They are called "Always Takers". The bottom left are the individuals who only attend college if they live close to one. They are called "Compliers". The upper right entry is a bit of a challenge. These are individuals who attend college only if they do not live close to one. They are called "Dediers". Imbens and Angrist discovered that to identify the parameters of interest we need to assume that there are no Dediers, or equivalently that $X(1) \geq X(0)$. They call this a "monotonicity" condition - increasing the instrument does not decrease $X$ for any individual.

**Note (addendum).** Mathematical completion: In the Rubin–Neyman / `Causalean` potential-outcomes formalism (Imbens and Angrist (1994, Section 2); Angrist, Imbens, and Rubin (1996, Section 2)), note two printed typos in the last paragraph ('Dediers' twice; read 'Defiers'), and observe that writing $X(z) = g(z, U) \in \lbrace0, 1\rbrace$ and $Y(x) = h(x, U) \in ℝ$ as functions of $(x, U)$ and $(z, U)$ for a single unit-level random element $U : \Omega \to 𝒰$ bundles two distinct substantive causal assumptions: (1) *Stable Unit Treatment Value Assumption (SUTVA)*—unit $i$'s potential treatment $X _ {i}(z)$ and potential outcome $Y _ {i}(x, z)$ do not depend on other units' instrument or treatment assignments; and (2) *Instrument Exclusion Restriction*$\text{—}Y _ {i}(x, 1) = Y _ {i}(x, 0) =: Y _ {i}(x)$ for each $x \in \lbrace0, 1\rbrace$, i.e., $Z$ has zero direct causal effect on $Y$ holding $X$ fixed! Measurability of $(Y(0), Y(1), X(0), X(1))$ on $(\Omega, ℱ, ℙ)$ partitions $\Omega$ into four pairwise disjoint $ℱ$-measurable principal strata: Never-Takers $\lbrace X(0) = 0, X(1) = 0\rbrace$, Always-Takers $\lbrace X(0) = 1, X(1) = 1\rbrace$, Compliers $\lbrace X(0) = 0, X(1) = 1\rbrace$, and Defiers $\lbrace X(0) = 1, X(1) = 0\rbrace$.

**Note.** Formulates potential outcomes $Y(x) = h(x, U)$ and $X(z) = g(z, U)$ for binary $(X, Z)$, individual causal effect $C = Y(1) - Y(0)$, ATE, and the Angrist-Imbens-Rubin (1996) classification into Never Takers, Always Takers, Compliers, and Defiers, together with monotonicity $X(1) \geq X(0)$. Section 12.34 Local Average Treatment Effects. Source passage: Ch_12/Ch_12.md, lines 2426-2452; manuscript p. 382-383.

**Note (references).** (1) Angrist, Joshua D., Guido W. Imbens, and Donald B. Rubin (1996): “Identification of causal effects using instrumental variables,” *Journal of the American Statistical Association*, 91, 444-455. · [DOI 10.1080/01621459.1996.10476902](https://doi.org/10.1080/01621459.1996.10476902) (2) Imbens, Guido W., and Joshua D. Angrist (1994): “Identification and estimation of local average treatment effects,” *Econometrica*, 62, 467-476. · [DOI 10.2307/2951620](https://doi.org/10.2307/2951620)

---

### Definition (12.34 local average treatment effect)

**Depends on:** Definition (12.34 potential outcomes and complier types for binary IV)

**Statement.**
We can distinguish the types in the table by the relative values of $X(1)-X(0)$. For Never-Takers and Always-Takers $X(1)-X(0)=0$, while for Compliers $X(1)-X(0)=1$.

We are interested in the causal effect $C=h(1, U)-h(0, U)$ of college on wages. The average causal effect (ACE) is its expectation $𝔼[Y(1)-Y(0)]$. To estimate the ACE we need observations of both $Y(0)$ and $Y(1)$ which means we need to observe some individuals who attend college and some who do not attend college. Consider the group "Never-Takers". They never attend college so we only observe $Y(0)$. It is thus impossible to estimate the ACE of college for this group. Similarly consider the group "Always-Takers". They always attend college so we only observe $Y(1)$ and again we cannot estimate the ACE of college for this group. The group for which we can estimate the ACE are the "Compliers". The ACE for this group is

$$
    \text { LATE }=𝔼[Y(1)-Y(0) \mid X(1)\gt X(0)] .
$$

Imbens and Angrist call this the **local average treatment effect (LATE)** as it is the average treatment effect for the sub-population whose endogenous regressor is affected by the instrument. Examining the definition, the LATE is the average causal effect of college attendence on wages for the sub-sample of individuals who choose to attend college if (and only if) they live close to one.

**Note (addendum).** Mathematical completion: Well-posedness of the conditional expectation $\mathrm{LATE} := 𝔼[Y(1) - Y(0) \mid X(1) \gt X(0)] = \frac{𝔼[(Y(1) - Y(0))\mathbb{1}\lbrace X(1) \gt X(0)\rbrace]}{ℙ(X(1) \gt X(0))}$ on $(\Omega, ℱ, ℙ)$ (`hansen_2022_probabilitystatistics :: Definition 4.14`) requires integrability $𝔼\vert Y(0)\vert \lt \infty$ and $𝔼\vert Y(1)\vert \lt \infty$ (or at minimum $𝔼[\vert Y(1) - Y(0)\vert\mathbb{1}\lbrace X(1) \gt X(0)\rbrace] \lt \infty$) together with a strictly positive Complier share $ℙ(X(1) \gt X(0)) \gt 0$. Importantly, unlike a constant structural slope $\beta$, $\mathrm{LATE}$ is *instrument-dependent*: two valid binary instruments $Z^{(a)}$ and $Z^{(b)}$ define distinct Complier events $\lbrace X^{(a)}(1) \gt X^{(a)}(0)\rbrace$ and $\lbrace X^{(b)}(1) \gt X^{(b)}(0)\rbrace$ and hence distinct causal parameters whenever individual gains $C = Y(1) - Y(0)$ covary with latent resistance to treatment (in the Heckman and Vytlacil (2005, Section 3) marginal treatment effect representation $X(z) = \mathbb{1}\lbrace p(z) \ge V\rbrace$ with $V \sim \mathrm{Uniform}[0, 1]$, $\mathrm{LATE} = \frac{1}{p(1) - p(0)}\int _ {p(0)}^{p(1)}𝔼[Y(1) - Y(0) \mid V = v]\thinspace dv$).

**Note.** Defines the Imbens-Angrist (1994) local average treatment effect $\mathrm{LATE} = 𝔼[Y(1) - Y(0) \mid X(1) \gt X(0)]$ as the average causal effect for Compliers. Section 12.34 Local Average Treatment Effects. Source passage: Ch_12/Ch_12.md, lines 2456-2464; manuscript p. 383.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Heckman, James J. and Edward Vytlacil (2005): “Structural equations, treatment effects, and econometric policy evaluation,” *Econometrica*, 73, 669-738. · [DOI 10.1111/j.1468-0262.2005.00594.x](https://doi.org/10.1111/j.1468-0262.2005.00594.x) (3) Imbens, Guido W. and Joshua D. Angrist (1994): “Identification and estimation of local average treatment effects,” *Econometrica*, 62, 467-475. · [DOI 10.2307/2951620](https://doi.org/10.2307/2951620) (4) Imbens, Guido W., and Joshua D. Angrist (1994): “Identification and estimation of local average treatment effects,” *Econometrica*, 62, 467-476. · [DOI 10.2307/2951620](https://doi.org/10.2307/2951620)

---

### Assumption 12.3

**Depends on:** Definition (12.34 potential outcomes and complier types for binary IV)

**Statement.**
**Assumption 12.3** $U$ and $Z$ are independent and $ℙ[X(1)-X(0)\lt0]=0$.

**Note (addendum).** Mathematical completion: Two measure-theoretic points clarify `Assumption 12.3` (Imbens and Angrist (1994, Conditions 1–2)): (1) Assuming $U \perp Z$ with Borel-measurable maps $h(x, \cdot)$ and $g(z, \cdot)$ implies joint independence $(Y(0), Y(1), X(0), X(1)) \perp Z$ (`hansen_2022_probabilitystatistics :: Theorem 4.7`); in fact, `Result (12.34 Wald identification of LATE)` requires only the weaker mean-independence conditions $𝔼[Y(0) \mid Z] = 𝔼[Y(0)]$, $𝔼[X(0)(Y(1) - Y(0)) \mid Z] = 𝔼[X(0)(Y(1) - Y(0))]$, $𝔼[(X(1) - X(0))(Y(1) - Y(0)) \mid Z] = 𝔼[(X(1) - X(0))(Y(1) - Y(0))]$, and $𝔼[X(z) \mid Z] = 𝔼[X(z)]$ for $z \in \lbrace0, 1\rbrace$, though full independence $(Y(0), Y(1), X(0), X(1)) \perp Z$ also identifies the separate marginal outcome distributions of $Y(1)$ and $Y(0)$ for Compliers (Imbens and Rubin (1997, Theorem 1))! (2) For binary $X(z) \in \lbrace0, 1\rbrace$, $X(1) - X(0) \in \lbrace-1, 0, 1\rbrace$, so $ℙ[X(1) - X(0) \lt 0] = 0 \iff ℙ[X(1) = 0, X(0) = 1] = 0 \iff X(1) \ge X(0)$ $ℙ$-a.s.; by Vytlacil (2002, Theorem 1), `Assumption 12.3` together with potential-outcome exclusion is observationally and structurally equivalent to a nonparametric latent-index selection model $X(z) = \mathbb{1}\lbrace\mu(z) \ge V\rbrace$ with $V \perp Z$. Note finally that `Result (12.34 Wald identification of LATE)` additionally requires two conditions omitted from `Assumption 12.3`: non-degenerate instrument support $ℙ(Z = 1) \in (0, 1)$ and non-zero first stage $ℙ(X(1) - X(0) = 1) \gt 0$.

**Note.** States instrument independence ($U$ independent of $Z$) and monotonicity ($ℙ[X(1) - X(0) \lt 0] = 0$, ruling out Defiers). Section 12.34 Local Average Treatment Effects. Source passage: Ch_12/Ch_12.md, lines 2474-2474; manuscript p. 384.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Imbens, Guido W. and Donald B. Rubin (1997): “Estimating outcome distributions for compliers in instrumental variables models,” *Review of Economic Studies*, 64, 555-574. · [DOI 10.2307/2971731](https://doi.org/10.2307/2971731) (3) Imbens, Guido W., and Joshua D. Angrist (1994): “Identification and estimation of local average treatment effects,” *Econometrica*, 62, 467-476. · [DOI 10.2307/2951620](https://doi.org/10.2307/2951620) (4) Vytlacil, Edward (2002): “Independence, monotonicity, and latent index models: an equivalence result,” *Econometrica*, 70, 331-341. · [DOI 10.1111/1468-0262.00277](https://doi.org/10.1111/1468-0262.00277)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/LATEAndWeakInstruments.lean#L22-L30)

---

### Result (12.34 Wald identification of LATE)

**Depends on:** Definition (12.34 potential outcomes and complier types for binary IV), Definition (12.34 local average treatment effect), Assumption 12.3

**Regime.** potential outcomes model with binary X and binary Z, finite conditional expectations, P[X(1) - X(0) = 1] > 0; inherited: Assumption 12.3

**Delivers.** identification identity (12.68) equating LATE = E[Y(1) - Y(0) &#124; X(1) > X(0)] to the Wald ratio (E[Y &#124; Z = 1] - E[Y &#124; Z = 0]) / (E[X &#124; Z = 1] - E[X &#124; Z = 0])

**Statement.**
Interestingly, we show below that

$$
    \mathrm{LATE}=\frac{𝔼[Y \mid Z=1]-𝔼[Y \mid Z=0]}{𝔼[X \mid Z=1]-𝔼[X \mid Z=0]} . \qquad (12.68)
$$

That is, LATE equals the Wald expression (12.27) for the slope coefficient in the IV regression model. This means that the standard IV estimator is an estimator of LATE. Thus when treatment effects are potentially heterogeneous we can interpret IV as an estimator of LATE. The equality (12.68) occurs under the following conditions.

**Referenced equations:**

$$
    \beta=\frac{𝔼[Y \mid Z=1]-𝔼[Y \mid Z=0]}{𝔼[X \mid Z=1]-𝔼[X \mid Z=0]} . \qquad (12.27)
$$

**Proof.**
We close this section by showing (12.68) under Assumption 12.3. The realized value of $X$ can be written as

$$
    X=(1-Z) X(0)+Z X(1)=X(0)+Z(X(1)-X(0)) .
$$

Similarly

$$
    Y=Y(0)+X(Y(1)-Y(0))=Y(0)+X C .
$$

Combining,

$$
    Y=Y(0)+X(0) C+Z(X(1)-Y(0)) C .
$$

The independence of $u$ and $Z$ implies independence of $(Y(0), Y(1), X(0), X(1), C)$ and $Z$. Thus

$$
    𝔼[Y \mid Z=1]=𝔼[Y(0)]+𝔼[X(0) C]+𝔼[(X(1)-X(0)) C]
$$

and

$$
    𝔼[Y \mid Z=0]=𝔼[Y(0)]+𝔼[X(0) C] .
$$

Subtracting we obtain

$$
    \begin{aligned}
    𝔼[Y \mid Z=1]-𝔼[Y \mid Z=0] & =𝔼[(X(1)-X(0)) C] \cr
    & =1 \times 𝔼[C \mid X(1)-X(0)=1] ℙ[X(1)-X(0)=1] \cr
    & +0 \times 𝔼[C \mid X(1)-X(0)=0] ℙ[X(1)-X(0)=0] \cr
    & +(-1) \times 𝔼[C \mid X(1)-X(0)=-1] ℙ[X(1)-X(0)=-1] \cr
    & =𝔼[C \mid X(1)-X(0)=1] (𝔼[X \mid X=1]-𝔼[X \mid Z=0])
    \end{aligned}
$$

where the final equality uses $ℙ[X(1)-X(0)\lt0]=0$ and

$$
    ℙ[X(1)-X(0)=1]=𝔼[X(1)-X(0)]=𝔼[X \mid Z=1]-𝔼[X \mid Z=0] .
$$

Rearranging

$$
    \mathrm{LATE}=𝔼[C \mid X(1)-X(0)=1]=\frac{𝔼[Y \mid Z=1]-𝔼[Y \mid Z=0]}{𝔼[X \mid Z=1]-𝔼[X \mid Z=0]}
$$

as claimed.

**Note (printed slip).** In the proof, the combined expression for $Y$ prints $Y = Y(0) + X(0)C + Z(X(1) - Y(0))C$ instead of $Y = Y(0) + X(0)C + Z(X(1) - X(0))C$, the next sentence prints lowercase $u$ instead of $U$, and the final line of the subtracted-expectations display prints $𝔼[X \mid X = 1]$ instead of $𝔼[X \mid Z = 1]$.

**Note (addendum).** Mathematical completion: Complete measure-theoretic hypotheses for (12.68) (Imbens and Angrist (1994, Theorem 1); Angrist, Imbens, and Rubin (1996, Proposition 1)) are: (i) potential-outcome exclusion and consistency $X = (1 - Z)X(0) + ZX(1) \in \lbrace0, 1\rbrace$ and $Y = (1 - X)Y(0) + X Y(1)$ (`Definition (12.34 potential outcomes and complier types for binary IV)`), (ii) integrability $𝔼\vert Y(0)\vert \lt \infty$ and $𝔼\vert Y(1)\vert \lt \infty$ (since $\vert X(z)\vert \le 1$, this guarantees $\vert X(0)C\vert \le \vert Y(1)\vert + \vert Y(0)\vert \in L^{1}(ℙ)$ and $\vert(X(1) - X(0))C\vert \in L^{1}(ℙ){}$), (iii) non-degenerate binary instrument $Z \in \lbrace0, 1\rbrace$ $ℙ$-a.s. with $ℙ(Z = 1) \in (0, 1)$, (iv) `Assumption 12.3` ($U \perp Z$ and monotonicity $ℙ(X(1) - X(0) \lt 0) = 0$; note that reverse monotonicity $X(1) \le X(0)$ $ℙ$-a.s. with $ℙ(X(1) \lt X(0)) \gt 0$ identically yields $𝔼[Y(1) - Y(0) \mid X(1) \lt X(0)]$ as $(-1)$ cancels in numerator and denominator), and (v) **first-stage relevance** $𝔼[X \mid Z = 1] - 𝔼[X \mid Z = 0] = ℙ(X(1) - X(0) = 1) \gt 0$. Substituting $X = X(0) + Z(X(1) - X(0))$ into $Y = Y(0) + X C$ directly yields $Y = Y(0) + X(0)C + Z(X(1) - X(0))C$ (correcting the printed $Z(X(1) - Y(0))C$), and partitioning $\Omega$ into the three disjoint measurable sets $\lbrace X(1) - X(0) = d\rbrace$ for $d \in \lbrace1, 0, -1\rbrace$ justifies the law of total expectation step cleanly. **Explicit counterexample when monotonicity fails (Defiers present)**: Without $ℙ(X(1) - X(0) = -1) = 0$, letting $\pi _ {C} := ℙ(X(1) - X(0) = 1)$, $\pi _ {D} := ℙ(X(1) - X(0) = -1)$, $\tau _ {C} := 𝔼[C \mid X(1) - X(0) = 1]$, and $\tau _ {D} := 𝔼[C \mid X(1) - X(0) = -1]$, the proof's exact decomposition gives $𝔼[X \mid Z = 1] - 𝔼[X \mid Z = 0] = \pi _ {C} - \pi _ {D}$ and, whenever $\pi _ {C} \neq \pi _ {D}$, the Wald estimand equals the **signed non-convex affine combination** $\frac{\pi _ {C}\tau _ {C} - \pi _ {D}\tau _ {D}}{\pi _ {C} - \pi _ {D}}$! Set $\pi _ {C} = 0.20$, $\pi _ {D} = 0.10$, $\pi _ {N} = \pi _ {A} = 0.35$, with deterministic individual causal effects $C = 1 \gt 0$ on Compliers, Never-Takers, and Always-Takers and $C = 4 \gt 0$ on Defiers: then **every single individual** in the population benefits strictly from treatment ($Y _ {i}(1) - Y _ {i}(0) \ge 1 \gt 0$ everywhere) and the first stage is strictly positive ($\pi _ {C} - \pi _ {D} = 0.10 \gt 0$), yet the Wald IV estimand equals $\frac{0.20(1) - 0.10(4)}{0.20 - 0.10} = -2 \lt 0$ (wrong sign)! Extensions for multi-valued treatments and covariates: for ordered multi-valued $X \in \lbrace0, 1, \dots, J\rbrace$ under monotonicity $X(1) \ge X(0)$ a.s., Wald identifies a convex average causal response across unit increments (Angrist and Imbens (1995, Theorem 1)); when covariates $X _ {1}$ are needed for conditional independence $(Y(0), Y(1), X(0), X(1)) \perp Z _ {2} \mid X _ {1}$, nonparametric matching/propensity weighting identifies unconditional LATE (Frölich (2007, Theorem 1); Abadie (2003, Theorem 3.1)), whereas linear 2SLS controlling additively for $X _ {1}$ recovers a positively weighted average of covariate-specific LATEs only when the first-stage specification is rich enough to encompass $𝔼[Z _ {2} \mid X _ {1}]$ (otherwise linear 2SLS can assign negative weights to non-complier cells, Blandhol, Bonney, Mogstad, and Torgovitsky (2022, Proposition 1)).

**Note.** The proof under Assumption 12.3 closes Section 12.34. Section 12.34 Local Average Treatment Effects. Source passage: Ch_12/Ch_12.md, lines 2466-2472; proof lines 2484-2538; manuscript p. 383-384.

**Note (references).** (1) Abadie, Alberto (2003): “Semiparametric instrumental variable estimation of treatment response models,” *Journal of Econometrics*, 113, 231-263. · [DOI 10.1016/s0304-4076(02)00201-4](https://doi.org/10.1016/s0304-4076%2802%2900201-4) (2) Angrist, Joshua D. and Guido W. Imbens (1995): “Two-stage least squares estimation of average causal effects in models with variable treatment intensity,” *Journal of the American Statistical Association*, 90, 431-442. · [DOI 10.1080/01621459.1995.10476535](https://doi.org/10.1080/01621459.1995.10476535) (3) Angrist, Joshua D., Guido W. Imbens, and Donald B. Rubin (1996): “Identification of causal effects using instrumental variables,” *Journal of the American Statistical Association*, 91, 444-455. · [DOI 10.1080/01621459.1996.10476902](https://doi.org/10.1080/01621459.1996.10476902) (4) Blandhol, Christine, John Bonney, Magne Mogstad, and Alexander Torgovitsky (2022): “When is TSLS actually LATE?” NBER Working Paper 29709. · [DOI 10.3386/w29709](https://doi.org/10.3386/w29709) (5) Frölich, M. (2007), "Nonparametric IV estimation of local average treatment effects with covariates", Journal of Econometrics 139(1), 35-75. · [DOI 10.1016/j.jeconom.2006.06.004](https://doi.org/10.1016/j.jeconom.2006.06.004) (6) Imbens, Guido W., and Joshua D. Angrist (1994): “Identification and estimation of local average treatment effects,” *Econometrica*, 62, 467-476. · [DOI 10.2307/2951620](https://doi.org/10.2307/2951620)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/LATEAndWeakInstruments.lean#L32-L183)

---

### Definition (12.35 scalar homoskedastic model under complete identification failure)

**Depends on:** Definition (12.2 structural equation and endogeneity), Definition (12.7 linear reduced form and least squares estimators)

**Statement.**
Take the simplest case where $k _ {1}=0$ and $k _ {2}=\ell _ {2}=1$. Then the model may be written as

$$
    \begin{aligned}
    & Y=X \beta+e  \qquad (12.69)\cr
    & X=Z \gamma+u
    \end{aligned}
$$

and $\Gamma _ {22}=\gamma=𝔼[Z X] / 𝔼\left[Z^{2}\right]$. We see that $\beta$ is identified if and only if ${\gamma \neq 0}$, which occurs when $𝔼[X Z] \neq 0$. Thus identification hinges on the existence of correlation between the excluded exogenous variable and the included endogenous variable.

Suppose this condition fails. In this case $\gamma=0$ and $𝔼[X Z]=0$. We now analyze the distribution of the least squares and IV estimators of $\beta$. For simplicity we assume conditional homoskedasticity and normalize the variances of $e, u$, and $Z$ to unity. Thus

$$
    \mathop{\mathrm{var}}\nolimits\left[\left.\binom{e}{u} \right\rvert\thinspace Z\right]=\left(\begin{array}{cc}
    1 & \rho \cr
    \rho & 1
    \end{array}\right) . \qquad (12.70)
$$

The errors have non-zero correlation ${\rho \neq 0}$ when the variables are endogenous.

**Note (addendum).** Mathematical completion: In (12.69)–(12.70), maintaining $𝔼[Z e] = 0$, $𝔼[Z u] = 0$ (and $𝔼[e \mid Z] = 𝔼[u \mid Z] = 0$ so $\mathop{\mathrm{var}}\nolimits[(e, u)^{\prime} \mid Z] = 𝔼[(e, u)^{\prime}(e, u) \mid Z]$!), $𝔼[Z^{2}] = 1$, and $\gamma = 0$ ($X = u$), positive semidefiniteness of the conditional covariance matrix in (12.70) requires ${\vert\rho\vert \le 1}$ (since $\det\bigl(\substack{1\cr \rho}\mkern4mu \substack{\rho\cr 1}\bigr) = 1 - \rho^{2} \ge 0$), and non-degeneracy of the joint error distribution requires ${\vert\rho\vert \lt 1}$. By `Theorem 2.1` and `Theorem 2.3` (applied to the nonnegative products $Z^{2}e^{2}$, $Z^{2}u^{2}$ and to $Z^{2}e u$ through truncation and monotone convergence), (12.70) combined with $𝔼[Z^{2}] = 1$ automatically implies finite unconditional second moments $𝔼[e^{2}] = 𝔼[u^{2}] = 1$, $𝔼[eu] = \rho$, and $\mathop{\mathrm{Cov}}\nolimits\big((Ze, Zu)^{\prime}\big) = 𝔼\big[Z^{2}𝔼[(e, u)^{\prime}(e, u) \mid Z]\big] = \bigl(\substack{1\cr \rho}\mkern4mu \substack{\rho\cr 1}\bigr)$, without requiring fourth moments of $Z$!

**Note.** Specifies the zero-first-stage scalar IV model (12.69) with $\gamma = 0$ and unit-variance homoskedastic error covariance (12.70) with endogeneity correlation $\rho$. Section 12.35 Identification Failure. Source passage: Ch_12/Ch_12.md, lines 2550-2570; manuscript p. 385.

---

### Result (12.35 asymptotic distribution of IV and t-statistic under identification failure)

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators), Definition (12.35 scalar homoskedastic model under complete identification failure)

**Regime.** i.i.d. scalar model (12.69)-(12.70) under complete identification failure gamma = 0 with unit-variance Z and bivariate CLT for n^{-1/2} sum (Z_i e_i, Z_i u_i)' ->\_d (xi_1, xi_2)'

**Delivers.** non-normal Cauchy-shifted limit beta_hat_iv - beta ->\_d rho + xi_0 / xi_2 (inconsistency and median bias) and non-normal limiting distribution of the homoskedastic t-statistic

**Statement.**
Under identification failure $\gamma=0$ the asymptotic distribution of the IV estimator is

$$
    \widehat{\beta} _ {\mathrm{iv}}-\beta=\frac{\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} Z _ {i} e _ {i}}{\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} Z _ {i} X _ {i}} \underset{d}{\longrightarrow} \frac{\xi _ {1}}{\xi _ {2}}=\rho+\frac{\xi _ {0}}{\xi _ {2}} .
$$

Together, these results show that $\gamma=0$ renders the IV estimator particularly poorly behaved - it is inconsistent, median biased, and non-normally distributed.

Thus the t-statistic has the asymptotic distribution

$$
    T=\frac{\widehat{\beta} _ {\mathrm{iv}}-\beta}{\sqrt{\widehat{\sigma}^{2} \sum _ {i=1}^{n} Z _ {i}^{2}} /\left\vert\sum _ {i=1}^{n} Z _ {i} X _ {i}\right\vert} \underset{d}{\longrightarrow} \frac{\xi _ {1} / \xi _ {2}}{\sqrt{1-2 \rho \frac{\xi _ {1}}{\xi _ {2}}+\left(\frac{\xi _ {1}}{\xi _ {2}}\right)^{2}}} .
$$

**Proof.**
By the CLT we have the joint convergence

$$
    \frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\binom{Z _ {i} e _ {i}}{Z _ {i} u _ {i}} \xrightarrow[d]{ }\binom{\xi _ {1}}{\xi _ {2}} \sim \mathrm{\nobreakspace N}\left(0,\left(\begin{array}{cc}
    1 & \rho \cr
    \rho & 1
    \end{array}\right)\right) .
$$

It is convenient to define $\xi _ {0}=\xi _ {1}-\rho \xi _ {2}$ which is normal and independent of $\xi _ {2}$.

As a benchmark it is useful to observe that the least squares estimator of $\beta$ satisfies

$$
    \widehat{\beta} _ {\mathrm{ols}}-\beta=\frac{n^{-1} \sum _ {i=1}^{n} u _ {i} e _ {i}}{n^{-1} \sum _ {i=1}^{n} u _ {i}^{2}} \xrightarrow[p]{ } \rho \neq 0
$$

so endogeneity causes $\widehat{\beta} _ {\text {ols }}$ to be inconsistent for $\beta$.

This asymptotic convergence result uses the continuous mapping theorem which applies since the function $\xi _ {1} / \xi _ {2}$ is continuous everywhere except at $\xi _ {2}=0$, which occurs with probability equal to zero.

This limiting distribution has several notable features.

First, $\widehat{\beta} _ {\mathrm{iv}}$ does not converge in probability to a limit, rather it converges in distribution to a random variable. Thus the IV estimator is inconsistent. Indeed, it is not possible to consistently estimate an unidentified parameter and $\beta$ is not identified when $\gamma=0$.

Second, the ratio $\xi _ {0} / \xi _ {2}$ is symmetrically distributed about zero so the median of the limiting distribution of $\widehat{\beta} _ {\mathrm{iv}}$ is $\beta+\rho$. This means that the IV estimator is median biased under endogeneity. Thus under identification failure the IV estimator does not correct the centering (median bias) of least squares.

Third, the ratio $\xi _ {0} / \xi _ {2}$ of two independent normal random variables is Cauchy distributed. This is particularly nasty as the Cauchy distribution does not have a finite mean. The distribution has thick tails meaning that extreme values occur with higher frequency than the normal. Inferences based on the normal distribution can be quite incorrect.

We can also examine the behavior of the t-statistic. For simplicity consider the classical (homoskedastic) t-statistic. The error variance estimate has the asymptotic distribution

$$
    \begin{aligned}
    \widehat{\sigma}^{2} & =\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i} \widehat{\beta} _ {\mathrm{iv}}\right)^{2} \cr
    & =\frac{1}{n} \sum _ {i=1}^{n} e _ {i}^{2}-\frac{2}{n} \sum _ {i=1}^{n} e _ {i} X _ {i}\left(\widehat{\beta} _ {\mathrm{iv}}-\beta\right)+\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2}\left(\widehat{\beta} _ {\mathrm{iv}}-\beta\right)^{2} \cr
    & \xrightarrow[d]{ } 1-2 \rho \frac{\xi _ {1}}{\xi _ {2}}+\left(\frac{\xi _ {1}}{\xi _ {2}}\right)^{2} .
    \end{aligned}
$$

**Note (printed slip).** In the $t$-statistic display, the limiting numerator prints $\xi _ 1 / \xi _ 2$ instead of $\xi _ 1 \mathop{\mathrm{sgn}}\nolimits(\xi _ 2)$, omitting multiplication by $n^{-1/2}\vert\sum _ {i=1}^n Z _ i X _ i\vert \xrightarrow{d} \vert\xi _ 2\vert$ from the denominator (compare (12.82) at $\mu = 0$).

**Note (addendum).** Mathematical completion: Assume i.i.d. observations $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ from (12.69)–(12.70) with $\gamma = 0$ ($X _ {i} = u _ {i}$), $𝔼[e \mid Z] = 𝔼[u \mid Z] = 0$, $𝔼[Z^{2}] = 1$, and ${\vert\rho\vert \lt 1}$ (Phillips (1989, Theorem 2.1); Staiger and Stock (1997, Corollary 2.2)). Complete verification and exact $t$-statistic limit correction: (1) *Shifted-Cauchy limit of* $\widehat{\beta} _ {\mathrm{iv}} - \beta$: By the bivariate Lindeberg–Lévy CLT (`Theorem 6.3`), $(n^{-1/2}\sum _ {i=1}^{n}Z _ {i}e _ {i}, n^{-1/2}\sum _ {i=1}^{n}Z _ {i}u _ {i})^{\prime} \xrightarrow{d} (\xi _ {1}, \xi _ {2})^{\prime}$ with $\mathop{\mathrm{Cov}}\nolimits(\xi _ {1}, \xi _ {2}) = \rho$ and $\mathop{\mathrm{Var}}\nolimits(\xi _ {1}) = \mathop{\mathrm{Var}}\nolimits(\xi _ {2}) = 1$. Setting $\xi _ {0} := \xi _ {1} - \rho\xi _ {2}$, bivariate normality gives $\mathop{\mathrm{Cov}}\nolimits(\xi _ {0}, \xi _ {2}) = \rho - \rho = 0 \implies \xi _ {0} \perp \xi _ {2}$ (`Theorem 5.3`, part 2) with $\xi _ {0} \sim \mathrm{N}(0, 1 - \rho^{2})$ and $\xi _ {2} \sim \mathrm{N}(0, 1)$. Since $ℙ(\xi _ {2} = 0) = 0$, the Continuous Mapping Theorem (`Theorem 6.7`) gives $\widehat{\beta} _ {\mathrm{iv}} - \beta \xrightarrow{d} \rho + \xi _ {0}/\xi _ {2} \stackrel{d}{=} \rho + \sqrt{1 - \rho^{2}}\thinspace 𝒞$ where $𝒞 \sim \mathrm{Cauchy}(0, 1)$ (`hansen_2022_probabilitystatistics :: Theorem 5.24`), which has median $\rho$ and undefined expectation ($𝔼\vert 𝒞\vert = \infty$; note that in the degenerate limit $\rho = \pm 1$ where $e = \pm u$ a.s., $\xi _ {0} = 0$ so $\widehat{\beta} _ {\mathrm{iv}} - \beta = \pm 1$ identically!). (2) *Exact joint limit of* $\widehat{\sigma}^{2}$ *and* $T$: Because $(\widehat{\beta} _ {\mathrm{iv}} - \beta, n^{-1}\sum _ {i=1}^{n}e _ {i}^{2}, n^{-1}\sum _ {i=1}^{n}e _ {i}u _ {i}, n^{-1}\sum _ {i=1}^{n}u _ {i}^{2}, n^{-1}\sum _ {i=1}^{n}Z _ {i}^{2})$ converges *jointly* by Slutsky's theorem (`hansen_2022_probabilitystatistics :: Theorem 8.7`, as the last four components converge in probability to the constants $(1, \rho, 1, 1)$ by `Theorem 6.1`), we obtain $\widehat{\sigma}^{2} \xrightarrow{d} 1 - 2\rho(\xi _ {1}/\xi _ {2}) + (\xi _ {1}/\xi _ {2})^{2} = 1 - \rho^{2} + (\xi _ {0}/\xi _ {2})^{2} = \frac{(1 - \rho^{2})\xi _ {2}^{2} + \xi _ {0}^{2}}{\xi _ {2}^{2}} \gt 0$ $ℙ$-a.s. Multiplying numerator and denominator of $T$ by $n^{-1/2}$ gives $T = \frac{(\widehat{\beta} _ {\mathrm{iv}} - \beta)\cdot\vert n^{-1/2}\sum _ {i=1}^{n}Z _ {i}X _ {i}\vert}{\sqrt{\widehat{\sigma}^{2}(n^{-1}\sum _ {i=1}^{n}Z _ {i}^{2})}} \xrightarrow{d} \frac{(\xi _ {1}/\xi _ {2})\vert\xi _ {2}\vert}{\sqrt{1 - 2\rho(\xi _ {1}/\xi _ {2}) + (\xi _ {1}/\xi _ {2})^{2}}} = \frac{\xi _ {1}\mathop{\mathrm{sgn}}\nolimits(\xi _ {2})}{\sqrt{1 - 2\rho(\xi _ {1}/\xi _ {2}) + (\xi _ {1}/\xi _ {2})^{2}}} = \frac{\xi _ {1}\xi _ {2}}{\sqrt{\xi _ {2}^{2} - 2\rho\xi _ {1}\xi _ {2} + \xi _ {1}^{2}}}$ (correcting the printed numerator $\xi _ {1}/\xi _ {2}$, which omitted multiplying by $\vert\xi _ {2}\vert$!). In particular, $T^{2} \xrightarrow{d} \frac{\xi _ {1}^{2}\xi _ {2}^{2}}{(1 - \rho^{2})\xi _ {2}^{2} + \xi _ {0}^{2}}$: when $\rho = 0$, $T^{2} \xrightarrow{d} \frac{\xi _ {1}^{2}\xi _ {2}^{2}}{\xi _ {1}^{2} + \xi _ {2}^{2}} \lt \xi _ {1}^{2} \sim \chi _ {1}^{2}$ *under-rejects* ($ℙ(\vert T\vert \gt 1.96) \lt 0.05$), whereas as ${\vert\rho\vert \to 1}$, $(1 - \rho^{2})\xi _ {2}^{2} + \xi _ {0}^{2} \xrightarrow{p} 0$ while $\xi _ {1}^{2}\xi _ {2}^{2} \to \xi _ {2}^{4} \gt 0$ a.s., so $\vert T\vert \xrightarrow{p} +\infty$ and the null rejection probability approaches ${1}$ (100% size distortion)!

**Note.** The bivariate CLT setup $(\xi _ 1, \xi _ 2)'$ with $\xi _ 0 = \xi _ 1 - \rho\xi _ 2$ precedes the IV ratio limit, and the Continuous Mapping Theorem and residual variance limit $\widehat{\sigma}^2$ connect the two parts of the statement. Section 12.35 Identification Failure. Source passage: Ch_12/Ch_12.md, lines 2591-2595, 2607-2607, 2619-2623; proof lines 2572-2589, 2597-2605, 2609-2617; manuscript p. 386.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Phillips, Peter C. B. (1989): “Partially identified econometric models,” *Econometric Theory*, 5, 181-240. · [DOI 10.1017/s0266466600012408](https://doi.org/10.1017/s0266466600012408) (3) Staiger, Douglas and James H. Stock (1997): “Instrumental variables regression with weak instruments,” *Econometrica,* 65, 557-586. · [DOI 10.2307/2171753](https://doi.org/10.2307/2171753)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/LATEAndWeakInstruments.lean#L449-L1415)

---

### Definition (12.36 Staiger-Stock local-to-zero weak instrument specification)

**Depends on:** Definition (12.2 structural equation and endogeneity), Definition (12.7 linear reduced form and least squares estimators)

**Statement.**
To simplify the exposition we assume that there are no included exogenous variables (no $X _ {1}$ ) so we write $X _ {2}, Z _ {2}$, and $\beta _ {2}$ simply as $X, Z$, and $\beta$. The model is

$$
    \begin{aligned}
    & Y=X^{\prime} \beta+e \cr
    & X=\Gamma^{\prime} Z+u _ {2} .
    \end{aligned}
$$

Recall the reduced form error vector $u=\left(u _ {1}, u _ {2}\right)$ and its covariance matrix

$$
    𝔼\left[u u^{\prime}\right]=\Sigma=\left[\begin{array}{ll}
    \Sigma _ {11} & \Sigma _ {12} \cr
    \Sigma _ {21} & \Sigma _ {22}
    \end{array}\right] .
$$

Recall that the structural error is $e=u _ {1}-\beta^{\prime} u _ {2}=\gamma^{\prime} u$ where $\gamma=(1,-\beta)$ which has variance $𝔼\left[e^{2} \mid Z\right]=$ $\gamma^{\prime} \Sigma \gamma$. Also define the covariance $\Sigma _ {2 e}=𝔼\left[u _ {2} e \mid Z\right]=\Sigma _ {21}-\Sigma _ {22} \beta$.

In Section 12.35 we assumed complete identification failure in the sense that $\Gamma=0$. We now want to assume that identification does not completely fail but is weak in the sense that $\Gamma$ is small. A rich asymptotic distribution theory has been developed to understand this setting by modeling $\Gamma$ as "local-to-zero". The seminal contribution is Staiger and Stock (1997). The theory was extended to nonlinear GMM estimation by Stock and Wright (2000).

The technical device introduced by Staiger and Stock (1997) is to assume that the reduced form parameter is **local-to-zero**, specifically

$$
    \Gamma=n^{-1 / 2} 𝑪 \qquad (12.71)
$$

where $𝑪$ is a free matrix. The $n^{-1 / 2}$ scaling is picked because it provides just the right balance to allow a useful distribution theory. The local-to-zero assumption (12.71) is not meant to be taken literally but rather is meant to be a useful distributional approximation. The parameter $𝑪$ indexes the degree of identification. Larger $\Vert 𝑪\Vert$ implies stronger identification; smaller $\Vert 𝑪\Vert$ implies weaker identification.

**Note (addendum).** Mathematical completion: Rigorously, because $\Gamma = \Gamma _ {n} = n^{-1/2}𝑪$ in (12.71) depends on the sample size $n$, the Staiger and Stock (1997, Section 2.B) weak-instrument model is a **triangular array** of observables $(Y _ {ni}, X _ {ni}, Z _ {i}) _ {1 \le i \le n,\thinspace n \ge 1}$ generated from an $n$-invariant i.i.d. sequence $(u _ {1i}, u _ {2i}, Z _ {i}) _ {i \ge 1}$ (with $e _ {i} = u _ {1i} - u _ {2i}^{\prime}\beta$ also $n$-invariant!) via $X _ {ni} := n^{-1/2}𝑪^{\prime}Z _ {i} + u _ {2i} \in ℝ^{k}$ and $Y _ {ni} := X _ {ni}^{\prime}\beta + e _ {i} \in ℝ$, where $𝑪 \in ℝ^{\ell \times k}$ is a fixed matrix. Two minor notation points in the middle paragraph: write the column vector $\gamma := (1, -\beta^{\prime})^{\prime} \in ℝ^{1 + k}$ (printed $\gamma = (1, -\beta){}$), and note that writing $𝔼[e^{2} \mid Z] = \gamma^{\prime}\Sigma\gamma$ and $\Sigma _ {2e} = 𝔼[u _ {2}e \mid Z]$ implicitly assumes conditional homoskedasticity $𝔼[uu^{\prime} \mid Z] = \Sigma$, whereas `Theorem 12.18` actually holds under unconditional $\Sigma := 𝔼[uu^{\prime}] \gt 0$ and $\Sigma _ {2e} := 𝔼[u _ {2}e] = \Sigma _ {21} - \Sigma _ {22}\beta$ with general heteroskedastic score covariance $𝔼[uu^{\prime} \otimes ZZ^{\prime}]$!

**Note.** Defines the Staiger-Stock (1997) weak-instrument drift $\Gamma = n^{-1/2}𝑪$ in (12.71) for the model without included exogenous regressors, with reduced-form error covariance $\Sigma$ and $\Sigma _ {2e} = \Sigma _ {21} - \Sigma _ {22}\beta$. Section 12.36 Weak Instruments. Source passage: Ch_12/Ch_12.md, lines 2631-2659; manuscript p. 387.

**Note (references).** (1) Staiger, Douglas and James H. Stock (1997): “Instrumental variables regression with weak instruments,” *Econometrica,* 65, 557-586. · [DOI 10.2307/2171753](https://doi.org/10.2307/2171753) (2) Stock, James H. and Jonathan H. Wright (2000): “GMM with weak identification,” *Econometrica,* 68, 1055-1096. · [DOI 10.1111/1468-0262.00151](https://doi.org/10.1111/1468-0262.00151)

---

### Theorem 12.18

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.13 limited information maximum likelihood estimator), Result (12.13 k-class representation of the LIML estimator), Definition (12.36 Staiger-Stock local-to-zero weak instrument specification)

**Regime.** i.i.d. weak-instrument asymptotics Gamma = n^{-1/2} C in (12.71) with Q_Z = E[ZZ'] > 0, E[uu'] = Sigma > 0, and CLT n^{-1/2} sum Z_i u_i' ->\_d xi = [xi_1, xi_2]

**Delivers.** inconsistency of OLS and non-normal random limiting distributions for 2SLS (12.72) and LIML under weak instruments

**Statement.**
**Theorem 12.18** Under (12.71),

$$
    \begin{gathered}
    \widehat{\beta} _ {\mathrm{ols}}-\beta \underset{p}{\longrightarrow} \Sigma _ {22}^{-1} \Sigma _ {2 e} \cr
    \widehat{\beta} _ {2 \mathrm{sls}}-\beta \underset{d}{\longrightarrow}\left(\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)\right)^{-1}\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1} \xi _ {e}
    \end{gathered}
$$

and

$$
    \begin{aligned}
    & \widehat{\beta} _ {\mathrm{liml}}-\beta \underset{d}{\longrightarrow}\left(\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)-\mu^{\ast} \Sigma _ {22}\right)^{-1} \cr
    & \times\left(\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1} \xi _ {e}-\mu^{\ast} \boldsymbol{\Sigma} _ {2 e}\right)
    \end{aligned}
$$

where

$$
    \mu^{\ast}=\min _ {\gamma} \frac{\gamma^{\prime}\left(𝑸 _ {Z} 𝑪 \bar{\beta}+\xi\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪 \bar{\beta}+\xi\right) \gamma}{\gamma^{\prime} \Sigma \gamma}
$$

and $\bar{\beta}=\left[\beta, 𝑰 _ {k}\right]$.

**Referenced equations:**

$$
    \Gamma=n^{-1 / 2} 𝑪 \qquad (12.71)
$$

**Proof.**
We now derive the asymptotic distribution of the least squares, 2SLS, and LIML estimators under the local-to-unity assumption (12.71).

The least squares estimator satisfies

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{ols}}-\beta & =\left(n^{-1} 𝑿^{\prime} 𝑿\right)^{-1}\left(n^{-1} 𝑿^{\prime} 𝒆\right) \cr
    & =\left(n^{-1} 𝑼 _ {2}^{\prime} 𝑼 _ {2}\right)^{-1}\left(n^{-1} 𝑼 _ {2}^{\prime} 𝒆\right)+o _ {p}(1) \cr
    & \xrightarrow[p]{ } \Sigma _ {22}^{-1} \Sigma _ {2 e} .
    \end{aligned}
$$

Thus the least squares estimator is inconsistent for $\beta$.

To examine the 2SLS estimator, by the central limit theorem

$$
    \frac{1}{\sqrt{n}} \sum _ {i=1}^{n} Z _ {i} u _ {i}^{\prime} \underset{d}{\longrightarrow} \xi=\left[\xi _ {1}, \xi _ {2}\right]
$$

where

$$
    \mathop{\mathrm{vec}}\nolimits(\xi) \sim \mathrm{N}\left(0, 𝔼\left[u u^{\prime} \otimes Z Z^{\prime}\right]\right) .
$$

This implies

$$
    \frac{1}{\sqrt{n}} 𝒁^{\prime} 𝒆 \underset{d}{\longrightarrow} \xi _ {e}=\xi \gamma .
$$

We also find that

$$
    \frac{1}{\sqrt{n}} 𝒁^{\prime} 𝑿=\frac{1}{n} 𝒁^{\prime} 𝒁 𝑪+\frac{1}{\sqrt{n}} 𝒁^{\prime} 𝑼 _ {2} \underset{d}{\longrightarrow} 𝑸 _ {Z} 𝑪+\xi _ {2} .
$$

Thus

$$
    𝑿^{\prime} 𝑷 _ {𝒁} 𝑿=\left(\frac{1}{\sqrt{n}} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\left(\frac{1}{\sqrt{n}} 𝒁^{\prime} 𝑿\right) \xrightarrow[d]{ }\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)
$$

and

$$
    𝑿^{\prime} 𝑷 _ {𝒁} 𝒆=\left(\frac{1}{\sqrt{n}} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\left(\frac{1}{\sqrt{n}} 𝒁^{\prime} 𝒆\right) \xrightarrow[d]{ }\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1} \xi _ {e} .
$$

We find that the 2SLS estimator has the asymptotic distribution

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}}-\beta & =\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝒆\right) \cr
    & \xrightarrow[d]{ }\left(\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)\right)^{-1}\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1} \xi _ {e} . \qquad (12.72)
    \end{aligned}
$$

As in the case of complete identification failure we find that $\widehat{\beta} _ {2 \text { sls }}$ is inconsistent for $\beta$, it is asymptotically random, and its asymptotic distribution is non-normal. The distortion is affected by the coefficient $𝑪$. As $\Vert 𝑪\Vert \rightarrow \infty$ the distribution in (12.72) converges in probability to zero suggesting that $\widehat{\beta} _ {2 \text { sls }}$ is consistent for $\beta$. This corresponds to the classic "strong identification" context.

Now consider the LIML estimator. The reduced form is $\overrightarrow{𝒀}=𝒁 \Pi+𝑼$. This implies $𝑴 _ {𝒁} \overrightarrow{𝒀}=𝑴 _ {𝒁} 𝑼$ and by standard asymptotic theory

$$
    \frac{1}{n} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀}=\frac{1}{n} 𝑼^{\prime} 𝑴 _ {𝒁} 𝑼 \xrightarrow[p]{ } \Sigma=𝔼\left[u u^{\prime}\right] .
$$

Define $\bar{\beta}=\left[\beta, 𝑰 _ {k}\right]$ so that the reduced form coefficients equal $\Pi=[\boldsymbol{\Gamma} \beta, \boldsymbol{\Gamma}]=n^{-1 / 2} 𝑪 \bar{\beta}$. Then

$$
    \frac{1}{\sqrt{n}} 𝒁^{\prime} \overrightarrow{𝒀}=\frac{1}{n} 𝒁^{\prime} 𝒁 𝑪 \bar{\beta}+\frac{1}{\sqrt{n}} 𝒁^{\prime} 𝑼 \underset{d}{\longrightarrow} 𝑸 _ {Z} 𝑪 \bar{\beta}+\xi
$$

and

$$
    \overrightarrow{𝒀}^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \overrightarrow{𝒀} \underset{d}{\longrightarrow}\left(𝑸 _ {Z} 𝑪 \bar{\beta}+\xi\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪 \bar{\beta}+\xi\right) \text {. }
$$

This allows us to calculate that by the continuous mapping theorem

$$
    \begin{aligned}
    n \widehat{\mu} & =\min _ {\boldsymbol{\gamma}} \frac{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \overrightarrow{𝒀} \gamma}{\gamma^{\prime} \frac{1}{n} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀} \gamma} \cr
    & \underset{d}{\longrightarrow} \min _ {\gamma} \frac{\gamma^{\prime}\left(𝑸 _ {Z} 𝑪 \bar{\beta}+\xi\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪 \bar{\beta}+\xi\right) \gamma}{\gamma^{\prime} \Sigma \gamma} \cr
    & =\mu^{\ast}
    \end{aligned}
$$

say, which is a function of $\xi$ and thus random. We deduce that the asymptotic distribution of the LIML estimator is

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{liml}}-\beta & =\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿-n \widehat{\mu} \frac{1}{n} 𝑿^{\prime} 𝑴 _ {𝒁} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝒆-n \widehat{\mu} \frac{1}{n} 𝑿^{\prime} 𝑴 _ {𝒁} 𝒆\right) \cr
    & \xrightarrow[d]{ }\left(\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1}\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)-\mu^{\ast} \Sigma _ {22}\right)^{-1}\left(\left(𝑸 _ {Z} 𝑪+\xi _ {2}\right)^{\prime} 𝑸 _ {Z}^{-1} \xi _ {e}-\mu^{\ast} \Sigma _ {2 e}\right) .
    \end{aligned}
$$

Similarly to 2SLS, the LIML estimator is inconsistent for $\beta$, is asymptotically random, and non-normally distributed.

We summarize.

**Note (printed slip).** The opening sentence of the derivation refers to 'the local-to-unity assumption (12.71)'; read 'the local-to-zero assumption (12.71)'.

**Note (addendum).** Mathematical completion: State exact `Mathlib` hypotheses for the Staiger and Stock (1997, Theorem 1) triangular array $(Y _ {ni}, X _ {ni}, Z _ {i}) _ {1 \le i \le n}$ under (12.71) ($\ell \ge k \ge 1$): assume $(u _ {i}, Z _ {i}) _ {i \ge 1}$ are i.i.d. with $u _ {i} = (u _ {1i}, u _ {2i}^{\prime})^{\prime} \in ℝ^{1 + k}$, $𝔼[Z _ {i}u _ {i}^{\prime}] = 0$, $𝔼\Vert u\Vert^{2} \lt \infty$, $𝔼\Vert Z\Vert^{2} \lt \infty$, $𝔼[\Vert Z\Vert^{2}\Vert u\Vert^{2}] \lt \infty$ (implied by $𝔼\Vert u\Vert^{4} \lt \infty$ and $𝔼\Vert Z\Vert^{4} \lt \infty$), $𝑸 _ {Z} := 𝔼[ZZ^{\prime}] \gt 0$, $\Sigma := 𝔼[uu^{\prime}] \gt 0$ (hence $\Sigma _ {22} \gt 0$), and $𝔼[u _ {2}u _ {2}^{\prime} \otimes ZZ^{\prime}] \gt 0$ (ensuring the limiting $\ell \times k$ Gaussian matrix $𝑸 _ {Z}𝑪 + \xi _ {2}$ has full column rank $k$ $ℙ$-a.s., and for LIML assume $𝔼[uu^{\prime} \otimes ZZ^{\prime}] \gt 0$ so the minimum generalized eigenvalue $\mu^{\ast}$ of the $(1 + k) \times (1 + k)$ continuous random pencil is a.s. simple with $\widehat{\gamma} _ {1}^{\ast} \neq 0$!). Complete verification of every step and the weak-IV bias toward OLS: (1) *OLS inconsistency*: Substituting $𝑿 = n^{-1/2}𝒁𝑪 + 𝑼 _ {2}$ gives $n^{-1}𝑿^{\prime}𝑿 = n^{-2}𝑪^{\prime}𝒁^{\prime}𝒁𝑪 + n^{-3/2}(𝑪^{\prime}𝒁^{\prime}𝑼 _ {2} + 𝑼 _ {2}^{\prime}𝒁𝑪) + n^{-1}𝑼 _ {2}^{\prime}𝑼 _ {2} = O _ {p}(n^{-1}) + O _ {p}(n^{-1}) + \Sigma _ {22} + o _ {p}(1) \xrightarrow{p} \Sigma _ {22} \gt 0$ and $n^{-1}𝑿^{\prime}𝒆 = n^{-3/2}𝑪^{\prime}𝒁^{\prime}𝒆 + n^{-1}𝑼 _ {2}^{\prime}𝒆 = O _ {p}(n^{-1}) + \Sigma _ {2e} + o _ {p}(1) \xrightarrow{p} \Sigma _ {2e}$. (2) *2SLS limit and bias toward OLS*: Since $\mathop{\mathrm{vec}}\nolimits(Z _ {i}u _ {i}^{\prime}) = (u _ {i} \otimes Z _ {i}) \in L^{2}(ℙ)$ with mean ${0}$ and covariance $𝔼[uu^{\prime} \otimes ZZ^{\prime}]$, `Theorem 6.3` gives $n^{-1/2}𝒁^{\prime}𝑼 \xrightarrow{d} \xi = [\xi _ {1}, \xi _ {2}]$. Because $\lbrace 𝑴 \in ℝ^{\ell \times k} : \mathop{\mathrm{rank}}\nolimits(𝑴) \lt k\rbrace$ is a proper real-algebraic variety of Lebesgue measure zero and $\mathop{\mathrm{vec}}\nolimits(𝑸 _ {Z}𝑪 + \xi _ {2})$ has a non-degenerate Gaussian density on $ℝ^{\ell k}$, $ℙ\big(\det((𝑸 _ {Z}𝑪 + \xi _ {2})^{\prime}𝑸 _ {Z}^{-1}(𝑸 _ {Z}𝑪 + \xi _ {2})) \gt 0\big) = 1$, so the inverse map is continuous off a null set of the limit and `Theorem 6.7` justifies (12.72)! Moreover, under conditional homoskedasticity $𝔼[uu^{\prime} \mid Z] = \Sigma$, $\xi _ {e} = \xi(1, -\beta^{\prime})^{\prime}$ decomposes orthogonally as $\xi _ {e} = \xi _ {2}\Sigma _ {22}^{-1}\Sigma _ {2e} + \xi _ {e \cdot 2}$ with $\xi _ {e \cdot 2} \perp \xi _ {2}$ (independent), so the conditional mean of the 2SLS weak-IV limit given $\xi _ {2}$ equals $(𝑾 _ {2}^{\prime}𝑾 _ {2})^{-1}𝑾 _ {2}^{\prime}𝑸 _ {Z}^{-1/2}\xi _ {2}\Sigma _ {22}^{-1}\Sigma _ {2e}$ where $𝑾 _ {2} := 𝑸 _ {Z}^{1/2}𝑪 + 𝑸 _ {Z}^{-1/2}\xi _ {2}$—which equals the exact OLS inconsistency $\Sigma _ {22}^{-1}\Sigma _ {2e}$ when $𝑪 = 0$ and has the ratio-of-expectations approximation $\ell(𝑪^{\prime}𝑸 _ {Z}𝑪 + \ell\Sigma _ {22})^{-1}\Sigma _ {2e}$ (equal to $\frac{\ell}{\mu^{2} + \ell}\Sigma _ {22}^{-1}\Sigma _ {2e}$ with $\mu^{2} := 𝑪^{\prime}𝑸 _ {Z}𝑪/\Sigma _ {22}$ when $k = 1$)! (3) *LIML limit*: Note $\bar{\beta} = [\beta, 𝑰 _ {k}] \in ℝ^{k \times (1 + k)}$ gives $\overrightarrow{𝒀} = [𝒀 _ {1}, 𝑿] = n^{-1/2}𝒁𝑪\bar{\beta} + 𝑼$, so $n^{-1}\overrightarrow{𝒀}^{\prime}𝑴 _ {𝒁}\overrightarrow{𝒀} = n^{-1}𝑼^{\prime}𝑼 - n^{-1}(n^{-1/2}𝑼^{\prime}𝒁)(n^{-1}𝒁^{\prime}𝒁)^{-1}(n^{-1/2}𝒁^{\prime}𝑼) = \Sigma + o _ {p}(1) - O _ {p}(n^{-1}) \xrightarrow{p} \Sigma \gt 0$. Continuity of the minimum generalized eigenvalue (`Result (A.15 generalized extrema of quadratic forms)`; Horn and Johnson (2012, Corollary 6.3.8)) gives $n\widehat{\mu} \xrightarrow{d} \mu^{\ast}$, and a.s. strict interlacing $\mu^{\ast} \lt \min _ {v \neq 0}\frac{v^{\prime}𝑾 _ {2}^{\prime}𝑾 _ {2}v}{v^{\prime}\Sigma _ {22}v}$ under continuous non-degenerate $\xi$ ensures $(𝑸 _ {Z}𝑪 + \xi _ {2})^{\prime}𝑸 _ {Z}^{-1}(𝑸 _ {Z}𝑪 + \xi _ {2}) - \mu^{\ast}\Sigma _ {22} \gt 0$ $ℙ$-a.s. When included exogenous regressors $X _ {1} = Z _ {1}$ are present, all three limits hold verbatim after replacing $Z$ with $\widetilde{Z} _ {2} = Z _ {2} - 𝑸 _ {Z _ {2}Z _ {1}}𝑸 _ {Z _ {1}Z _ {1}}^{-1}Z _ {1}$ via FWL.

**Note.** The derivations for OLS, 2SLS, and LIML (defining $𝑸 _ Z = \mathop{\mathrm{plim}}\nolimits n^{-1}𝒁'𝒁$, $\xi$, and $\xi _ e = \xi(1, -\beta')'$) precede the theorem box in Section 12.36. Section 12.36 Weak Instruments. Source passage: Ch_12/Ch_12.md, lines 2763-2787; proof lines 2661-2761; manuscript p. 389.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Staiger, Douglas and James H. Stock (1997): “Instrumental variables regression with weak instruments,” *Econometrica,* 65, 557-586. · [DOI 10.2307/2171753](https://doi.org/10.2307/2171753)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/WeakIVLIML.lean#L157-L229)

---

[Previous part](part_11.md) · [Next part](part_13.md)
