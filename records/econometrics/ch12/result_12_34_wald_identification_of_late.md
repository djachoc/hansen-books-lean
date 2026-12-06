[Econometrics: records](../README.md) / [`ch12`](README.md)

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
