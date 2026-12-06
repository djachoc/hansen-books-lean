[Econometrics: records](../README.md) / [`ch12`](../ch12.md) / part 2 of 14

### Definition (12.9 instrumental variables and indirect least squares estimators)

**Depends on:** Definition 12.1, Definition (12.5 included and excluded exogenous variables and identification order), Definition (12.7 linear reduced form and least squares estimators)

**Statement.**
In this section we consider the special case where the model is just-identified so that $\ell=k$.

The assumption that $Z$ is an instrumental variable implies that $𝔼[Z e]=0$. Making the substitution $e=Y _ {1}-X^{\prime} \beta$ we find $𝔼\left[Z\left(Y _ {1}-X^{\prime} \beta\right)\right]=0$. Expanding,

$$
    𝔼\left[Z Y _ {1}\right]-𝔼\left[Z X^{\prime}\right] \beta=0 .
$$

This is a system of $\ell=k$ equations and $k$ unknowns. Solving for $\beta$ we find

$$
    \beta=\left(𝔼\left[Z X^{\prime}\right]\right)^{-1} 𝔼\left[Z Y _ {1}\right] .
$$

This requires that the matrix $𝔼\left[Z X^{\prime}\right]$ is invertible, which holds under (12.7) or equivalently (12.23).

The **instrumental variables (IV)** estimator $\beta$ replaces population by sample moments. We find

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{iv}} & =\left(\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} Y _ {1 i}\right) \cr
    & =\left(\sum _ {i=1}^{n} Z _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} Z _ {i} Y _ {1 i}\right) . \qquad (12.24)
    \end{aligned}
$$

More generally, given any variable $W \in ℝ^{k}$ it is common to refer to the estimator

$$
    \widehat{\beta} _ {\mathrm{iv}}=\left(\sum _ {i=1}^{n} W _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} W _ {i} Y _ {1 i}\right)
$$

as the IV estimator for $\beta$ using the instrument $W$.

Alternatively, recall that when $\ell=k$ the structural parameter can be written as a function of the reduced form parameters as $\beta=\bar{\Gamma}^{-1} \lambda$. Replacing $\bar{\Gamma}$ and $\lambda$ by their least squares estimators (12.18)-(12.19) we can construct what is called the **Indirect Least Squares (ILS)** estimator. Using the matrix algebra representations

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{ils}} & =\widehat{\bar{\Gamma}}^{-1} \widehat{\lambda} \cr
    & =\left(\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑿\right)\right)^{-1}\left(\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝒀 _ {1}\right)\right) \cr
    & =\left(𝒁^{\prime} 𝑿\right)^{-1}\left(𝒁^{\prime} 𝒁\right)\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝒀 _ {1}\right) \cr
    & =\left(𝒁^{\prime} 𝑿\right)^{-1}\left(𝒁^{\prime} 𝒀 _ {1}\right) .
    \end{aligned}
$$

We see that this equals the IV estimator (12.24). Thus the ILS and IV estimators are identical.

Given the IV estimator we define the residual $\widehat{e} _ {i}=Y _ {1 i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{iv}}$. It satisfies

$$
    𝒁^{\prime} \widehat{𝒆}=𝒁^{\prime} 𝒀 _ {1}-𝒁^{\prime} 𝑿\left(𝒁^{\prime} 𝑿\right)^{-1}\left(𝒁^{\prime} 𝒀 _ {1}\right)=0 . \qquad (12.25)
$$

Since $Z$ includes an intercept this means that the residuals sum to zero and are uncorrelated with the included and excluded instruments.

**Referenced equations:**

$$
    \begin{aligned}
    \mathop{\mathrm{rank}}\nolimits\left(𝔼\left[Z X^{\prime}\right]\right) & =k . \qquad (12.7)
    \end{aligned}
$$

$$
    \mathop{\mathrm{rank}}\nolimits\left(𝔼\left[Z X^{\prime}\right]\right)=k \qquad (12.23)
$$

$$
    \begin{aligned}
    \widehat{\Gamma} & =\left(\sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} Z _ {i} Y _ {2 i}^{\prime}\right)  \qquad (12.18)
    \end{aligned}
$$

$$
    \begin{aligned}
    \widehat{\lambda} & =\left(\sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} Z _ {i} Y _ {1 i}\right) . \qquad (12.19)
    \end{aligned}
$$

**Note (printed slip).** The sentence introducing (12.24) prints 'The instrumental variables (IV) estimator $\beta$ replaces population by sample moments'; read $\text{'}\widehat{\beta} _ {\mathrm{iv}}$' (or 'estimator of $\beta$') in place of $\text{'}\beta$'.

**Note (addendum).** Mathematical completion: Finite-sample existence and uniqueness of the estimators in Section 12.9 require slightly different sample rank conditions: (1) The just-identified IV estimator $\widehat{\beta} _ {\mathrm{iv}} = (𝒁^{\prime}𝑿)^{-1}(𝒁^{\prime}𝒀 _ {1})$ in (12.24) exists and is unique if and only if the $k \times k$ cross-product matrix $𝒁^{\prime}𝑿 = \sum _ {i=1}^{n}Z _ {i}X _ {i}^{\prime}$ is nonsingular ($\det(𝒁^{\prime}𝑿) \neq 0$, which necessitates $n \ge k$, $\mathop{\mathrm{rank}}\nolimits(𝒁) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ since $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) \le \min(\mathop{\mathrm{rank}}\nolimits(𝒁), \mathop{\mathrm{rank}}\nolimits(𝑿)){}$). (2) Forming the Indirect Least Squares (ILS) estimator $\widehat{\beta} _ {\mathrm{ils}} = \widehat{\bar{\Gamma}}^{-1}\widehat{\lambda}$ via the intermediate reduced-form OLS matrices $(\widehat{\bar{\Gamma}}, \widehat{\lambda})$ requires both $\det(𝒁^{\prime}𝒁) \neq 0$ and $\det(\widehat{\bar{\Gamma}}) \neq 0$; however, since $\det(𝒁^{\prime}𝑿) \neq 0 \implies \mathop{\mathrm{rank}}\nolimits(𝒁) = k \implies 𝒁^{\prime}𝒁 \gt 0$ (`Theorem A.4`) and $\det(\widehat{\bar{\Gamma}}) = \det(𝒁^{\prime}𝒁)^{-1}\det(𝒁^{\prime}𝑿) \neq 0$, the domain $\lbrace\det(𝒁^{\prime}𝑿) \neq 0\rbrace$ on which $\widehat{\beta} _ {\mathrm{iv}}$ exists actually coincides identically with the domain on which $\widehat{\beta} _ {\mathrm{ils}}$ exists! (3) In (12.25), $𝒁^{\prime}\widehat{𝒆} = 0$ implies $\sum _ {i=1}^{n}\widehat{e} _ {i} = 0$ if and only if the constant vector $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝒁)$ (e.g., $Z$ contains an intercept); unlike OLS, IV residuals need not satisfy $\widehat{𝒀} _ {1}^{\prime}\widehat{𝒆} = (𝑿\widehat{\beta} _ {\mathrm{iv}})^{\prime}\widehat{𝒆} = 0$, so the total sum of squares does not decompose additively into nonnegative explained and residual sums of squares and standard $R^{2} = 1 - \widehat{𝒆}^{\prime}\widehat{𝒆}/\sum _ {i=1}^{n}(Y _ {1i} - \bar{Y} _ {1})^{2}$ can be strictly negative.

**Note.** Defines the just-identified ($\ell = k$) IV estimator $\widehat{\beta} _ {\mathrm{iv}} = (𝒁'𝑿)^{-1}(𝒁'𝒀 _ 1)$ in (12.24), shows its algebraic identity with the Indirect Least Squares (ILS) estimator $\widehat{\bar{\Gamma}}^{-1}\widehat{\lambda}$, and states the sample orthogonality condition $𝒁'\widehat{𝒆} = 0$ in (12.25). Section 12.9 Instrumental Variables Estimator. Source passage: Ch_12/Ch_12.md, lines 450-502; manuscript p. 341.

---

### Result (12.10 demeaned representation of the IV estimator)

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators)

**Regime.** deterministic sample algebra; just-identified IV model containing an intercept in both X and Z

**Delivers.** algebraic identity expressing the slope IV estimator in terms of demeaned variables (12.26)

**Statement.**

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{iv}} & =\left(\sum _ {i=1}^{n} Z _ {i}\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} Z _ {i}\left(Y _ {1 i}-\bar{Y} _ {1}\right)\right) \cr
    & =\left(\sum _ {i=1}^{n}\left(Z _ {i}-\bar{Z}\right)\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n}\left(Z _ {i}-\bar{Z}\right)\left(Y _ {1 i}-\bar{Y} _ {1}\right)\right) . \qquad (12.26)
    \end{aligned}
$$

Thus the demeaning equations for least squares carry over to the IV estimator. The coefficient estimator $\widehat{\beta} _ {\mathrm{iv}}$ is a function only of the demeaned data.

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\beta} & =\left(\sum _ {i=1}^{n} X _ {i}\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-\bar{Y}\right)\right) \cr
    & =\left(\sum _ {i=1}^{n}\left(X _ {i}-\bar{X}\right)\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n}\left(X _ {i}-\bar{X}\right)\left(Y _ {i}-\bar{Y}\right)\right) . \qquad (3.18)
    \end{aligned}
$$

$$
    𝒁^{\prime} \widehat{𝒆}=𝒁^{\prime} 𝒀 _ {1}-𝒁^{\prime} 𝑿\left(𝒁^{\prime} 𝑿\right)^{-1}\left(𝒁^{\prime} 𝒀 _ {1}\right)=0 . \qquad (12.25)
$$

**Proof.**
Does the well-known demeaned representation for linear regression (3.18) carry over to the IV estimator? To see, write the linear projection equation in the format $Y _ {1}=X^{\prime} \beta+\alpha+e$ where $\alpha$ is the intercept and $X$ does not contain a constant. Similarly, partition the instrument as $(1, Z)$ where $Z$ does not contain a constant. We can write the IV estimator for the $i^{t h}$ equation as

$$
    Y _ {1 i}=X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{iv}}+\widehat{\alpha} _ {\mathrm{iv}}+\widehat{e} _ {i} .
$$

The orthogonality (12.25) implies the two-equation system

$$
    \begin{aligned}
    & \sum _ {i=1}^{n}\left(Y _ {1 i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{iv}}-\widehat{\alpha} _ {\mathrm{iv}}\right)=0 \cr
    & \sum _ {i=1}^{n} Z _ {i}\left(Y _ {1 i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathrm{iv}}-\widehat{\alpha} _ {\mathrm{iv}}\right)=0 .
    \end{aligned}
$$

The first equation implies $\widehat{\alpha} _ {\mathrm{iv}}=\overline{Y _ {1}}-\bar{X}^{\prime} \widehat{\beta} _ {\mathrm{iv}}$. Substituting into the second equation

$$
    \sum _ {i=1}^{n} Z _ {i}\left(\left(Y _ {1 i}-\overline{Y _ {1}}\right)-\left(X _ {i}-\bar{X}\right)^{\prime} \widehat{\beta} _ {\mathrm{iv}}\right)
$$

and solving for $\widehat{\beta} _ {\mathrm{iv}}$ we find

**Note (printed slip).** In the derivation preceding (12.26), the substituted orthogonality display $\sum _ {i=1}^n Z _ i((Y _ {1i} - \overline{Y _ 1}) - (X _ i - \bar{X})'\widehat{\beta} _ {\mathrm{iv}})$ omits $\text{'}= 0$' on the right-hand side.

**Note (addendum).** Mathematical completion: Exact finite-sample hypotheses for (12.26) are $n \ge k + 1$ (where $k = \mathop{\mathrm{dim}}\nolimits(X) = \mathop{\mathrm{dim}}\nolimits(Z)$ denotes the number of *non-constant* slope regressors/instruments in the partitioned system $Y _ {1i} = \alpha + X _ {i}^{\prime}\beta + e _ {i}$ with instrument $(1, Z _ {i}^{\prime})^{\prime} \in ℝ^{1 + k}$) and nonsingularity $\det\big(\sum _ {i=1}^{n}(Z _ {i} - \bar{Z})(X _ {i} - \bar{X})^{\prime}\big) \neq 0$. Complete verification of both equalities in (12.26): (1) Since $\sum _ {i=1}^{n}(X _ {i} - \bar{X})^{\prime} = n\bar{X}^{\prime} - n\bar{X}^{\prime} = 0$ and $\sum _ {i=1}^{n}(Y _ {1i} - \bar{Y} _ {1}) = n\bar{Y} _ {1} - n\bar{Y} _ {1} = 0$, subtracting $0 = \bar{Z}\sum _ {i=1}^{n}(X _ {i} - \bar{X})^{\prime}$ and $0 = \bar{Z}\sum _ {i=1}^{n}(Y _ {1i} - \bar{Y} _ {1})$ gives $\sum _ {i=1}^{n}Z _ {i}(X _ {i} - \bar{X})^{\prime} = \sum _ {i=1}^{n}(Z _ {i} - \bar{Z})(X _ {i} - \bar{X})^{\prime} = 𝒁^{\prime}𝑴 _ {𝟏}𝑿$ and $\sum _ {i=1}^{n}Z _ {i}(Y _ {1i} - \bar{Y} _ {1}) = \sum _ {i=1}^{n}(Z _ {i} - \bar{Z})(Y _ {1i} - \bar{Y} _ {1}) = 𝒁^{\prime}𝑴 _ {𝟏}𝒀 _ {1}$, where $𝑴 _ {𝟏} := 𝑰 _ {n} - n^{-1}𝟏 _ {n}𝟏 _ {n}^{\prime}$ is the centering projection matrix. (2) By Schur's determinant identity (`Theorem A.1`, part 5, applied after the symmetric block permutation that moves the invertible scalar block $n$ to the lower-right corner, which leaves the determinant unchanged), the $(1 + k) \times (1 + k)$ full IV matrix $\widetilde{𝒁}^{\prime}\widetilde{𝑿} = \bigl[\substack{n\cr n\bar{Z}}\mkern4mu \substack{n\bar{X}^{\prime}\cr 𝒁^{\prime}𝑿}\bigr]$ satisfies $\det(\widetilde{𝒁}^{\prime}\widetilde{𝑿}) = n\det(𝒁^{\prime}𝑿 - n\bar{Z}\bar{X}^{\prime}) = n\det(𝒁^{\prime}𝑴 _ {𝟏}𝑿)$, so the full $(1 + k)$-dimensional IV estimator $(\widehat{\alpha} _ {\mathrm{iv}}, \widehat{\beta} _ {\mathrm{iv}}^{\prime})^{\prime}$ exists and is unique if and only if $\det(𝒁^{\prime}𝑴 _ {𝟏}𝑿) \neq 0$, in which case solving the block system yields $\widehat{\beta} _ {\mathrm{iv}} = (𝒁^{\prime}𝑴 _ {𝟏}𝑿)^{-1}(𝒁^{\prime}𝑴 _ {𝟏}𝒀 _ {1})$ and $\widehat{\alpha} _ {\mathrm{iv}} = \bar{Y} _ {1} - \bar{X}^{\prime}\widehat{\beta} _ {\mathrm{iv}}$. Dropping the constant from the instrument list while keeping it in the structural equation (or vice versa) breaks dimension/centering symmetry and invalidates (12.26).

**Note.** The algebraic derivation from the partitioned orthogonality equations precedes (12.26). Section 12.10 Demeaned Representation. Source passage: Ch_12/Ch_12.md, lines 560-567; proof lines 537-558; manuscript p. 343.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L711-L874)

---

### Result (12.11 Wald binary-instrument identification formula)

**Depends on:** Definition (12.4 exogenous regressor and partitioned structural equation), Definition 12.1

**Regime.** bivariate structural model Y = X beta + alpha + e with binary instrument Z in {0, 1}, E[e &#124; Z] = 0, and E[X &#124; Z = 1] != E[X &#124; Z = 0]

**Delivers.** closed-form ratio-of-conditional-mean-differences representation (12.27) for the structural slope beta

**Statement.**
In many cases including the Card proximity example the excluded instrument is a binary (dummy) variable. Let's focus on that case and suppose that the model has just one endogenous regressor and no other regressors beyond the intercept. The model can be written as $Y=X \beta+\alpha+e$ with $𝔼[e \mid Z]=0$ and $Z$ binary.

$$
    \beta=\frac{𝔼[Y \mid Z=1]-𝔼[Y \mid Z=0]}{𝔼[X \mid Z=1]-𝔼[X \mid Z=0]} . \qquad (12.27)
$$

**Proof.**
Take expectations of the structural equation given $Z=1$ and $Z=0$, respectively. We obtain

$$
    \begin{aligned}
    & 𝔼[Y \mid Z=1]=𝔼[X \mid Z=1] \beta+\alpha \cr
    & 𝔼[Y \mid Z=0]=𝔼[X \mid Z=0] \beta+\alpha .
    \end{aligned}
$$

Subtracting and dividing we obtain an expression for the slope coefficient

**Note (addendum).** Mathematical completion: Exact measure-theoretic hypotheses for (12.27) are $𝔼\vert Y\vert \lt \infty$, $𝔼\vert X\vert \lt \infty$, $Z \in \lbrace0, 1\rbrace$ $ℙ$-a.s. with non-degenerate instrument probability $p := ℙ(Z = 1) \in (0, 1)$ (so both conditioning events $\lbrace Z = 1\rbrace$ and $\lbrace Z = 0\rbrace$ have strictly positive measure and elementary conditional expectations $𝔼[W \mid Z = z] = 𝔼[W\mathbb{1}\lbrace Z = z\rbrace]/ℙ(Z = z)$ are uniquely defined real numbers, `hansen_2022_probabilitystatistics :: Definition 4.14`), conditional mean independence $𝔼[e \mid Z = 1] = 𝔼[e \mid Z = 0]$ (implied by $𝔼[e \mid Z] = 0$ $ℙ$-a.s.), and relevance $𝔼[X \mid Z = 1] \neq 𝔼[X \mid Z = 0]$. Notably, for a binary instrument $Z \in \lbrace0, 1\rbrace$ with $p \in (0, 1)$, weak uncorrelatedness $\mathop{\mathrm{Cov}}\nolimits(Z, e) = 0$ (i.e., $𝔼[Z e] = p𝔼[e]$) is *algebraically equivalent* to $𝔼[e \mid Z = 1] = 𝔼[e \mid Z = 0]$: indeed, $\mathop{\mathrm{Cov}}\nolimits(Z, e) = 𝔼[Ze] - p\big(p𝔼[e \mid Z = 1] + (1 - p)𝔼[e \mid Z = 0]\big) = p(1 - p)\big(𝔼[e \mid Z = 1] - 𝔼[e \mid Z = 0]\big)$! Applying the same identity to $Y$ and $X$ shows $\mathop{\mathrm{Cov}}\nolimits(Z, Y) = p(1 - p)(𝔼[Y \mid Z = 1] - 𝔼[Y \mid Z = 0])$ and $\mathop{\mathrm{Cov}}\nolimits(Z, X) = p(1 - p)(𝔼[X \mid Z = 1] - 𝔼[X \mid Z = 0])$, so under finite second moments the Wald ratio (12.27) coincides with the population IV ratio $\mathop{\mathrm{Cov}}\nolimits(Z, Y)/\mathop{\mathrm{Cov}}\nolimits(Z, X)$. If $𝔼[X \mid Z = 1] = 𝔼[X \mid Z = 0]$, the denominator vanishes and $\beta$ is completely unidentified (`Section 12.35`).

**Note.** Obtained by differencing the conditional expectations given $Z = 1$ and $Z = 0$ immediately above (12.27). Section 12.11 Wald Estimator. Source passage: Ch_12/Ch_12.md, lines 571-571, 584-586; proof lines 573-582; manuscript p. 343-344.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L878-L991)

---

### Definition (12.11 Wald estimator)

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators)

**Statement.**
The natural moment estimator replaces the expectations by the averages within the "grouped data" where $Z _ {i}=1$ and $Z _ {i}=0$, respectively. That is, define the group means

$$
    \begin{array}{ll}
    \bar{Y} _ {1}=\frac{\sum _ {i=1}^{n} Z _ {i} Y _ {i}}{\sum _ {i=1}^{n} Z _ {i}}, & \bar{Y} _ {0}=\frac{\sum _ {i=1}^{n}\left(1-Z _ {i}\right) Y _ {i}}{\sum _ {i=1}^{n}\left(1-Z _ {i}\right)} \cr
    \bar{X} _ {1}=\frac{\sum _ {i=1}^{n} Z _ {i} X _ {i}}{\sum _ {i=1}^{n} Z _ {i}}, & \bar{X} _ {0}=\frac{\sum _ {i=1}^{n}\left(1-Z _ {i}\right) X _ {i}}{\sum _ {i=1}^{n}\left(1-Z _ {i}\right)}
    \end{array}
$$

and the moment estimator

$$
    \widehat{\beta}=\frac{\bar{Y} _ {1}-\bar{Y} _ {0}}{\bar{X} _ {1}-\bar{X} _ {0}} . \qquad (12.28)
$$

This is the "Wald estimator" of Wald (1940).

These expressions are rather insightful. (12.27) shows that the structural slope coefficient is the expected change in $Y$ due to changing the instrument divided by the expected change in $X$ due to changing the instrument. Informally, it is the change in $Y$ (due to $Z$ ) over the change in $X$ (due to $Z$ ). Equation (12.28) shows that the slope coefficient can be estimated by the ratio of differences in means.

**Referenced equations:**

$$
    \beta=\frac{𝔼[Y \mid Z=1]-𝔼[Y \mid Z=0]}{𝔼[X \mid Z=1]-𝔼[X \mid Z=0]} . \qquad (12.27)
$$

**Note (addendum).** Mathematical completion: In finite samples of size $n \ge 2$ with $Z _ {i} \in \lbrace0, 1\rbrace$, let $n _ {1} := \sum _ {i=1}^{n}Z _ {i}$ and $n _ {0} := \sum _ {i=1}^{n}(1 - Z _ {i}) = n - n _ {1}$. The group-mean Wald estimator $\widehat{\beta} = (\bar{Y} _ {1} - \bar{Y} _ {0})/(\bar{X} _ {1} - \bar{X} _ {0})$ in (12.28) is well-defined and finite if and only if $1 \le n _ {1} \le n - 1$ (so both subgroups are nonempty) and $\bar{X} _ {1} \neq \bar{X} _ {0}$. On this event, $\widehat{\beta}$ is *identically equal* to the just-identified IV estimator $\widehat{\beta} _ {\mathrm{iv}}$ from `Result (12.10 demeaned representation of the IV estimator)` using instrument $(1, Z _ {i})^{\prime}$: since $\bar{Y} = n^{-1}(n _ {1}\bar{Y} _ {1} + n _ {0}\bar{Y} _ {0})$ and $\sum _ {i=1}^{n}Z _ {i}Y _ {i} = n _ {1}\bar{Y} _ {1}$, we have $\sum _ {i=1}^{n}Z _ {i}(Y _ {i} - \bar{Y}) = n _ {1}\bar{Y} _ {1} - n _ {1}\frac{n _ {1}\bar{Y} _ {1} + n _ {0}\bar{Y} _ {0}}{n} = \frac{n _ {1}n _ {0}}{n}(\bar{Y} _ {1} - \bar{Y} _ {0})$ and likewise $\sum _ {i=1}^{n}Z _ {i}(X _ {i} - \bar{X}) = \frac{n _ {1}n _ {0}}{n}(\bar{X} _ {1} - \bar{X} _ {0}) \neq 0$, so the factor $\frac{n _ {1}n _ {0}}{n} \gt 0$ cancels cleanly in $\widehat{\beta} _ {\mathrm{iv}} = \frac{\sum _ {i=1}^{n}Z _ {i}(Y _ {i} - \bar{Y})}{\sum _ {i=1}^{n}Z _ {i}(X _ {i} - \bar{X})} = \frac{\bar{Y} _ {1} - \bar{Y} _ {0}}{\bar{X} _ {1} - \bar{X} _ {0}}$ (Wald (1940, Section 4)).

**Note.** Defines Wald's (1940) grouped-means estimator $\widehat{\beta} = (\bar{Y} _ 1 - \bar{Y} _ 0)/(\bar{X} _ 1 - \bar{X} _ 0)$ in (12.28). The subsequent passage verifies from the demeaned formula (12.26) and $Z _ i^2 = Z _ i$ that the Wald estimator is algebraically identical to $\widehat{\beta} _ {\mathrm{iv}}$. Section 12.11 Wald Estimator. Source passage: Ch_12/Ch_12.md, lines 588-605; manuscript p. 344.

**Note (references).** (1) Wald, Abraham (1940): “The fitting of straight lines if both variables are subject to error,” *The Annals of Mathematical Statistics*, 11, 284-300. · [DOI 10.1214/aoms/1177731868](https://doi.org/10.1214/aoms/1177731868)

---

### Definition (12.12 two-stage least squares estimator)

**Depends on:** Definition (12.5 included and excluded exogenous variables and identification order), Definition (12.7 linear reduced form and least squares estimators), Definition (12.9 instrumental variables and indirect least squares estimators)

**Statement.**
Suppose that $\bar{\Gamma}$ were known. Then we would estimate $\beta$ by least squares of $Y _ {1}$ on $W=\bar{\Gamma}^{\prime} Z$

$$
    \widehat{\beta}=\left(𝑾^{\prime} 𝑾\right)^{-1}\left(𝑾^{\prime} 𝒀\right)=\left(\bar{\Gamma}^{\prime} 𝒁^{\prime} 𝒁 \bar{\Gamma}\right)^{-1}\left(\bar{\Gamma}^{\prime} 𝒁^{\prime} 𝒀 _ {1}\right) .
$$

While this is infeasible we can estimate $\bar{\Gamma}$ from the reduced form regression. Replacing $\bar{\Gamma}$ with its estimator $\widehat{\Gamma}=\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑿\right)$ we obtain

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}} & =\left(\widehat{\Gamma}^{\prime} 𝒁^{\prime} 𝒁 \widehat{\Gamma}\right)^{-1}\left(\widehat{\Gamma}^{\prime} 𝒁^{\prime} 𝒀 _ {1}\right) \cr
    & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} \cr
    & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} . \qquad (12.29)
    \end{aligned}
$$

This is called the **two-stage-least squares (2SLS)** estimator. It was originally proposed by Theil (1953) and Basmann (1957) and is a standard estimator for linear equations with instruments.

**Note (addendum).** Mathematical completion: In the first sentence of the motivation, note that $𝑾^{\prime}𝒀$ denotes $𝑾^{\prime}𝒀 _ {1}$, and in the second paragraph $\widehat{\Gamma} = (𝒁^{\prime}𝒁)^{-1}(𝒁^{\prime}𝑿) \in ℝ^{\ell \times k}$ denotes the full reduced-form OLS matrix $\widehat{\bar{\Gamma}}$ for all $k$ regressors $X = (Z _ {1}^{\prime}, Y _ {2}^{\prime})^{\prime}$ (rather than the $\ell \times k _ {2}$ submatrix $\widehat{\Gamma}$ in (12.18)). Finite-sample existence and uniqueness of $\widehat{\beta} _ {2\mathrm{sls}}$ in (12.29) hold if and only if $𝒁^{\prime}𝒁 \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝒁) = \ell$) and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ (requiring $n \ge \ell \ge k$): indeed, under $𝒁^{\prime}𝒁 \gt 0$, $(𝒁^{\prime}𝒁)^{-1} \gt 0$ (`Result (A.6 basic properties of matrix inverses)`), so by `Theorem A.4` the $k \times k$ symmetric matrix $𝑿^{\prime}𝒁(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}𝑿$ is positive definite (and hence invertible) if and only if $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$. Equivalently (`Theorem 13.1`, `Definition 13.1`), $\widehat{\beta} _ {2\mathrm{sls}}$ is the unique global minimizer over $b \in ℝ^{k}$ of the quadratic linear-GMM criterion $J _ {2\mathrm{sls}}(b) := (𝒀 _ {1} - 𝑿b)^{\prime}𝒁(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}(𝒀 _ {1} - 𝑿b)$, and is invariant to any nonsingular transformation $𝒁 \mapsto 𝒁𝑪$ ($𝑪 \in \mathrm{GL} _ {\ell}(ℝ){}$).

**Note.** Defines the 2SLS estimator $\widehat{\beta} _ {2\mathrm{sls}}$ in (12.29) for $\ell \geq k$ using estimated optimal instruments $\widehat{𝑾} = 𝒁\widehat{\bar{\Gamma}}$. Section 12.12 Two-Stage Least Squares. Source passage: Ch_12/Ch_12.md, lines 665-681; manuscript p. 345.

**Note (references).** (1) Basmann, Robert L. (1957): “A generalized classical method of linear estimation of coefficients in a structural equation,” *Econometrica,* 25, 77-83. · [DOI 10.2307/1907743](https://doi.org/10.2307/1907743) (2) Theil, Henri (1953): “Repeated least squares applied to complete equation systems,” The Hague, Central Planning Bureau, mimeo.

---

### Result (12.12 reduction of 2SLS to IV under just-identification)

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators), Definition (12.12 two-stage least squares estimator)

**Regime.** deterministic sample algebra; just-identified case k = ell with invertible Z'X and Z'Z

**Delivers.** exact algebraic equality beta_hat_2sls = beta_hat_iv

**Statement.**
If the model is just-identified, so that $k=\ell$, then 2SLS simplifies to the IV estimator of the previous section. Since the matrices $𝑿^{\prime} 𝒁$ and $𝒁^{\prime} 𝑿$ are square we can factor

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}} & =\left(\widehat{\Gamma}^{\prime} 𝒁^{\prime} 𝒁 \widehat{\Gamma}\right)^{-1}\left(\widehat{\Gamma}^{\prime} 𝒁^{\prime} 𝒀 _ {1}\right) \cr
    & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} \cr
    & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} . \qquad (12.29)
    \end{aligned}
$$

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{iv}} & =\left(\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} X _ {i}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} Z _ {i} Y _ {1 i}\right) \cr
    & =\left(\sum _ {i=1}^{n} Z _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} Z _ {i} Y _ {1 i}\right) . \qquad (12.24)
    \end{aligned}
$$

**Proof.**

$$
    \begin{aligned}
    \left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} & =\left(𝒁^{\prime} 𝑿\right)^{-1}\left(\left(𝒁^{\prime} 𝒁\right)^{-1}\right)^{-1}\left(𝑿^{\prime} 𝒁\right)^{-1} \cr
    & =\left(𝒁^{\prime} 𝑿\right)^{-1}\left(𝒁^{\prime} 𝒁\right)\left(𝑿^{\prime} 𝒁\right)^{-1} .
    \end{aligned}
$$

(Once again, this only works when $k=\ell$.) Then

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}} & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} \cr
    & =\left(𝒁^{\prime} 𝑿\right)^{-1}\left(𝒁^{\prime} 𝒁\right)\left(𝑿^{\prime} 𝒁\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} \cr
    & =\left(𝒁^{\prime} 𝑿\right)^{-1}\left(𝒁^{\prime} 𝒁\right)\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} \cr
    & =\left(𝒁^{\prime} 𝑿\right)^{-1} 𝒁^{\prime} 𝒀 _ {1}=\widehat{\beta} _ {\mathrm{iv}}
    \end{aligned}
$$

as claimed. This shows that the 2SLS estimator as defined in (12.29) is a generalization of the IV estimator defined in (12.24).

**Note (addendum).** Mathematical completion: Exact finite-sample hypotheses for the algebraic reduction $\widehat{\beta} _ {2\mathrm{sls}} = \widehat{\beta} _ {\mathrm{iv}}$ under $k = \ell$ are $\det(𝒁^{\prime}𝒁) \neq 0$ and $\det(𝒁^{\prime}𝑿) \neq 0$ (as noted under `Definition (12.9 instrumental variables and indirect least squares estimators)`, when $k = \ell$, $\det(𝒁^{\prime}𝑿) \neq 0$ already implies $\mathop{\mathrm{rank}}\nolimits(𝒁) = k = \ell$ and hence $\det(𝒁^{\prime}𝒁) \neq 0$ via `Theorem A.4`!). On this event, all three factors $𝑿^{\prime}𝒁$, $(𝒁^{\prime}𝒁)^{-1}$, and $𝒁^{\prime}𝑿$ belong to $\mathrm{GL} _ {k}(ℝ)$, so applying the reverse-order product inversion rule $(𝑨𝑩𝑪)^{-1} = 𝑪^{-1}𝑩^{-1}𝑨^{-1}$ (`Result (A.6 basic properties of matrix inverses)`) is fully justified. When $\ell \gt k$, $𝒁^{\prime}𝑿 \in ℝ^{\ell \times k}$ is rectangular and has no two-sided matrix inverse (for example, with $n = \ell = 2, k = 1$, $𝒁 = 𝑰 _ {2}$, $𝑿 = (1, 1)^{\prime}$, and $𝒀 _ {1} = (2, 0)^{\prime}$, $𝒁^{\prime}𝑿 = (1, 1)^{\prime}$ is non-square while $\widehat{\beta} _ {2\mathrm{sls}} = ((1, 1)(1, 1)^{\prime})^{-1}(1, 1)(2, 0)^{\prime} = 1$ uniquely projects onto $\mathop{\mathrm{col}}\nolimits(𝒁^{\prime}𝑿){}$).

**Note.** The matrix algebra expanding $(𝑿'𝒁(𝒁'𝒁)^{-1}𝒁'𝑿)^{-1}$ immediately follows the claim. Section 12.12 Two-Stage Least Squares. Source passage: Ch_12/Ch_12.md, lines 683-683; proof lines 685-703; manuscript p. 345.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L995-L1052)

---

### Definition (12.12 projection-matrix and fitted-value representations of 2SLS)

**Depends on:** Definition (12.12 two-stage least squares estimator)

**Statement.**
There are several alternative representations of the 2SLS estimator which we now describe. First, defining the projection matrix

$$
    𝑷 _ {𝒁}=𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \qquad (12.30)
$$

we can write the 2SLS estimator more compactly as

$$
    \widehat{\beta} _ {2 \mathrm{sls}}=\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑿\right)^{-1} 𝑿^{\prime} 𝑷 _ {𝒁} 𝒀 _ {1} . \qquad (12.31)
$$

This is useful for representation and derivations but is not useful for computation as the $n \times n$ matrix $𝑷 _ {𝒁}$ is too large to compute when $n$ is large.

Second, define the fitted values for $𝑿$ from the reduced form $\widehat{𝑿}=𝑷 _ {𝒁} 𝑿=𝒁 \widehat{\Gamma}$. Then the 2SLS estimator can be written as

$$
    \widehat{\beta} _ {2 \mathrm{sls}}=\left(\widehat{𝑿}^{\prime} 𝑿\right)^{-1} \widehat{𝑿}^{\prime} 𝒀 _ {1} .
$$

This is an IV estimator as defined in the previous section using $\widehat{X}$ as an instrument for $X$.

Third, because $𝑷 _ {𝒁}$ is idempotent we can also write the 2SLS estimator as

$$
    \widehat{\beta} _ {2 \mathrm{sls}}=\left(𝑿^{\prime} 𝑷 _ {𝒁} 𝑷 _ {𝒁} 𝑿\right)^{-1} 𝑿^{\prime} 𝑷 _ {𝒁} 𝒀 _ {1}=\left(\widehat{𝑿}^{\prime} \widehat{𝑿}\right)^{-1} \widehat{𝑿}^{\prime} 𝒀 _ {1}
$$

which is the least squares estimator obtained by regressing $Y _ {1}$ on the fitted values $\widehat{X}$.

This is the source of the "two-stage" name as it can be computed as follows.

- Regress $X$ on $Z$ to obtain the fitted $\widehat{X}: \widehat{\Gamma}=\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑿\right)$ and $\widehat{𝑿}=𝒁 \widehat{\Gamma}=𝑷 _ {𝒁} 𝑿$.
- Regress $Y _ {1}$ on $\widehat{X}: \widehat{\beta} _ {2 \text { sls }}=\left(\widehat{𝑿}^{\prime} \widehat{𝑿}\right)^{-1} \widehat{𝑿}^{\prime} 𝒀 _ {1}$.

It is useful to scrutinize the projection $\widehat{𝑿}$. Recall, $𝑿=\left[𝒁 _ {1}, 𝒀 _ {2}\right]$ and $𝒁=\left[𝒁 _ {1}, 𝒁 _ {2}\right]$. Notice $\widehat{𝑿} _ {1}=𝑷 _ {𝒁} 𝒁 _ {1}=$ $𝒁 _ {1}$ because $𝒁 _ {1}$ lies in the span of $𝒁$. Then $\widehat{𝑿}=\left[\widehat{𝑿} _ {1}, \widehat{𝒀} _ {2}\right]=\left[𝒁 _ {1}, \widehat{𝒀} _ {2}\right]$. This shows that in the second stage we regress $Y _ {1}$ on $Z _ {1}$ and $\widehat{Y} _ {2}$. This means that only the endogenous variables $Y _ {2}$ are replaced by their fitted values, $\widehat{Y} _ {2}=\widehat{\Gamma} _ {12}^{\prime} Z _ {1}+\widehat{\Gamma} _ {22}^{\prime} Z _ {2}$.

A fourth representation of 2SLS can be obtained using the FWL Theorem. The third representation and following discussion showed that 2SLS is obtained as least squares of $Y _ {1}$ on the fitted values $\left(Z _ {1}, \widehat{Y} _ {2}\right)$. Hence the coefficient $\widehat{\beta} _ {2}$ on the endogenous variables can be found by residual regression. Set $𝑷 _ {1}=$ $𝒁 _ {1}\left(𝒁 _ {1}^{\prime} 𝒁 _ {1}\right)^{-1} 𝒁 _ {1}^{\prime}$. Applying the FWL theorem we obtain

$$
    \begin{aligned}
    \widehat{\beta} _ {2} & =\left(\widehat{𝒀} _ {2}^{\prime}\left(𝑰 _ {n}-𝑷 _ {1}\right) \widehat{𝒀} _ {2}\right)^{-1}\left(\widehat{𝒀} _ {2}^{\prime}\left(𝑰 _ {n}-𝑷 _ {1}\right) 𝒀 _ {1}\right) \cr
    & =\left(𝒀 _ {2}^{\prime} 𝑷 _ {𝒁}\left(𝑰 _ {n}-𝑷 _ {1}\right) 𝑷 _ {𝒁} 𝒀 _ {2}\right)^{-1}\left(𝒀 _ {2}^{\prime} 𝑷 _ {𝒁}\left(𝑰 _ {n}-𝑷 _ {1}\right) 𝒀 _ {1}\right) \cr
    & =\left(𝒀 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝒀 _ {2}\right)^{-1}\left(𝒀 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝒀 _ {1}\right)
    \end{aligned}
$$

because $𝑷 _ {𝒁} 𝑷 _ {1}=𝑷 _ {1}$.

A fifth representation can be obtained by a further projection. The projection matrix $𝑷 _ {𝒁}$ can be replaced by the projection onto the pair $\left[𝒁 _ {1}, \widetilde{𝒁} _ {2}\right]$ where $\widetilde{𝒁} _ {2}=\left(𝑰 _ {n}-𝑷 _ {1}\right) 𝒁 _ {2}$ is $𝒁 _ {2}$ projected orthogonal to $𝒁 _ {1}$. Since $𝒁 _ {1}$ and $\widetilde{𝒁} _ {2}$ are orthogonal, $𝑷 _ {𝒁}=𝑷 _ {1}+𝑷 _ {2}$ where $𝑷 _ {2}=\widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime}$. Thus $𝑷 _ {𝒁}-𝑷 _ {1}=𝑷 _ {2}$ and

$$
    \begin{aligned}
    \widehat{\beta} _ {2} & =\left(𝒀 _ {2}^{\prime} 𝑷 _ {2} 𝒀 _ {2}\right)^{-1}\left(𝒀 _ {2}^{\prime} 𝑷 _ {2} 𝒀 _ {1}\right) \cr
    & =\left(𝒀 _ {2}^{\prime} \widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime} 𝒀 _ {2}\right)^{-1}\left(𝒀 _ {2}^{\prime} \widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime} 𝒀 _ {1}\right) . \qquad (12.32)
    \end{aligned}
$$

Given the 2SLS estimator we define the residual $\widehat{e} _ {i}=Y _ {1 i}-X _ {i}^{\prime} \widehat{\beta} _ {2 \text { sls }}$. When the model is overidentified the instruments and residuals are not orthogonal. That is, $𝒁^{\prime} \widehat{𝒆} \neq 0$. It does, however, satisfy

$$
    \begin{aligned}
    \widehat{𝑿}^{\prime} \widehat{𝒆} & =\widehat{\boldsymbol{\Gamma}}^{\prime} 𝒁^{\prime} \widehat{𝒆} \cr
    & =𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆} \cr
    & =𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1}-𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿 \widehat{\beta} _ {2 \mathrm{sls}}=0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Under $𝒁^{\prime}𝒁 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$, all four algebraic representations of $\widehat{\beta} _ {2\mathrm{sls}}$ follow rigorously from orthogonal projection geometry (`Theorem A.2`, `Theorem 3.2`): (1) $𝑷 _ {𝒁} = 𝒁(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}$ is symmetric ($𝑷 _ {𝒁}^{\prime} = 𝑷 _ {𝒁}$) and idempotent ($𝑷 _ {𝒁}^{2} = 𝑷 _ {𝒁}$) of rank $\mathop{\mathrm{tr}}\nolimits(𝑷 _ {𝒁}) = \ell$, so $\widehat{𝑿} := 𝑷 _ {𝒁}𝑿$ satisfies $\widehat{𝑿}^{\prime}\widehat{𝑿} = 𝑿^{\prime}𝑷 _ {𝒁}^{\prime}𝑷 _ {𝒁}𝑿 = 𝑿^{\prime}𝑷 _ {𝒁}𝑿 = \widehat{𝑿}^{\prime}𝑿 \gt 0$ and $\widehat{𝑿}^{\prime}𝒀 _ {1} = 𝑿^{\prime}𝑷 _ {𝒁}𝒀 _ {1}$, proving exact equality of (12.31), the fitted-instrument IV estimator $(\widehat{𝑿}^{\prime}𝑿)^{-1}\widehat{𝑿}^{\prime}𝒀 _ {1}$, and two-stage OLS $(\widehat{𝑿}^{\prime}\widehat{𝑿})^{-1}\widehat{𝑿}^{\prime}𝒀 _ {1}$. (2) Because $𝒁 = [𝒁 _ {1}, 𝒁 _ {2}]$, $𝑷 _ {𝒁}𝒁 = 𝒁$ implies $𝑷 _ {𝒁}𝒁 _ {1} = 𝒁 _ {1}$ and $𝑷 _ {𝒁}𝑷 _ {1} = 𝑷 _ {1}𝑷 _ {𝒁} = 𝑷 _ {1}$ where $𝑷 _ {1} := 𝒁 _ {1}(𝒁 _ {1}^{\prime}𝒁 _ {1})^{-1}𝒁 _ {1}^{\prime}$ and $𝑴 _ {1} := 𝑰 _ {n} - 𝑷 _ {1}$. By orthogonal subspace decomposition $\mathop{\mathrm{col}}\nolimits(𝒁) = \mathop{\mathrm{col}}\nolimits(𝒁 _ {1}) \oplus^{\perp} \mathop{\mathrm{col}}\nolimits(\widetilde{𝒁} _ {2})$ with $\widetilde{𝒁} _ {2} := 𝑴 _ {1}𝒁 _ {2}$ (where $\widetilde{𝒁} _ {2}^{\prime}\widetilde{𝒁} _ {2} = 𝒁 _ {2}^{\prime}𝑴 _ {1}𝒁 _ {2} \gt 0$ is the Schur complement of $𝒁 _ {1}^{\prime}𝒁 _ {1}$ in $𝒁^{\prime}𝒁 \gt 0$, `Result (A.6 partitioned matrix inverse)`), we have $𝑷 _ {𝒁} - 𝑷 _ {1} = \widetilde{𝒁} _ {2}(\widetilde{𝒁} _ {2}^{\prime}\widetilde{𝒁} _ {2})^{-1}\widetilde{𝒁} _ {2}^{\prime} =: 𝑷 _ {2}$ and $𝑷 _ {𝒁}𝑴 _ {1}𝑷 _ {𝒁} = 𝑷 _ {𝒁} - 𝑷 _ {1} = 𝑷 _ {2}$, which proves the FWL formula (12.32): $\widehat{\beta} _ {2} = (\widehat{𝒀} _ {2}^{\prime}𝑴 _ {1}\widehat{𝒀} _ {2})^{-1}\widehat{𝒀} _ {2}^{\prime}𝑴 _ {1}𝒀 _ {1} = (𝒀 _ {2}^{\prime}𝑷 _ {2}𝒀 _ {2})^{-1}𝒀 _ {2}^{\prime}𝑷 _ {2}𝒀 _ {1}$. (3) Warning on 2SLS residuals $\widehat{𝒆} := 𝒀 _ {1} - 𝑿\widehat{\beta} _ {2\mathrm{sls}}$: the 2SLS normal equations state $\widehat{𝑿}^{\prime}\widehat{𝒆} = 𝑿^{\prime}𝑷 _ {𝒁}\widehat{𝒆} = 0$ (which implies $𝒁 _ {1}^{\prime}\widehat{𝒆} = 0$ since $\widehat{𝑿} _ {1} = 𝒁 _ {1}$, so $\sum _ {i=1}^{n}\widehat{e} _ {i} = 0$ if $Z _ {1}$ includes a constant), whereas in overidentified models ($\ell _ {2} \gt k _ {2}$) the excluded-instrument residual moment $𝒁 _ {2}^{\prime}\widehat{𝒆}$ is generally *non-zero*!

**Note.** Defines the instrument projection matrix $𝑷 _ {𝒁}$ in (12.30), the compact 2SLS representation $(𝑿'𝑷 _ {𝒁}𝑿)^{-1}𝑿'𝑷 _ {𝒁}𝒀 _ 1$ in (12.31), first-stage fitted values $\widehat{𝑿} = 𝑷 _ {𝒁}𝑿$, the FWL subvector formula for $\widehat{\beta} _ 2$ in (12.32), and 2SLS residuals $\widehat{e} _ i = Y _ {1i} - X _ i'\widehat{\beta} _ {2\mathrm{sls}}$. Section 12.12 Two-Stage Least Squares. Source passage: Ch_12/Ch_12.md, lines 705-771; manuscript p. 346-347.

---

[Previous part](part_01.md) · [Next part](part_03.md)
