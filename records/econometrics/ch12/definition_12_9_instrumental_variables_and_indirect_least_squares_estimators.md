[Econometrics: records](../README.md) / [`ch12`](README.md)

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
