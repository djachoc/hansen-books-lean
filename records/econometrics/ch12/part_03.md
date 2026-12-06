[Econometrics: records](../README.md) / [`ch12`](../ch12.md) / part 3 of 14

### Definition (12.13 limited information maximum likelihood estimator)

**Depends on:** Definition (12.5 included and excluded exogenous variables and identification order), Definition (12.7 linear reduced form and least squares estimators)

**Statement.**
An alternative method to estimate the parameters of the structural equation is by maximum likelihood. Anderson and Rubin (1949) derived the maximum likelihood estimator for the joint distribution of $\vec{Y}=\left(Y _ {1}, Y _ {2}\right)$. The estimator is known as **limited information maximum likelihood (LIML)**.

This estimator is called "limited information" because it is based on the structural equation for $Y$ combined with the reduced form equation for $X _ {2}$. If maximum likelihood is derived based on a structural equation for $X _ {2}$ as well this leads to what is known as **full information maximum likelihood (FIML)**. The advantage of LIML relative to FIML is that the former does not require a structural model for $X _ {2}$ and thus allows the researcher to focus on the structural equation of interest - that for $Y$. We do not describe the FIML estimator as it is not commonly used in applied econometrics.

While the LIML estimator is less widely used among economists than 2SLS it has received a resurgence of attention from econometric theorists.

To derive the LIML estimator recall the definition $\vec{Y}=\left(Y _ {1}, Y _ {2}\right)$ and the reduced form (12.17)

$$
    \begin{aligned}
    \vec{Y} & =\left[\begin{array}{cc}
    \lambda _ {1}^{\prime} & \lambda _ {2} \cr
    \Gamma _ {12}^{\prime} & \Gamma _ {22}^{\prime}
    \end{array}\right]\binom{Z _ {1}}{Z _ {2}}+u \cr
    & =\Pi _ {1}^{\prime} Z _ {1}+\Pi _ {2}^{\prime} Z _ {2}+u \qquad (12.33)
    \end{aligned}
$$

where $\Pi _ {1}=\left[\lambda _ {1} \quad \Gamma _ {12}\right]$ and $\Pi _ {2}=\left[\lambda _ {2} \quad \Gamma _ {22}\right]$. The LIML estimator is derived under the assumption that $u$ is multivariate normal.

Define $\gamma^{\prime}=\left[1 \quad -\beta _ {2}^{\prime}\right]$. From (12.15) we find

$$
    \Pi _ {2} \gamma=\lambda _ {2}-\Gamma _ {22} \beta _ {2}=0 .
$$

Thus the $\ell _ {2} \times\left(k _ {2}+1\right)$ coefficient matrix $\Pi _ {2}$ in (12.33) has deficient rank. Indeed, its rank must be $k _ {2}$ because $\Gamma _ {22}$ has full rank.

This means that the model (12.33) is precisely the reduced rank regression model of Section 11.11. Theorem 11.7 presents the maximum likelihood estimators for the reduced rank parameters. In particular, the MLE for $\gamma$ is

$$
    \widehat{\gamma}=\underset{\gamma}{\mathop{\mathrm{argmin}}\nolimits} \frac{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {1} \overrightarrow{𝒀} \gamma}{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀} \gamma} \qquad (12.34)
$$

where $𝑴 _ {1}=𝑰 _ {n}-𝒁 _ {1}\left(𝒁 _ {1}^{\prime} 𝒁 _ {1}\right)^{-1} 𝒁 _ {1}^{\prime}$ and $𝑴 _ {𝒁}=𝑰 _ {n}-𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime}$. The minimization (12.34) is sometimes called the "least variance ratio" problem.

The minimization problem (12.34) is invariant to the scale of $\gamma$ (that is, $\widehat{\gamma} c$ is equivalently the argmin for any $c$) so normalization is required. A convenient choice is $\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀} \gamma=1$. Using this normalization and the theory of the minimum of quadratic forms (Section A.15) $\widehat{\gamma}$ is the generalized eigenvector of $\overrightarrow{𝒀}^{\prime} 𝑴 _ {1} \overrightarrow{𝒀}$ with respect to $\overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀}$ associated with the smallest generalized eigenvalue. (See Section A. 14 for the definition of generalized eigenvalues and eigenvectors.) Computationally this is straightforward. For example, in MATLAB the generalized eigenvalues and eigenvectors of the matrix $𝑨$ with respect to $𝑩$ is found by the command $\texttt{eig}(𝑨, 𝑩)$. Once this $\widehat{\gamma}$ is found any other normalization can be obtained by rescaling. For example, to obtain the MLE for $\beta _ {2}$ make the partition $\widehat{\gamma}^{\prime}=\left[\widehat{\gamma} _ {1} \quad \widehat{\gamma} _ {2}^{\prime}\right]$ and set $\widehat{\beta} _ {2}=-\widehat{\gamma} _ {2} / \widehat{\gamma} _ {1}$.

To obtain the MLE for $\beta _ {1}$ recall the structural equation $Y _ {1}=Z _ {1}^{\prime} \beta _ {1}+Y _ {2}^{\prime} \beta _ {2}+e$. Replace $\beta _ {2}$ with the MLE $\widehat{\beta} _ {2}$ and apply regression. This yields

$$
    \widehat{\beta} _ {1}=\left(𝒁 _ {1}^{\prime} 𝒁 _ {1}\right)^{-1} 𝒁 _ {1}^{\prime}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right) . \qquad (12.35)
$$

These solutions are the MLE for the structural parameters $\beta _ {1}$ and $\beta _ {2}$.

**Referenced equations:**

$$
    \vec{Y}=\left[\begin{array}{cc}
    \lambda _ {1}^{\prime} & \lambda _ {2}^{\prime} \cr
    \Gamma _ {12}^{\prime} & \Gamma _ {22}^{\prime}
    \end{array}\right] Z+u \qquad (12.17)
$$

$$
    \begin{aligned}
    & \lambda _ {2}=\Gamma _ {22} \beta _ {2}  \qquad (12.15)\cr
    & u _ {1}=u _ {2}^{\prime} \beta _ {2}+e .
    \end{aligned}
$$

**Note (printed slip).** In equation (12.33), the $(1, 2)$ block of the coefficient matrix prints $\lambda _ 2$ without a transpose prime; read $\lambda _ 2'$ for conformability with $Z _ 2$ (matching (12.17)).

**Note (addendum).** Mathematical completion: Exact finite-sample conditions for well-posedness of the LIML estimator (12.34)–(12.35) (Anderson and Rubin (1949, Theorem 1)) are $𝒁^{\prime}𝒁 \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝒁) = \ell$, so $𝒁 _ {1}^{\prime}𝒁 _ {1} \gt 0$), $\overrightarrow{𝒀}^{\prime}𝑴 _ {𝒁}\overrightarrow{𝒀} \gt 0$ (which requires $n - \ell \ge k _ {2} + 1$, holding with probability ${1}$ when $n \ge \ell + k _ {2} + 1$ and $u _ {i} \mid Z _ {i} \sim \mathrm{N}(0, \Sigma)$ with ${\Sigma \gt 0}$ by Gupta and Nagar (1999, Theorem 3.2.5)), and a non-vanishing first coordinate $\widehat{\gamma} _ {1} \neq 0$ on the minimizing generalized eigenvector $\widehat{\gamma} = (\widehat{\gamma} _ {1}, \widehat{\gamma} _ {2}^{\prime})^{\prime}$. Two structural properties merit Lean 4 record: (1) *Concentrated Gaussian likelihood derivation*: Under i.i.d. $u _ {i} \mid Z _ {i} \sim \mathrm{N}(0, \Sigma)$ (${\Sigma \gt 0}$) subject to $\mathop{\mathrm{rank}}\nolimits(\Pi _ {2}) \le k _ {2}$ (parametrized via $\Pi _ {2}\gamma = 0$ for $\gamma \in ℝ^{k _ {2}+1} \setminus \lbrace0\rbrace$), `Theorem 11.7` concentrates out $(\Pi _ {1}, \Pi _ {2}, \Sigma)$ and shows $-2/n$ times the maximized log-likelihood up to an additive constant equals $\log\det(\overrightarrow{𝒀}^{\prime}𝑴 _ {𝒁}\overrightarrow{𝒀}) + \log\widehat{\kappa}$, where $\widehat{\kappa}$ is the minimum of the Rayleigh quotient (12.34) (`Result (A.15 generalized extrema of quadratic forms)`; Horn and Johnson (2012, Theorem 4.2.2)). (2) *Normalization invariance*: Unlike 2SLS—which depends asymmetrically on which endogenous variable in $\overrightarrow{𝒀} = (Y _ {1}, Y _ {2}^{\prime})$ is placed on the left-hand side—for any nonsingular linear reparametrization $\overrightarrow{𝒀}^{\ast} := \overrightarrow{𝒀}𝑻$ ($𝑻 \in \mathrm{GL} _ {k _ {2}+1}(ℝ){}$), the Rayleigh quotient transforms via $\gamma^{\ast} = 𝑻^{-1}\gamma$ with identical minimum $\widehat{\kappa}$, so the LIML structural hyperplane $\lbrace\vec{y} : \vec{y}^{\prime}\widehat{\gamma} = z _ {1}^{\prime}\widehat{\beta} _ {1}\rbrace$ is equivariant under all nonsingular normalizations of the endogenous variables.

**Note.** Defines the Anderson-Rubin (1949) LIML estimator via the least-variance-ratio generalized eigenvalue problem (12.34) (invoking reduced-rank regression from Theorem 11.7 and generalized eigenvalues from Sections A.14-A.15) and back-substitution (12.35), contrasting LIML with full information maximum likelihood (FIML). Section 12.13 Limited Information Maximum Likelihood. Source passage: Ch_12/Ch_12.md, lines 785-829; manuscript p. 347-348.

**Note (references).** (1) Anderson, Theodore W. and H. Rubin (1949): “Estimation of the parameters of a single equation in a complete system of stochastic equations,” *The Annals of Mathematical Statistics*, 20, 46-63. · [DOI 10.1214/aoms/1177730090](https://doi.org/10.1214/aoms/1177730090) (2) Anderson, Theodore W. and Herman Rubin (1949): “Estimation of the parameters of a single equation in a complete system of stochastic equations,” *The Annals of Mathematical Statistics*, 20, 46-63. · [DOI 10.1214/aoms/1177730090](https://doi.org/10.1214/aoms/1177730090) (3) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (4) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (12.13 k-class representation of the LIML estimator)

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.13 limited information maximum likelihood estimator), Theorem 11.7

**Regime.** deterministic sample algebra; positive-definite denominator matrices and non-zero normalizing coordinate

**Delivers.** equivalence of the least-variance-ratio LIML solution (12.34)-(12.35) and the closed-form k-class expression (12.37) with minimum eigenvalue kappa_hat in (12.36)

**Statement.**
There is an alternative (and traditional) expression for the LIML estimator. Define the minimum obtained in (12.34)

$$
    \widehat{\kappa}=\min _ {\gamma} \frac{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {1} \overrightarrow{𝒀} \gamma}{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀} \gamma} \qquad (12.36)
$$

which is the smallest generalized eigenvalue of $\overrightarrow{𝒀}^{\prime} 𝑴 _ {1} \overrightarrow{𝒀}$ with respect to $\overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀}$. The LIML estimator can be written as

$$
    \widehat{\beta} _ {\text {liml }}=\left(𝑿^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝑿\right)^{-1}\left(𝑿^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {1}\right) . \qquad (12.37)
$$

**Referenced equations:**

$$
    \widehat{\gamma}=\underset{\gamma}{\mathop{\mathrm{argmin}}\nolimits} \frac{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {1} \overrightarrow{𝒀} \gamma}{\gamma^{\prime} \overrightarrow{𝒀}^{\prime} 𝑴 _ {𝒁} \overrightarrow{𝒀} \gamma} \qquad (12.34)
$$

$$
    \widehat{\beta} _ {1}=\left(𝒁 _ {1}^{\prime} 𝒁 _ {1}\right)^{-1} 𝒁 _ {1}^{\prime}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right) . \qquad (12.35)
$$

**Proof.**
We now derive the expression (12.37). Use the normalization $\gamma^{\prime}=\left[1 \quad -\beta _ {2}^{\prime}\right]$ to write (12.34) as

$$
    \widehat{\beta} _ {2}=\underset{\beta _ {2}}{\mathop{\mathrm{argmin}}\nolimits} \frac{\left(𝒀 _ {1}-𝒀 _ {2} \beta _ {2}\right)^{\prime} 𝑴 _ {1}\left(𝒀 _ {1}-𝒀 _ {2} \beta _ {2}\right)}{\left(𝒀 _ {1}-𝒀 \beta _ {2}\right)^{\prime} 𝑴 _ {𝒁}\left(𝒀 _ {1}-𝒀 _ {2} \beta _ {2}\right)} .
$$

The first-order-condition for minimization is $2 /\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)^{\prime} 𝑴 _ {𝒁}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)$ times

$$
    \begin{aligned}
    0 & =𝒀 _ {2}^{\prime} 𝑴 _ {1}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)-\frac{\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)^{\prime} 𝑴 _ {1}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)}{\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)^{\prime} 𝑴 _ {𝒁}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)} 𝑿 _ {2}^{\prime} 𝑴 _ {𝒁}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right) \cr
    & =𝒀 _ {2}^{\prime} 𝑴 _ {1}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)-\widehat{\kappa} 𝑿 _ {2}^{\prime} 𝑴 _ {𝒁}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)
    \end{aligned}
$$

using definition (12.36). Rewriting,

$$
    𝒀 _ {2}^{\prime}\left(𝑴 _ {1}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝑿 _ {2} \widehat{\beta} _ {2}=𝑿 _ {2}^{\prime}\left(𝑴 _ {1}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {1} . \qquad (12.38)
$$

Equation (12.37) is the same as the two equation system

$$
    \begin{gathered}
    𝒁 _ {1}^{\prime} 𝒁 _ {1} \widehat{\beta} _ {1}+𝒁 _ {1}^{\prime} 𝒀 _ {2} \widehat{\beta} _ {2}=𝒁 _ {1}^{\prime} 𝒀 _ {1} \cr
    𝒀 _ {2}^{\prime} 𝒁 _ {1} \widehat{\beta} _ {1}+\left(𝒀 _ {2}^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {2}\right) \widehat{\beta} _ {2}=𝒀 _ {2}^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {1} .
    \end{gathered}
$$

The first equation is (12.35). Using (12.35), the second is

$$
    𝒀 _ {2}^{\prime} 𝒁 _ {1}\left(𝒁 _ {1}^{\prime} 𝒁 _ {1}\right)^{-1} 𝒁 _ {1}^{\prime}\left(𝒀 _ {1}-𝒀 _ {2} \widehat{\beta} _ {2}\right)+\left(𝒀 _ {2}^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {2}\right) \widehat{\beta} _ {2}=𝒀 _ {2}^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {1}
$$

which is (12.38) when rearranged. We have thus shown that (12.37) is equivalent to (12.35) and (12.38) and is thus a valid expression for the LIML estimator.

**Note (printed slip).** In the derivation, the denominator of the normalized objective for $\widehat{\beta} _ 2$ prints $(𝒀 _ 1 - 𝒀\beta _ 2)'$ in its first factor, omitting the subscript ${2}$ on $𝒀 _ 2$.

**Note (addendum).** Mathematical completion: In the printed proof, note that $𝑿 _ {2}$ and $𝒀 _ {2}$ denote the same $n \times k _ {2}$ matrix of endogenous right-hand-side regressors (`Definition (12.4 exogenous regressor and partitioned structural equation)`). Complete rigorization of the equivalence between (12.34)–(12.35) and (12.37): Assume $𝒁^{\prime}𝒁 \gt 0$, $𝑾 _ {𝒁} := \overrightarrow{𝒀}^{\prime}𝑴 _ {𝒁}\overrightarrow{𝒀} \gt 0$, and the strict eigenvalue separation condition $\widehat{\kappa} \lt \widehat{\kappa} _ {22} := \min _ {v \in ℝ^{k _ {2}} \setminus \lbrace0\rbrace} \frac{v^{\prime}𝒀 _ {2}^{\prime}𝑴 _ {1}𝒀 _ {2}v}{v^{\prime}𝒀 _ {2}^{\prime}𝑴 _ {𝒁}𝒀 _ {2}v}$ (since restricting the Rayleigh quotient (12.36) to $\lbrace\gamma _ {1} = 0\rbrace$ cannot lower its minimum, $\widehat{\kappa} \le \widehat{\kappa} _ {22}$ always holds, and strict inequality $\widehat{\kappa} \lt \widehat{\kappa} _ {22}$ is *necessary and sufficient* for the $\widehat{\kappa}$-eigenspace of $(\overrightarrow{𝒀}^{\prime}𝑴 _ {1}\overrightarrow{𝒀}, 𝑾 _ {𝒁})$ to be 1-dimensional with $\widehat{\gamma} _ {1} \neq 0$ and for the $(2, 2)$ matrix $𝑺(\widehat{\kappa}) := 𝒀 _ {2}^{\prime}(𝑴 _ {1} - \widehat{\kappa}𝑴 _ {𝒁})𝒀 _ {2}$ to be strictly positive definite!). Indeed: (1) If $\widehat{\gamma} = (0, v^{\prime})^{\prime} \neq 0$ achieved $\widehat{\kappa}$, then $\widehat{\kappa} \ge \widehat{\kappa} _ {22}$, contradicting $\widehat{\kappa} \lt \widehat{\kappa} _ {22}$; thus every minimizer of (12.34) has $\widehat{\gamma} _ {1} \neq 0$, and rescaling $\gamma = (1, -\beta _ {2}^{\prime})^{\prime}$ uniquely attains the global minimum $\widehat{\kappa}$ at $\widehat{\beta} _ {2} = -\widehat{\gamma} _ {2}/\widehat{\gamma} _ {1}$. (2) Differentiating $R(\beta _ {2}) := N(\beta _ {2})/D(\beta _ {2})$ where $N(\beta _ {2}) := (𝒀 _ {1} - 𝒀 _ {2}\beta _ {2})^{\prime}𝑴 _ {1}(𝒀 _ {1} - 𝒀 _ {2}\beta _ {2})$ and $D(\beta _ {2}) := (𝒀 _ {1} - 𝒀 _ {2}\beta _ {2})^{\prime}𝑴 _ {𝒁}(𝒀 _ {1} - 𝒀 _ {2}\beta _ {2}) \ge \lambda _ {\min}(𝑾 _ {𝒁})(1 + \Vert\beta _ {2}\Vert^{2}) \gt 0$ yields $\nabla _ {\beta _ {2}}R(\beta _ {2}) = -2D(\beta _ {2})^{-1}\big[𝒀 _ {2}^{\prime}𝑴 _ {1}(𝒀 _ {1} - 𝒀 _ {2}\beta _ {2}) - R(\beta _ {2})𝒀 _ {2}^{\prime}𝑴 _ {𝒁}(𝒀 _ {1} - 𝒀 _ {2}\beta _ {2})\big]$; at $\widehat{\beta} _ {2}$, $R(\widehat{\beta} _ {2}) = \widehat{\kappa}$ gives $𝑺(\widehat{\kappa})\widehat{\beta} _ {2} = 𝒀 _ {2}^{\prime}(𝑴 _ {1} - \widehat{\kappa}𝑴 _ {𝒁})𝒀 _ {1}$ in (12.38), which has a *unique* solution because $\widehat{\kappa} \lt \widehat{\kappa} _ {22} \implies v^{\prime}𝑺(\widehat{\kappa})v \ge (\widehat{\kappa} _ {22} - \widehat{\kappa})v^{\prime}𝒀 _ {2}^{\prime}𝑴 _ {𝒁}𝒀 _ {2}v \gt 0$ for all $v \neq 0$ (note: (12.38) at a general generalized eigenvalue $\kappa$ also admits stationary saddle points of $R(\beta _ {2})$, so evaluating specifically at the *minimum* eigenvalue $\widehat{\kappa} \lt \widehat{\kappa} _ {22}$ selects the global MLE!). (3) Finally, using $𝑴 _ {𝒁}𝒁 _ {1} = 0$, the $k \times k$ block matrix $𝑿^{\prime}(𝑰 _ {n} - \widehat{\kappa}𝑴 _ {𝒁})𝑿 = \bigl[\substack{𝒁 _ {1}^{\prime}𝒁 _ {1}\cr 𝒀 _ {2}^{\prime}𝒁 _ {1}}\mkern4mu \substack{𝒁 _ {1}^{\prime}𝒀 _ {2}\cr 𝒀 _ {2}^{\prime}(𝑰 _ {n} - \widehat{\kappa}𝑴 _ {𝒁})𝒀 _ {2}}\bigr]$ has $(1, 1)$ block $𝒁 _ {1}^{\prime}𝒁 _ {1} \gt 0$ and Schur complement $𝒀 _ {2}^{\prime}(𝑰 _ {n} - \widehat{\kappa}𝑴 _ {𝒁})𝒀 _ {2} - 𝒀 _ {2}^{\prime}𝑷 _ {1}𝒀 _ {2} = 𝑺(\widehat{\kappa}) \gt 0$ (block LDU congruence as in the proof of `Result (A.6 partitioned matrix inverse)`, then `Theorem A.4`, part 1), proving that $𝑿^{\prime}(𝑰 _ {n} - \widehat{\kappa}𝑴 _ {𝒁})𝑿$ is strictly positive definite and invertible with unique solution $(\widehat{\beta} _ {1}^{\prime}, \widehat{\beta} _ {2}^{\prime})^{\prime}$ in (12.37). Counterexample when $\widehat{\kappa} = \widehat{\kappa} _ {22}$: if $𝒀 _ {1} \perp 𝑴 _ {1}𝒁 _ {2}$ while $𝒀 _ {2}$ is predicted by $𝑴 _ {1}𝒁 _ {2}$ with zero correlation to $𝒀 _ {1}$, the minimizing eigenvector can lie in $\lbrace\gamma _ {1} = 0\rbrace$, making $𝑺(\widehat{\kappa})$ singular and $\widehat{\beta} _ {\mathrm{liml}}$ undefined.

**Note.** The first-order-condition derivation of (12.38) and equivalence with (12.37) appears at the end of Section 12.13. Section 12.13 Limited Information Maximum Likelihood. Source passage: Ch_12/Ch_12.md, lines 833-843; proof lines 867-903; manuscript p. 348.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L1370-L1939)

---

### Definition (12.13 k-class estimator and IV representation of LIML)

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.13 limited information maximum likelihood estimator)

**Statement.**
The estimator (12.37) with arbitrary $\kappa$ is known as a **k-class estimator** of $\beta$. While the LIML estimator obtains by setting $\kappa=\widehat{\kappa}$, the least squares estimator is obtained by setting $\kappa=0$ and 2SLS is obtained by setting $\kappa=1$. It is worth observing that the LIML solution satisfies $\widehat{\kappa} \geq 1$.

When the model is just-identified the LIML estimator is identical to the IV and 2SLS estimators. They are only different in the over-identified setting. (One corollary is that under just-identification and normal errors the IV estimator is MLE.)

For inference it is useful to observe that (12.37) shows that $\widehat{\beta} _ {\text {liml }}$ can be written as an IV estimator

$$
    \widehat{\beta} _ {\mathrm{liml}}=\left(\widetilde{𝑿}^{\prime} 𝑿\right)^{-1}\left(\widetilde{𝑿}^{\prime} 𝒀 _ {1}\right)
$$

using the instrument

$$
    \widetilde{𝑿}=\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝑿=\binom{𝑿 _ {1}}{𝑿 _ {2}-\widehat{\kappa} \widehat{𝑼} _ {2}}
$$

where $\widehat{𝑼} _ {2}=𝑴 _ {𝒁} 𝑿 _ {2}$ are the reduced-form residuals from the multivariate regression of the endogenous regressors $Y _ {2}$ on the instruments $Z$. Expressing LIML using this IV formula is useful for variance estimation.

**Referenced equations:**

$$
    \widehat{\beta} _ {\text {liml }}=\left(𝑿^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝑿\right)^{-1}\left(𝑿^{\prime}\left(𝑰 _ {n}-\widehat{\kappa} 𝑴 _ {𝒁}\right) 𝒀 _ {1}\right) . \qquad (12.37)
$$

**Note (addendum).** Mathematical completion: Four algebraic facts asserted in this definition admit short, exact proofs under $𝒁^{\prime}𝒁 \gt 0$ and $\overrightarrow{𝒀}^{\prime}𝑴 _ {𝒁}\overrightarrow{𝒀} \gt 0$ (Theil (1958, Section 6.2); Nagar (1959, Section 2)): (1) *Special cases*: Since $𝑰 _ {n} - \kappa 𝑴 _ {𝒁} = 𝑷 _ {𝒁} + (1 - \kappa)𝑴 _ {𝒁}$, setting $\kappa = 0$ gives $𝑰 _ {n}$ (OLS) and setting $\kappa = 1$ gives $𝑷 _ {𝒁}$ (2SLS in (12.31)). (2) *Proof that* $\widehat{\kappa} \ge 1$: Because $\mathop{\mathrm{col}}\nolimits(𝒁 _ {1}) \subseteq \mathop{\mathrm{col}}\nolimits(𝒁)$, we have $𝑴 _ {1} - 𝑴 _ {𝒁} = 𝑷 _ {𝒁} - 𝑷 _ {1} = 𝑷 _ {2} \ge 0$ (symmetric idempotent, hence positive semidefinite); thus for every ${\gamma \neq 0}$, $\gamma^{\prime}\overrightarrow{𝒀}^{\prime}𝑴 _ {1}\overrightarrow{𝒀}\gamma - \gamma^{\prime}\overrightarrow{𝒀}^{\prime}𝑴 _ {𝒁}\overrightarrow{𝒀}\gamma = \Vert 𝑷 _ {2}\overrightarrow{𝒀}\gamma\Vert^{2} \ge 0$, dividing by $\gamma^{\prime}\overrightarrow{𝒀}^{\prime}𝑴 _ {𝒁}\overrightarrow{𝒀}\gamma \gt 0$ gives $\widehat{\kappa} \ge 1$. (3) *Proof that* $\widehat{\kappa} = 1$ *and* $\widehat{\beta} _ {\mathrm{liml}} = \widehat{\beta} _ {2\mathrm{sls}} = \widehat{\beta} _ {\mathrm{iv}}$ *under just-identification* $\ell _ {2} = k _ {2}$: Let $\widetilde{𝒁} _ {2} := 𝑴 _ {1}𝒁 _ {2} \in ℝ^{n \times \ell _ {2}}$. The matrix $\widetilde{𝒁} _ {2}^{\prime}\overrightarrow{𝒀} \in ℝ^{\ell _ {2} \times (k _ {2} + 1)}$ maps $ℝ^{k _ {2} + 1} \to ℝ^{k _ {2}}$ when $\ell _ {2} = k _ {2}$, so by rank-nullity $\dim\ker(\widetilde{𝒁} _ {2}^{\prime}\overrightarrow{𝒀}) \ge (k _ {2} + 1) - k _ {2} = 1$; any non-zero $\widehat{\gamma} \in \ker(\widetilde{𝒁} _ {2}^{\prime}\overrightarrow{𝒀})$ satisfies $𝑷 _ {2}\overrightarrow{𝒀}\widehat{\gamma} = \widetilde{𝒁} _ {2}(\widetilde{𝒁} _ {2}^{\prime}\widetilde{𝒁} _ {2})^{-1}\widetilde{𝒁} _ {2}^{\prime}\overrightarrow{𝒀}\widehat{\gamma} = 0$, attaining the lower bound $\widehat{\kappa} = 1$ and reducing (12.37) to 2SLS/IV! (4) *Conformability of* $\widetilde{𝑿}$: In the stacked $n \times k$ design-matrix notation $𝑿 = [𝑿 _ {1}, 𝑿 _ {2}]$, read the column-block display horizontally as $\widetilde{𝑿} = (𝑰 _ {n} - \widehat{\kappa}𝑴 _ {𝒁})[𝑿 _ {1}, 𝑿 _ {2}] = [𝑿 _ {1}, 𝑿 _ {2} - \widehat{\kappa}\widehat{𝑼} _ {2}]$ (using $𝑴 _ {𝒁}𝑿 _ {1} = 𝑴 _ {𝒁}𝒁 _ {1} = 0$), while per observation $i$ the $k \times 1$ column vector is $\widetilde{X} _ {i} = (X _ {1i}^{\prime}, (X _ {2i} - \widehat{\kappa}\widehat{u} _ {2i})^{\prime})^{\prime}$; symmetry of $𝑰 _ {n} - \widehat{\kappa}𝑴 _ {𝒁}$ ensures $\widetilde{𝑿}^{\prime}𝑿 = 𝑿^{\prime}\widetilde{𝑿}$.

**Note.** Defines the k-class estimator family (nesting OLS at $\kappa = 0$, 2SLS at $\kappa = 1$, and LIML at $\kappa = \widehat{\kappa} \geq 1$) and rewrites LIML as an IV estimator with instrument $\widetilde{𝑿} = (𝑰 _ n - \widehat{\kappa}𝑴 _ {𝒁})𝑿$. Section 12.13 Limited Information Maximum Likelihood. Source passage: Ch_12/Ch_12.md, lines 847-863; manuscript p. 348-349.

**Note (references).** (1) Nagar, A. L. (1959): “The bias and moment matrix of the general k-class estimators of the parameters in simultaneous equations,” *Econometrica*, 27, 575-595. · [DOI 10.2307/1909352](https://doi.org/10.2307/1909352) (2) Theil, Henri (1958): *Economic Forecasts and Policy*, North-Holland. · No DOI, ISBN or JSTOR identifier found.

---

### Definition (12.14 split-sample IV and jackknife IV estimators)

**Depends on:** Definition (12.7 linear reduced form and least squares estimators), Definition (12.9 instrumental variables and indirect least squares estimators), Definition (12.12 two-stage least squares estimator)

**Statement.**
A possible solution to this problem is to replace $\widehat{W}$ with a predicted value which is uncorrelated with the error $e$. One method is the **split-sample IV (SSIV)** estimator of Angrist and Krueger (1995). Divide the sample randomly into two independent halves $A$ and $B$. Use $A$ to estimate the reduced form and $B$ to estimate the structural coefficient. Specifically, use sample $A$ to construct $\widehat{\Gamma} _ {A}=\left(𝒁 _ {A}^{\prime} 𝒁 _ {A}\right)^{-1}\left(𝒁 _ {A}^{\prime} 𝑿 _ {A}\right)$. Combine this with sample $B$ to create the predicted values $\widehat{𝑾} _ {B}=𝒁 _ {B} \widehat{\Gamma} _ {A}$. The SSIV estimator is $\widehat{\beta} _ {\text {ssiv }}=$ $\left(\widehat{𝑾} _ {B}^{\prime} 𝑿 _ {B}\right)^{-1}\left(\widehat{𝑾} _ {B}^{\prime} 𝒀 _ {B}\right)$. This has lower bias than $\widehat{\beta} _ {2 \text { sls }}$.

A limitation of SSIV is that the results will be sensitive to the sample spliting. One split will produce one estimator; another split will produce a different estimator. Any specific split is arbitrary, so the estimator depends on the specific random sorting of the observations into the samples $A$ and $B$. A second limitation of SSIV is that it is unlikely to work well when the sample size $n$ is small.

A much better solution is obtained by a leave-one-out estimator for $\Gamma$. Specifically, let

$$
    \widehat{\Gamma} _ {(-i)}=\left(𝒁^{\prime} 𝒁-Z _ {i} Z _ {i}^{\prime}\right)^{-1}\left(𝒁^{\prime} 𝑿-Z _ {i} X _ {i}^{\prime}\right)
$$

be the least squares leave-one-out estimator of the reduced form matrix $\Gamma$, and let $\widehat{W} _ {i}=\widehat{\Gamma} _ {(-i)}^{\prime} Z _ {i}$ be the reduced form predicted values. Using $\widehat{W} _ {i}=\widehat{\Gamma} _ {(-i)}^{\prime} Z _ {i}$ as an instrument we obtain the estimator

$$
    \widehat{\beta} _ {\mathrm{jive1}}=\left(\sum _ {i=1}^{n} \widehat{W} _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{W} _ {i} Y _ {i}\right)=\left(\sum _ {i=1}^{n} \mkern0mu \widehat{\Gamma} _ {(-i)}^{\prime} Z _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \widehat{\Gamma} _ {(-i)}^{\prime} Z _ {i} Y _ {i}\right) .
$$

This was called the **jackknife instrumental variables (JIVE1)** estimator by Angrist, Imbens, and Krueger (1999). It first appeared in Phillips and Hale (1977).

Angrist, Imbens, and Krueger (1999) pointed out that a somewhat simpler adjustment also removes the correlation and bias. Define the estimator and predicted value

$$
    \begin{aligned}
    \widetilde{\Gamma} _ {(-i)} & =\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑿-Z _ {i} X _ {i}^{\prime}\right) \cr
    \widetilde{W} _ {i} & =\widetilde{\Gamma} _ {(-i)}^{\prime} Z _ {i}
    \end{aligned}
$$

which only adjusts the $𝒁^{\prime} 𝑿$ component. Their **JIVE2** estimator is

$$
    \widehat{\beta} _ {\text {jive2 }}=\left(\sum _ {i=1}^{n} \widetilde{W} _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widetilde{W} _ {i} Y _ {i}\right)=\left(\sum _ {i=1}^{n} \mkern0mu \widetilde{\Gamma} _ {(-i)}^{\prime} Z _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \widetilde{\Gamma} _ {(-i)}^{\prime} Z _ {i} Y _ {i}\right) .
$$

**Note (addendum).** Mathematical completion: Fast $O(n\ell k)$ computation and exact finite-sample domain conditions for JIVE1 and JIVE2 follow from the Sherman–Morrison leave-one-out formula (`Result (A.6 Sherman-Morrison formula)`, `Theorem 3.7`; Phillips and Hale (1977, Section 2); Angrist, Imbens, and Krueger (1999, Section 2)): assume $𝒁^{\prime}𝒁 \gt 0$ and define the instrument leverage $h _ {i} := Z _ {i}^{\prime}(𝒁^{\prime}𝒁)^{-1}Z _ {i} \in [0, 1]$ (`Theorem 3.6`). (1) *JIVE1 domain and fast formula*: By `Result (A.6 Sherman-Morrison formula)`, $𝒁^{\prime}𝒁 - Z _ {i}Z _ {i}^{\prime}$ is invertible if and only if $h _ {i} \lt 1$ for every $i = 1, \dots, n$ (which fails if any observation belongs to a singleton cell of a binary/categorical instrument!), in which case $\widehat{W} _ {i} = \widehat{\Gamma} _ {(-i)}^{\prime}Z _ {i} = \frac{\widehat{\Gamma}^{\prime}Z _ {i} - h _ {i}X _ {i}}{1 - h _ {i}}$ (using $(𝒁^{\prime}𝒁 - Z _ {i}Z _ {i}^{\prime})^{-1}Z _ {i} = (1 - h _ {i})^{-1}(𝒁^{\prime}𝒁)^{-1}Z _ {i}$), and existence of $\widehat{\beta} _ {\mathrm{jive1}}$ requires $\det(\sum _ {i=1}^{n}\widehat{W} _ {i}X _ {i}^{\prime}) \neq 0$. Under i.i.d. sampling with conditional mean independence $𝔼[e _ {i} \mid Z _ {i}] = 0$ $ℙ$-a.s., $\widehat{\Gamma} _ {(-i)}$ is measurable with respect to $\lbrace(X _ {j}, Z _ {j}) : j \neq i\rbrace \cup \lbrace Z _ {i}\rbrace$, so by `Theorem 2.1` $𝔼[\widehat{W} _ {i}e _ {i}] = 𝔼[\widehat{\Gamma} _ {(-i)}^{\prime}Z _ {i}𝔼[e _ {i} \mid Z _ {i}, \lbrace(X _ {j}, Z _ {j}) _ {j \neq i}\rbrace]] = 0$, completely eliminating the own-observation finite-sample covariance $𝔼[(\widehat{\Gamma}^{\prime}Z _ {i})e _ {i} \mid 𝒁] = h _ {i}𝔼[X _ {i}e _ {i} \mid Z _ {i}]$ that drives the $O(\ell/n)$ many-instrument bias $n^{-1}\sum _ {i=1}^{n}h _ {i}\Sigma _ {2e} = (\ell/n)\Sigma _ {2e}$ of 2SLS (`Theorem 12.19`)! (2) *JIVE2 domain and heteroskedastic many-instrument caveat*: $\widetilde{W} _ {i} = \widetilde{\Gamma} _ {(-i)}^{\prime}Z _ {i} = \widehat{\Gamma}^{\prime}Z _ {i} - h _ {i}X _ {i} = \sum _ {j \neq i}P _ {ij}X _ {j}$ (where $P _ {ij} := Z _ {i}^{\prime}(𝒁^{\prime}𝒁)^{-1}Z _ {j}$) is well-defined whenever $𝒁^{\prime}𝒁 \gt 0$ even if some $h _ {i} = 1$, and satisfies $𝔼[\widetilde{W} _ {i}e _ {i} \mid 𝒁] = \sum _ {j \neq i}P _ {ij}𝔼[X _ {j}e _ {i} \mid 𝒁] = 0$ under independent observations with $𝔼[e _ {i} \mid 𝒁] = 0$, making JIVE2 consistent even under heteroskedastic many-weak-instrument asymptotics where LIML can lose consistency (Chao, Swanson, Hausman, Newey, and Woutersen (2012, Theorem 2)), although in $\sum _ {i=1}^{n}\widetilde{W} _ {i}X _ {i}^{\prime} = 𝑿^{\prime}(𝑷 _ {𝒁} - 𝑫 _ {h})𝑿$ (with $𝑫 _ {h} := \mathop{\mathrm{diag}}\nolimits(h _ {1}, \dots, h _ {n}){}$) the denominator matrix is symmetric for JIVE2 ($𝑷 _ {𝒁} - 𝑫 _ {h}$) whereas JIVE1's matrix $(𝑰 _ {n} - 𝑫 _ {h})^{-1}(𝑷 _ {𝒁} - 𝑫 _ {h})$ is asymmetric unless leverages $h _ {i}$ are constant.

**Note.** Defines the Angrist-Krueger (1995) split-sample IV (SSIV) estimator and the Phillips-Hale (1977) / Angrist-Imbens-Krueger (1999) leave-one-out jackknife IV estimators JIVE1 and JIVE2 (whose fast leave-one-out computation uses Theorem 3.7). Section 12.14 Split-Sample IV and JIVE. Source passage: Ch_12/Ch_12.md, lines 929-960; manuscript p. 350-351.

**Note (references).** (1) Angrist, Joshua D. and Alan B. Krueger (1995): “Split sample instrumental variables estimates of the return to schooling,” *Journal of Business and Economic Statistics*, 13, 225-235. · [DOI 10.1080/07350015.1995.10524597](https://doi.org/10.1080/07350015.1995.10524597) (2) Angrist, Joshua D. and Alan B. Krueger (1995): “Split-sample instrumental variables estimates of the return to schooling,” *Journal of Business and Economic Statistics*, 13, 225-235. · [DOI 10.1080/07350015.1995.10524597](https://doi.org/10.1080/07350015.1995.10524597) (3) Angrist, Joshua D., Guido W. Imbens, and Alan B. Krueger (1999): “Jackknife instrumental variables estimation,” *Journal of Applied Econometrics*, 14, 57-67. · [DOI 10.1002/(sici)1099-1255(199901/02)14:1<57::aid-jae501>3.0.co;2-g](https://doi.org/10.1002/%28sici%291099-1255%28199901/02%2914:1%3C57::aid-jae501%3E3.0.co;2-g) (4) Chao, John C., Norman R. Swanson, Jerry A. Hausman, Whitney K. Newey, and Tiemen Woutersen (2012): “Asymptotic distribution of JIVE in a heteroskedastic IV regression with many instruments,” *Econometric Theory*, 28, 42-86. · [DOI 10.1017/s0266466611000120](https://doi.org/10.1017/s0266466611000120) (5) Phillips, G. D. A. and C. Hale (1977): “The bias of instrumental variable estimators of simultaneous equation systems,” *International Economic Review*, 18, 219-228. · [DOI 10.2307/2525779](https://doi.org/10.2307/2525779) (6) Phillips, Garry D. A. and C. Hale (1977): “The bias of instrumental variable estimators of simultaneous equation systems,” *International Economic Review*, 18, 219-228. · [DOI 10.2307/2525779](https://doi.org/10.2307/2525779)

---

### Assumption 12.1

**Depends on:** Definition (12.4 exogenous regressor and partitioned structural equation), Definition 12.1

**Statement.**
**Assumption 12.1**

1. The variables $\left(Y _ {1 i}, X _ {i}, Z _ {i}\right), i=1, \ldots, n$, are independent and identically distributed.
2. $𝔼\left[Y _ {1}^{2}\right]\lt\infty$.
3. $𝔼\Vert X\Vert^{2}\lt\infty$.
4. $𝔼\Vert Z\Vert^{2}\lt\infty$.
5. $𝔼\left[Z Z^{\prime}\right]$ is positive definite.
6. $𝔼\left[Z X^{\prime}\right]$ has full rank $k$.
7. $𝔼[Z e]=0$.

**Note (addendum).** Mathematical completion: In `Mathlib` / `MeasureTheory`, `Assumption 12.1` postulates an i.i.d. sequence $(Y _ {1i}, X _ {i}, Z _ {i}) _ {i \ge 1}$ of Borel-measurable random vectors on $(\Omega, ℱ, ℙ)$ with $(Y _ {1}, X, Z) \in L^{2}(ℙ; ℝ) \times L^{2}(ℙ; ℝ^{k}) \times L^{2}(ℙ; ℝ^{\ell})$ (`MemLp` with exponent ${2}$), together with a structural parameter $\beta \in ℝ^{k}$ defining $e _ {i} := Y _ {1i} - X _ {i}^{\prime}\beta$. Parts 2–4 automatically guarantee that all population expectations in parts 5–7 are finite (`Integrable` in $L^{1}(ℙ){}$): by `Result (Minkowski's Inequality B.34)`, $(𝔼[e^{2}])^{1/2} \le (𝔼[Y _ {1}^{2}])^{1/2} + \Vert\beta\Vert(𝔼\Vert X\Vert^{2})^{1/2} \lt \infty$; by `Result (Cauchy-Schwarz Inequality B.32)`, $𝔼\Vert ZZ^{\prime}\Vert _ {F} = 𝔼\Vert Z\Vert^{2} \lt \infty$, $𝔼\Vert ZX^{\prime}\Vert _ {F} \le (𝔼\Vert Z\Vert^{2})^{1/2}(𝔼\Vert X\Vert^{2})^{1/2} \lt \infty$, and $𝔼\Vert Ze\Vert \le (𝔼\Vert Z\Vert^{2})^{1/2}(𝔼[e^{2}])^{1/2} \lt \infty$. Notice also that part 6 ($\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}]) = k$) implicitly forces $\ell \ge k$, while part 7 ($𝔼[Z e] = 0$) requires only unconditional linear orthogonality rather than $𝔼[e \mid Z] = 0$ $ℙ$-a.s.

**Note.** Collects i.i.d. sampling, finite second moments of $(Y _ 1, X, Z)$, positive definiteness of $𝔼[Z Z']$, full column rank $k$ of $𝔼[Z X']$, and instrument exogeneity $𝔼[Z e] = 0$. Section 12.15 Consistency of 2SLS. Source passage: Ch_12/Ch_12.md, lines 972-980; manuscript p. 351.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L2047-L2062)

---

[Previous part](part_02.md) · [Next part](part_04.md)
