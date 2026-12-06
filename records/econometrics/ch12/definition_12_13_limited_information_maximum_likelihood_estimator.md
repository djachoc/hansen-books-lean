[Econometrics: records](../README.md) / [`ch12`](README.md)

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
