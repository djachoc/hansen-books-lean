<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch22.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 2 entries (2 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (Section 22.2 Examples)

**Depends on:** Definition (22.1 m-estimator and criterion function)

**Statement.**
There are many m-estimators in common econometric usage. Some examples include the following.

1. Ordinary Least Squares: $\rho_{i}(\theta)=\left(Y_{i}-X_{i}^{\prime} \theta\right)^{2}$.
2. Nonlinear Least Squares: $\rho_{i}(\theta)=\left(Y_{i}-m\left(X_{i}, \theta\right)\right)^{2}$ (Chapter 23).
3. Least Absolute Deviations: $\rho_{i}(\theta)=\left|Y_{i}-X_{i}^{\prime} \theta\right|$ (Chapter 24).
4. Quantile Regression: $\rho_{i}(\theta)=\left(Y_{i}-X_{i}^{\prime} \theta\right)\left(\tau-\mathbb{1}\left\{\left(Y_{i}-X_{i}^{\prime} \theta\right)<0\right\}\right)$ (Chapter 24).
5. Maximum Likelihood: $\rho_{i}(\theta)=-\log f\left(Y_{i} \mid X_{i}, \theta\right)$.

The final category - Maximum Likelihood Estimation - includes many estimators as special cases. This includes many standard estimators of limited-dependent-variable models (Chapters 25-27). To illustrate, the **probit model** for a binary dependent variable is

$$
\mathbb{P}[Y=1 \mid X]=\Phi\left(X^{\prime} \theta\right)
$$

where $\Phi(u)$ is the normal cumulative distribution function. We will study probit estimation in detail in Chapter 25. The negative log-density function is

$$
\rho_{i}(\theta)=-Y_{i} \log \left(\Phi\left(X_{i}^{\prime} \theta\right)\right)-\left(1-Y_{i}\right) \log \left(1-\Phi\left(X_{i}^{\prime} \theta\right)\right) .
$$

Not all nonlinear estimators are m-estimators. Examples include method of moments, GMM, and minimum distance.

**Note (addendum).** Mathematical completion: In the binary probit criterion $\rho_{i}(\theta) = -Y_{i}\log\Phi(X_{i}^{\prime}\theta) - (1 - Y_{i})\log(1 - \Phi(X_{i}^{\prime}\theta))$, finiteness on $\mathbb{R}^{k}$ relies on $Y_{i} \in \{0, 1\}$ and $0 < \Phi(u) < 1$ for all $u \in \mathbb{R}$; moreover, because $\frac{d^{2}}{du^{2}}\log\Phi(u) = -\frac{\phi(u)}{\Phi(u)}\bigl(u + \frac{\phi(u)}{\Phi(u)}\bigr) < 0$ for all $u \in \mathbb{R}$ (by the Mills-ratio bound $\phi(u) + u\Phi(u) > 0$) and $1 - \Phi(u) = \Phi(-u)$, $\theta \mapsto \rho_{i}(\theta)$ is globally convex on $\mathbb{R}^{k}$ for every realisation and $S(\theta)$ is strictly convex whenever $\mathbb{E}[XX^{\prime}] > 0$. By contrast, overidentified GMM minimizes $(\frac{1}{n}\sum_{i=1}^{n}g_{i}(\theta))^{\prime}\widehat{\boldsymbol{W}}(\frac{1}{n}\sum_{i=1}^{n}g_{i}(\theta))$, a quadratic form in sample averages rather than a single sample average $n^{-1}\sum_{i=1}^{n}\rho(Y_{i}, X_{i}, \theta)$.

**Note.** Surveys five leading m-estimators (OLS, nonlinear least squares, least absolute deviations, quantile regression, and maximum likelihood) and writes out the binary probit model and its negative log-density criterion, whose full treatment is given in Chapter 25. Section 22.2 Examples. Source passage: Ch_22/Ch_22.md, lines 26-46; manuscript p. 761-762.

---

### Example (22.3 CPS marriage probit)

**Depends on:** Definition (22.1 m-estimator and criterion function), Example (Section 22.2 Examples)

**Statement.**
We illustrate using the probit model of the previous section. We use the CPS dataset for $Y$ equal to an indicator that the individual is married ${ }^{1}$, and set the regressors equal to years of education, age, and age squared. We obtain the following estimates

$$
\mathbb{P}[\mathit{married}=1]=\Phi\left(\underset{(.002)}{0.031}\ \mathit{education}+\underset{(0.3)}{16.4}\left(\frac{\mathit{age}}{100}\right)-\underset{(0.4)}{16.7}\left(\frac{\mathit{age}}{100}\right)^{2}+\underset{(0.07)}{3.73}\right) .
$$

Standard error calculation will be discussed in Section 22.8. In this application we see that the probability of marriage is increasing in years of *education* and is an increasing yet concave function of *age*.

${ }^{1}$ We define *married*=1 if *marital* equals 1, 2, or 3.

**Note (addendum).** Mathematical completion: Writing $a = \mathit{age}/100$, the estimated probit index $u(\mathit{education}, a) = 0.031\,\mathit{education} + 16.4a - 16.7a^{2} + 3.73$ has partial derivatives $\partial u / \partial\,\mathit{education} = 0.031 > 0$ (so $\Phi(u)$ is strictly increasing in *education* since $\Phi' = \phi > 0$), $\partial u / \partial a = 16.4 - 33.4a$, and $\partial^{2}u / \partial a^{2} = -33.4 < 0$. However, the text's qualitative gloss that the probability of marriage is "an increasing yet concave function of *age*" requires two qualifications: (1) $\partial\Phi(u)/\partial a = \phi(u)(16.4 - 33.4a) > 0$ holds only up to the turning point $a^{*} = 16.4/33.4 \approx 0.4910$, i.e. $\mathit{age} < 49.10$ years, and is strictly *decreasing* for $\mathit{age} > 49.10$ years; and (2) for the nonlinear link $\Phi$, $\partial^{2}\Phi(u)/\partial a^{2} = \phi(u)[u_{aa} - u(u_{a})^{2}]$ is negative whenever $u \ge 0$ and $u_{aa} < 0$, but can turn positive (convex) when $u < u_{aa}/(u_{a})^{2} < 0$ in the left tail (note also that the printed intercept $+3.73$ makes $u > 3.73$ and $\Phi(u) > 0.9999$ across ages $0$–$98$, indicating a likely sign slip for $-3.73$ in the reported table).

**Note.** Empirical binary probit illustration on CPS data; calculation of the reported standard errors is covered in Section 22.8. Section 22.3 Identification and Estimation. Source passage: Ch_22/Ch_22.md, lines 70-76, 426-426; manuscript p. 762.
