[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition 10.12

**Depends on:** Definition (10.2 parametric model and parameter space), Definition 10.11

**Statement.**
**Definition 10.12** The **pseudo-true parameter** $\theta _ {0}$ for a model $f _ {\theta}$ which best fits the true density $f$ based on Kullback-Leibler divergence is

$$
    \theta _ {0}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{KLIC}}\nolimits\left(f, f _ {\theta}\right) .
$$

**Note (addendum).** Mathematical completion: Well-definedness of a unique pseudo-true parameter $\theta _ {0} \in \Theta$ (White (1982, Theorem 2.2)) requires three conditions that need not hold automatically under mis-specification: (i) finiteness $\inf _ {\theta \in \Theta}\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}) \lt \infty$ (if $\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}) = +\infty$ for all $\theta \in \Theta$, every $\theta \in \Theta$ trivially ties at $+\infty$), (ii) attainment of the infimum on $\Theta$ (which can fail on non-compact $\Theta$, as when fitting Student $t _ {\nu}$ on $\nu \in (0, \infty)$ to $f = \phi$, where $\inf _ {\nu \gt 0}\mathop{\mathrm{KLIC}}\nolimits(\phi, t _ {\nu}) = 0$ is approached as $\nu \to \infty$ but never attained), and (iii) uniqueness of the global minimizer in $\Theta$. Remarkably, Gourieroux, Monfort, and Trognon (1984, Theorem 1) and Gourieroux, Monfort, and Trognon (1984, Theorem 2) prove that under distributional mis-specification, a working likelihood family recovers the true mean (or conditional expectation function) across *all* data-generating distributions with that mean if and only if the working family is a linear exponential family parameterized by its mean—explaining why normal OLS/NLS, Bernoulli logit/probit for binary $Y$, exponential (`Example (10.19 robust exponential variance)`), and Poisson QMLE (`hansen_2022_econometrics :: Result (26.11 Poisson QMLE under CEF specification)`) remain consistent for mean parameters under distributional mis-specification, whereas censored normal Tobit MLE (`hansen_2022_econometrics :: Definition (27.5 Tobit maximum likelihood estimator)`) converges to a shifted pseudo-true vector under non-normality or heteroskedasticity.

**Note.** Section 10.17 Approximating Models. Source passage: Ch_10/Ch_10.md, lines 1016-1020; manuscript p. 215.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471) (2) Gourieroux, Christian, Alain Monfort, and Alain Trognon (1984): “Pseudo maximum likelihood methods: Theory,” *Econometrica*, 52, 681-700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)
