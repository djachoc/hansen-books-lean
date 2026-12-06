[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.6

**Depends on:** Definition (13.12 two-sided likelihood ratio test), Definition 13.9

**Regime.** Simple null is true, parametric likelihood with a vector parameter and a Hessian variance estimator, large sample, no moment condition stated.

**Delivers.** Asymptotic chi-square law of the likelihood ratio and asymptotic size α for the chi-square critical value.

**Statement.**
**Theorem 13.6** For simple null hypotheses, under $ℍ _ {0}$

$$
    \mathrm{LR} _ {n}=\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽}^{-1}\left(\widehat{\theta}-\theta _ {0}\right)+o _ {p}(1) \underset{d}{\longrightarrow} \chi _ {m}^{2} .
$$

The test "Reject $ℍ _ {0}$ if $\mathrm{LR} _ {n}\gt q _ {1-\alpha}$", the latter the $1-\alpha$ quantile of the $\chi _ {m}^{2}$ distribution, has asymptotic size $\alpha$.

**Proof.**
An asymptotic approximation shows that the likelihood ratio of a simple null against a composite alternative is similar to a t test. This can be seen by taking a Taylor series expansion. Let $\theta \in ℝ^{k}$.

The likelihood ratio statistic is

$$
    \mathrm{LR} _ {n}=2\left(\ell _ {n}(\widehat{\theta})-\ell _ {n}\left(\theta _ {0}\right)\right) .
$$

Take a second order Taylor series approximation to $\ell _ {n}\left(\theta _ {0}\right)$ about the MLE $\widehat{\theta}$:

$$
    \ell _ {n}\left(\theta _ {0}\right) \simeq \ell _ {n}(\widehat{\theta})+\frac{\partial}{\partial \theta} \ell _ {n}(\widehat{\theta})^{\prime}\left(\widehat{\theta}-\theta _ {0}\right)+\frac{1}{2}\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}(\widehat{\theta})\left(\widehat{\theta}-\theta _ {0}\right) .
$$

The first-order condition for the MLE is $\frac{\partial}{\partial \theta} \ell _ {n}(\widehat{\theta})=0$ so the second term on the RHS is zero. The second derivative of the log-likelihood is the negative inverse of the Hessian estimator $\widehat{𝑽}$ of the asymptotic variance of $\widehat{\theta}$. Thus the above expression can be written as

$$
    \ell _ {n}\left(\theta _ {0}\right) \simeq \ell _ {n}(\widehat{\theta})-\frac{1}{2}\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽}^{-1}\left(\widehat{\theta}-\theta _ {0}\right) .
$$

Inserted into the formula for the likelihood ratio statistic we have

$$
    \mathrm{LR} _ {n} \simeq\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽}^{-1}\left(\widehat{\theta}-\theta _ {0}\right) .
$$

As $n \rightarrow \infty$ this converges in distribution to a $\chi _ {m}^{2}$ distribution, where $m$ is the dimension of $\theta$.

This means that the critical value should be the $1-\alpha$ quantile of the $\chi _ {m}^{2}$ distribution for asymptotically correct size.

**Note (printed slip).** The first-order Taylor term uses θ̂ − θ₀ in expanding at θ̂. Its increment is θ₀ − θ̂, and the score at the expansion point is zero.

**Note (addendum).** Mathematical completion (Wilks (1938); Wald (1943); Rao (1948); van der Vaart (1998, Theorem 16.7); Newey and McFadden (1994, Theorem 9.2)): First note three notation/sign conventions in the printed derivation: (i) the parameter dimension written $k$ in the opening sentence equals $m \ge 1$ in the limit $\chi _ {m}^{2}$; (ii) in the Taylor expansion of $\ell _ {n}(\theta _ {0})$ about $\widehat{\theta}$, the linear increment is $(\theta _ {0} - \widehat{\theta})$ rather than $(\widehat{\theta} - \theta _ {0})$, which vanishes identically once $\frac{\partial}{\partial \theta}\ell _ {n}(\widehat{\theta}) = 0$ is imposed; and (iii) since $\ell _ {n}(\theta) = \sum _ {i=1}^{n}\log f(X _ {i} \mid \theta)$ is unnormalized, $\widehat{𝑽} := (-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}}\ell _ {n}(\widehat{\theta}))^{-1} = (n\widehat{ℋ} _ {\theta})^{-1}$ is the estimated **sampling covariance** of $\widehat{\theta}$ ($n\widehat{𝑽} = \widehat{𝑽} _ {1} \xrightarrow{p} ℐ(\theta _ {0})^{-1}$ in `Definition (10.15 sample Hessian estimator)` and `Theorem 10.11`). *Complete proof under correct specification*: Assume the regular i.i.d. MLE hypotheses of `Theorem 10.9` at $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta) \subseteq ℝ^{m}$, $\log f(X \mid \cdot) \in C^{2}(𝒩)$ on a convex open neighborhood $𝒩 \subseteq \Theta$ of $\theta _ {0}$, positive definite Fisher information equal to expected Hessian $ℐ(\theta _ {0}) = ℋ(\theta _ {0}) \gt 0$ (`Theorem 10.5`), $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ (`Theorem 10.8`), and locally uniform Hessian consistency $\sup _ {\Vert\theta - \theta _ {0}\Vert \le \delta _ {n}}\Vert ℋ _ {n}(\theta) - ℋ(\theta _ {0})\Vert \xrightarrow{p} 0$ ($\delta _ {n} \downarrow 0$) for $ℋ _ {n}(\theta) := -\frac{1}{n}\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}}\ell _ {n}(\theta)$. Then $E _ {n} := \lbrace\widehat{\theta} \in 𝒩,\thinspace \frac{\partial}{\partial \theta}\ell _ {n}(\widehat{\theta}) = 0,\thinspace ℋ _ {n}(\widehat{\theta}) \gt 0\rbrace$ satisfies $ℙ _ {\theta _ {0}}[E _ {n}] \to 1$. On $E _ {n}$, second-order Taylor expansion with exact mean-value point $\bar{\theta} _ {n} = \widehat{\theta} + \tau _ {n}(\theta _ {0} - \widehat{\theta})$ ($\tau _ {n} \in [0, 1]$) gives $\mathrm{LR} _ {n} = 2(\ell _ {n}(\widehat{\theta}) - \ell _ {n}(\theta _ {0})) = Z _ {n}^{\prime}ℋ _ {n}(\bar{\theta} _ {n})Z _ {n}$ where $Z _ {n} := \sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} Z \sim \mathrm{N}(0, ℐ(\theta _ {0})^{-1})$. Since $\Vert\bar{\theta} _ {n} - \theta _ {0}\Vert \le \Vert\widehat{\theta} - \theta _ {0}\Vert = O _ {p}(n^{-1/2})$, both $ℋ _ {n}(\bar{\theta} _ {n})$ and $\widehat{ℋ} _ {\theta} = ℋ _ {n}(\widehat{\theta})$ converge in probability to $ℐ(\theta _ {0}) \gt 0$; thus for the Wald statistic $W _ {n} := (\widehat{\theta} - \theta _ {0})^{\prime}\widehat{𝑽}^{-1}(\widehat{\theta} - \theta _ {0}) = Z _ {n}^{\prime}\widehat{ℋ} _ {\theta}Z _ {n}$ (`hansen_2022_econometrics :: Definition (9.9 Wald statistic)`, `hansen_2022_econometrics :: Theorem 9.2`), $\vert\mathrm{LR} _ {n} - W _ {n}\vert \le \Vert Z _ {n}\Vert^{2}\thinspace\Vert ℋ _ {n}(\bar{\theta} _ {n}) - \widehat{ℋ} _ {\theta}\Vert = O _ {p}(1)o _ {p}(1) = o _ {p}(1)$ (and likewise for Rao's score statistic $\mathrm{LM} _ {n} := (\frac{1}{\sqrt{n}}\frac{\partial}{\partial\theta}\ell _ {n}(\theta _ {0}))^{\prime}ℋ _ {n}(\theta _ {0})^{-1}(\frac{1}{\sqrt{n}}\frac{\partial}{\partial\theta}\ell _ {n}(\theta _ {0})) = W _ {n} + o _ {p}(1)$; `hansen_2022_econometrics :: Definition (9.16 score statistic)`). By `Theorem 8.6`, `Theorem 8.7`, and `Theorem 5.23`, $W _ {n} \xrightarrow{d} Z^{\prime}ℐ(\theta _ {0})Z \sim \chi _ {m}^{2}$, so $\mathrm{LR} _ {n} \xrightarrow{d} \chi _ {m}^{2}$ and continuity of the $\chi _ {m}^{2}$ CDF gives $ℙ _ {\theta _ {0}}[\mathrm{LR} _ {n} \gt q _ {1-\alpha}] \to \alpha$. Under Pitman local alternatives $\theta _ {n} = \theta _ {0} + h/\sqrt{n}$, $\mathrm{LR} _ {n}, W _ {n}, \mathrm{LM} _ {n} \xrightarrow{d} \chi _ {m}^{2}(h^{\prime}ℐ(\theta _ {0})h)$ (van der Vaart (1998, Theorem 16.7); Newey and McFadden (1994, Theorem 9.2); `hansen_2022_econometrics :: Theorem 9.11`), while under any fixed $\theta _ {1} \ne \theta _ {0}$ with $\ell(\theta _ {0}) \lt \ell(\theta _ {1})$ (`Theorem 10.12`), $n^{-1}\mathrm{LR} _ {n} \xrightarrow{p} 2(\ell(\theta _ {1}) - \ell(\theta _ {0})) \gt 0$ so power ${\to 1}$. *Breakdown under misspecification*: If the parametric model is misspecified so the Information Matrix Equality fails ($ℐ(\theta _ {0}) \ne ℋ(\theta _ {0})$ at the pseudo-true $\theta _ {0}$, `Theorem 10.15`), `Theorem 10.16` (`hansen_2022_econometrics :: Theorem 22.4`; White (1982, Theorem 3.2)) gives $Z _ {n} \xrightarrow{d} Z _ {\ast} \sim \mathrm{N}(0, ℋ(\theta _ {0})^{-1}ℐ(\theta _ {0})ℋ(\theta _ {0})^{-1})$, so $\mathrm{LR} _ {n} = Z _ {n}^{\prime}ℋ _ {n}(\bar{\theta} _ {n})Z _ {n} \xrightarrow{d} Z _ {\ast}^{\prime}ℋ(\theta _ {0})Z _ {\ast} \stackrel{d}{=} \sum _ {j=1}^{m}\lambda _ {j}U _ {j}^{2}$ ($U _ {j} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$; Kent (1982, Theorem 3.1)), where $\lambda _ {1}, \dots, \lambda _ {m} \ge 0$ are the eigenvalues of $ℋ(\theta _ {0})^{-1/2}ℐ(\theta _ {0})ℋ(\theta _ {0})^{-1/2}$ (which equals $\chi _ {m}^{2}$ iff $ℐ(\theta _ {0}) = ℋ(\theta _ {0}){}$), whereas the sandwich-robust Wald statistic $n(\widehat{\theta} - \theta _ {0})^{\prime}(\widehat{ℋ} _ {\theta}^{-1}\widehat{ℐ} _ {\theta}\widehat{ℋ} _ {\theta}^{-1})^{-1}(\widehat{\theta} - \theta _ {0})$ (`Definition (10.19 robust covariance and standard errors)`, `Theorem 10.17`, $ℐ(\theta _ {0}) \gt 0$) retains its $\chi _ {m}^{2}$ limit.

**Note.** Section 13.13 derives the quadratic approximation by Taylor expansion about the MLE and uses its limiting distribution to choose the critical value. Section 13.13 Likelihood Ratio and t tests. Source passage: Ch_13/Ch_13.md, lines 563-569; proof lines 533-561; manuscript p. 289.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kent, John T. (1982): “Robust properties of likelihood ratio tests,” *Biometrika*, 69, 19-27. · [DOI 10.1093/biomet/69.1.19](https://doi.org/10.1093/biomet/69.1.19) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (4) Rao, C. Radhakrishna (1948): “Large sample tests of statistical hypotheses concerning several parameters with applications to problems of estimation,” *Mathematical Proceedings of the Cambridge Philosophical Society*, 44, 50-57. · [DOI 10.1017/s0305004100023987](https://doi.org/10.1017/s0305004100023987) (5) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256) (6) Wald, Abraham. (1943): “Tests of statistical hypotheses concerning several parameters when the number of observations is large,” *Transactions of the American Mathematical Society*, 54, 426-482. · [DOI 10.1090/s0002-9947-1943-0012401-3](https://doi.org/10.1090/s0002-9947-1943-0012401-3) (7) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526) (8) Wilks, S. S. (1938): “The large-sample distribution of the likelihood ratio for testing composite hypotheses,” *The Annals of Mathematical Statistics*, 9, 60-62. · [DOI 10.1214/aoms/1177732360](https://doi.org/10.1214/aoms/1177732360)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_PSE/Ch13/RegularMLEBridge.lean#L951-L1020). Added: the density is positive at every observation and at every parameter value, also outside the parameter space. So its support cannot depend on the parameter. Also: [`theorem_13_6_bridge_dqm`](../../../lean/Hansen_PSE/Ch13/RegularMLEBridge.lean#L149-L294), [`theorem_13_6_bridge_envelope`](../../../lean/Hansen_PSE/Ch13/RegularMLEBridge.lean#L67-L127), [`theorem_13_6_bridge_asymptoticallyLinear`](../../../lean/Hansen_PSE/Ch13/RegularMLEBridge.lean#L634-L809), [`theorem_13_6_bridge_hessian`](../../../lean/Hansen_PSE/Ch13/RegularMLEBridge.lean#L382-L520), [`theorem_13_6`](../../../lean/Hansen_PSE/Ch13/LikelihoodRatioTests.lean#L114-L411)
