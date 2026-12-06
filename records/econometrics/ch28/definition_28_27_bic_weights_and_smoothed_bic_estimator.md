[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.27 BIC weights and Smoothed BIC estimator)

**Depends on:** Definition (28.2 likelihood BIC and AIC), Definition 28.4, Definition (28.26 model averaging estimator and equal weighting)

**Statement.**
To describe the method completely, we have a set of models $\overline{ℳ}=\left\lbrace ℳ _ {1}, \ldots, ℳ _ {M}\right\rbrace$. Each model $f _ {m}\left(y, \theta _ {m}\right)$ depends on a $K _ {m} \times 1$ parameter vector $\theta _ {m}$ which is estimated by the maximum likelihood. The maximized likelihood is $L _ {m}\left(\widehat{\theta} _ {m}\right)=f _ {m}\left(Y, \widehat{\theta} _ {m}\right)$. The BIC for model $m$ is $\mathrm{BIC} _ {m}=-2 \log L _ {m}\left(\widehat{\theta} _ {m}\right)+K _ {m} \log (n)$.

The **BIC weights** are

$$
    w _ {m}=\frac{\exp \left(-\mathrm{BIC} _ {m} / 2\right)}{\sum _ {j=1}^{M} \exp \left(-\mathrm{BIC} _ {j} / 2\right)} .
$$

Some properties of the BIC weights are as follows. They are non-negative so all models receive positive weight. Some models can receive weight arbitrarily close to zero and in practice many estimated models may receive BIC weight that is essentially zero. The model which is selected by BIC receives the greatest weight and models which have BIC values close to the minimum receive weights closest to the largest weight. Models whose BIC is not close to the minimum receive weight near zero.

The **Smoothed BIC (SBIC)** estimator is

$$
    \widehat{\theta} _ {\text {sbic }}=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} .
$$

Computationally it is better to implement smoothed BIC with what are called "BIC differences" rather than the actual values of the BIC, as the formula as written can produce numerical overflow problems. The difficulty is due to the exponentiation in the formula. This problem can be eliminated as follows. Let

$$
    \mathrm{BIC}^{\ast}=\min _ {1 \leq m \leq M} \mathrm{BIC} _ {m}
$$

denote the lowest BIC among the models and define the BIC differences

$$
    \Delta \mathrm{BIC} _ {m}=\mathrm{BIC} _ {m}-\mathrm{BIC}^{\ast} .
$$

Then

$$
    \begin{aligned}
    w _ {m} & =\frac{\exp \left(-\mathrm{BIC} _ {m} / 2\right)}{\sum _ {j=1}^{M} \exp \left(-\mathrm{BIC} _ {j} / 2\right)} \cr
    & =\frac{\exp \left(-\mathrm{BIC} _ {m} / 2\right) \exp \left(\mathrm{BIC}^{\ast} / 2\right)}{\sum _ {j=1}^{M} \exp \left(-\mathrm{BIC} _ {j} / 2\right) \exp \left(\mathrm{BIC}^{\ast} / 2\right)} \cr
    & =\frac{\exp \left(-\Delta \mathrm{BIC} _ {m} / 2\right)}{\sum _ {j=1}^{M} \exp \left(-\Delta \mathrm{BIC} _ {j} / 2\right)} .
    \end{aligned}
$$

**Referenced equations:**

$$
    \mathrm{BIC}=-2 \ell _ {n}(\widehat{\theta})+K \log (n) . \qquad (28.6)
$$

$$
    \widehat{\theta}(w)=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} . \qquad (28.29)
$$

**Note (addendum).** Mathematical completion: Assuming finite $\mathrm{BIC} _ {1}, \dots, \mathrm{BIC} _ {M} \in ℝ$ on a common dominating measure and common sample $Y$, $\Delta\mathrm{BIC} _ {m} = \mathrm{BIC} _ {m} - \min _ {j}\mathrm{BIC} _ {j} \ge 0$ attains ${0}$ for at least one model $m^{\ast}$, so $\exp(-\Delta\mathrm{BIC} _ {m}/2) \in (0, 1]$ and $\sum _ {j=1}^{M}\exp(-\Delta\mathrm{BIC} _ {j}/2) \ge 1$, guaranteeing $w \in 𝒮$ with $w _ {m} \gt 0$ and $w _ {m} \le \exp(-\Delta\mathrm{BIC} _ {m}/2) \le e^{-5} \approx 0.006738 \lt 0.01$ whenever $\Delta\mathrm{BIC} _ {m} \ge 10$ (cf. Hoeting et al. (1999); Claeskens and Hjort (2008, Section 7.1)). Under the regularity conditions of `Theorem 28.8`, for any $ℳ _ {1} \in \overline{ℳ}^{0}$ and any $ℳ _ {m} \notin \overline{ℳ}^{0}$, $\mathrm{BIC} _ {m} - \mathrm{BIC} _ {1} \xrightarrow{p} +\infty$, whence $w _ {m} \le \exp(-(\mathrm{BIC} _ {m} - \mathrm{BIC} _ {1})/2) \xrightarrow{p} 0$ and $\sum _ {ℳ _ {j} \in \overline{ℳ}^{0}}w _ {j} \xrightarrow{p} 1$. However, the text's closing claim in Section 28.27—that for two non-nested models with $K _ {1} = K _ {2}$ and equal KLIC, SBIC and SAIC asymptotically form interior weighted averages rather than selecting one—requires a critical Vuong (1989, Theorem 5.1) qualification: if the two pseudo-true densities are *distinct* ($P _ {0}[f _ {1}(Y _ {1}, \theta _ {1,\ast}) \ne f _ {2}(Y _ {1}, \theta _ {2,\ast})] \gt 0$, so $\omega _ {\ast}^{2} := \mathop{\mathrm{var}}\nolimits _ {0}[\log\frac{f _ {1}(Y _ {1}, \theta _ {1,\ast})}{f _ {2}(Y _ {1}, \theta _ {2,\ast})}] \gt 0$), then $\mathrm{BIC} _ {1} - \mathrm{BIC} _ {2} = \mathrm{AIC} _ {1} - \mathrm{AIC} _ {2} = -2\sqrt{n}\omega _ {\ast}Z _ {n} + O _ {p}(1)$ with $Z _ {n} \xrightarrow{d} \mathrm{N}(0, 1)$, so $\vert\mathrm{BIC} _ {1} - \mathrm{BIC} _ {2}\vert \xrightarrow{p} \infty$ and $w _ {1} = (1 + \exp(\frac{1}{2}(\mathrm{BIC} _ {1} - \mathrm{BIC} _ {2})))^{-1} \xrightarrow{d} \mathop{\mathrm{Bernoulli}}\nolimits(1/2)$ concentrates at the ${\lbrace0, 1\rbrace}$ corners in each sample! Non-degenerate interior asymptotic weights $w _ {1} \in (0, 1)$ arise only when $f _ {1}(\cdot, \theta _ {1,\ast}) = f _ {2}(\cdot, \theta _ {2,\ast})$ $P _ {0}$-a.e. ($\omega _ {\ast}^{2} = 0$, e.g. overlapping models) or under local $O(n^{-1/2})$ KLIC differences.

**Note.** Defines model-specific $\mathrm{BIC} _ m$, posterior-motivated BIC weights $w _ m=\exp(-\mathrm{BIC} _ m/2)/\sum _ {j=1}^M\exp(-\mathrm{BIC} _ j/2)$, the Smoothed BIC (SBIC) estimator $\widehat{\theta} _ {\text{sbic}}$, and the algebraically identical overflow-safe implementation via $\Delta\mathrm{BIC} _ m=\mathrm{BIC} _ m-\min _ j\mathrm{BIC} _ j$. Section 28.27 Smoothed BIC and AIC. Source passage: Ch_28/Ch_28.md, lines 1290-1304, 1310-1330; manuscript p. 907-908.

**Note (references).** (1) Claeskens, Gerda and Nils Lid Hjort (2008): *Model Selection and Model Averaging*, Cambridge University Press. · [DOI 10.1017/CBO9780511790485](https://doi.org/10.1017/CBO9780511790485) (2) Hoeting, Jennifer A., David Madigan, Adrian E. Raftery, and Chris T. Volinsky (1999): “Bayesian model averaging: A tutorial,” *Statistical Science*, 14, 382-417. · [DOI 10.1214/ss/1009212519](https://doi.org/10.1214/ss/1009212519) (3) Vuong, Quang H. (1989): “Likelihood ratio tests for model selection and non-nested hypotheses,” *Econometrica*, 57, 307-333. · [DOI 10.2307/1912557](https://doi.org/10.2307/1912557)
