[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.27 AIC weights and Smoothed AIC estimator)

**Depends on:** Definition (28.2 likelihood BIC and AIC), Definition 28.4, Definition (28.26 model averaging estimator and equal weighting)

**Statement.**
Burnham and Anderson (1998) follow a suggestion they credit to Akaike that if we make the same transformation to the AIC as to the BIC to obtain the smoothed BIC weights we obtain frequentist approximate probabilities for the models. Specifically they propose the **AIC weights**

$$
    w _ {m}=\frac{\exp \left(-\mathrm{AIC} _ {m} / 2\right)}{\sum _ {j=1}^{M} \exp \left(-\mathrm{AIC} _ {j} / 2\right)} .
$$

Computationally the AIC weights should be computed using AIC differences. Define

$$
    \begin{aligned}
    \mathrm{AIC}^{\ast} & =\min _ {1 \leq m \leq M} \mathrm{AIC} _ {m} \cr
    \Delta \mathrm{AIC} _ {m} & =\mathrm{AIC} _ {m}-\mathrm{AIC}^{\ast} .
    \end{aligned}
$$

The AIC weights algebraically equal

$$
    w _ {m}=\frac{\exp \left(-\Delta \mathrm{AIC} _ {m} \mathrm{AIC} _ {m} / 2\right)}{\sum _ {j=1}^{M} \exp \left(-\Delta \mathrm{AIC} _ {j} / 2\right)} .
$$

The **Smoothed AIC (SAIC)** estimator is

$$
    \widehat{\theta} _ {\text {saic }}=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} .
$$

**Referenced equations:**

$$
    \mathrm{AIC}=-2 \ell _ {n}(\widehat{\theta})+2 K . \qquad (28.7)
$$

$$
    \widehat{\theta}(w)=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} . \qquad (28.29)
$$

**Note (printed slip).** In the AIC-difference weight formula, the numerator prints $\exp(-\Delta\mathrm{AIC} _ m\mathrm{AIC} _ m/2)$ with $\mathrm{AIC} _ m$ duplicated; read $\exp(-\Delta\mathrm{AIC} _ m/2)$.

**Note (addendum).** Mathematical completion: With the numerator typo corrected to $\exp(-\Delta\mathrm{AIC} _ {m}/2)$, $\Delta\mathrm{AIC} _ {m} \ge 0$ again guarantees $\sum _ {j=1}^{M}\exp(-\Delta\mathrm{AIC} _ {j}/2) \ge 1$ and $w _ {m} \le e^{-5} \approx 0.006738 \lt 0.01$ whenever $\Delta\mathrm{AIC} _ {m} \ge 10$ (Buckland, Burnham, and Augustin (1997); Hjort and Claeskens (2003, Section 4)). Under the regularity conditions of `Theorem 28.6` and `Theorem 28.7`, for every false model $ℳ _ {m} \notin \overline{ℳ}^{\ast}$ and $ℳ _ {1} \in \overline{ℳ}^{\ast}$, $\mathrm{AIC} _ {m} - \mathrm{AIC} _ {1} \asymp n \xrightarrow{p} +\infty$ implies $w _ {m} \xrightarrow{p} 0$, whereas for nested true models $ℳ _ {1} \subsetneq ℳ _ {j} \in \overline{ℳ}^{\ast}$, $\mathrm{AIC} _ {j} - \mathrm{AIC} _ {1} = 2(K _ {j} - K _ {1}) - \mathrm{LR} _ {j,1} \xrightarrow{d} 2(K _ {j} - K _ {1}) - \chi _ {K _ {j} - K _ {1}}^{2}$ stays $O _ {p}(1)$, so SAIC weights converge jointly in distribution to strictly positive random weights supported on $(0, 1)$ across $\overline{ℳ}^{\ast}$.

**Note.** Defines Burnham-Anderson AIC weights $w _ m=\exp(-\mathrm{AIC} _ m/2)/\sum _ {j=1}^M\exp(-\mathrm{AIC} _ j/2)$, their $\Delta\mathrm{AIC} _ m$ form, and the Smoothed AIC (SAIC) estimator $\widehat{\theta} _ {\text{saic}}$. Section 28.27 Smoothed BIC and AIC. Source passage: Ch_28/Ch_28.md, lines 1336-1340, 1346-1359, 1363-1367; manuscript p. 908.

**Note (references).** (1) Buckland, Steven T., Kenneth P. Burnham, and Nicole H. Augustin (1997): “Model selection: An integral part of inference,” *Biometrics*, 53, 603-618. · [DOI 10.2307/2533961](https://doi.org/10.2307/2533961) (2) Burnham, Kenneth P. and David R. Anderson (1998): *Model Selection and MultiModel Inference: A Practical Information-Theoretic Approach*, Second Edition, Springer. · [1998 edition DOI 10.1007/978-1-4757-2917-7](https://doi.org/10.1007/978-1-4757-2917-7) · [2002 second-edition ISBN 978-0-387-95364-9](https://link.springer.com/book/10.1007/b97636) (3) Hjort, Nils Lid and Gerda Claeskens (2003): “Frequentist model average estimators,” *Journal of the American Statistical Association*, 98, 879-899. · [DOI 10.1198/016214503000000828](https://doi.org/10.1198/016214503000000828)
