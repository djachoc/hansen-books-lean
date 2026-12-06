[Econometrics: records](../README.md) / [`examples_ch28`](README.md)

### Example (Section 28.31 Empirical Illustration)

**Depends on:** Example (Section 28.18 Empirical Illustration), Definition (28.27 BIC weights and Smoothed BIC estimator), Definition (28.27 AIC weights and Smoothed AIC estimator), Definition (28.28 Mallows model averaging estimator), Definition (28.29 Jackknife Model Averaging estimator)

**Statement.**
We illustrate the model averaging methods with the empirical application from Section 28.18, which reported wage regression estimates for the CPS sub-sample of Asian women focusing on the return to experience between 0 and 30 years.

Table 28.2 reports the model averaging weights obtained using the methods of SBIC, SAIC, Mallows model averaging (MMA), and jackknife model averaging (JMA). Also reported in the final column is the weighted average estimate of the return to experience as a percentage.

The results show that the methods put weight on somewhat different models. The SBIC puts nearly all weight on model 2. The SAIC puts nearly 1/2 of the weight on model 6 with most of the remainder
split between models 5 and 9. MMA puts nearly 1/2 of the weight on model 9, 30\% on 5, and 9\% on model 1. JMA is similar to MMA but more emphasis on parsimony, with 1/2 of the weight on model 5, 17\% on model 9, 17\% on model 1, and 8\% on model 3. One of the interesting things about the MMA/JMA methods is that they can split weight between quite different models, e.g. models 1 and 9.

The averaging estimators from the non-BIC methods are similar to one another but SBIC produces a much smaller estimate than the other methods.

Table 28.2: Model Averaging Weights and Estimates of Return to Experience among Asian Women
| &nbsp; | Model 1 | Model 2 | Model 3 | Model 4 | Model 5 | Model 6 | Model 7 | Model 8 | Model 9 | Return |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| SBIC | .02 | .96 | .00 | .00 | .04 | .00 | .00 | .00 | .00 | 22\% |
| SAIC | .00 | .02 | .10 | .00 | .15 | .44 | .00 | .06 | .22 | 38\% |
| MMA | .09 | .02 | .02 | .00 | .30 | .00 | .00 | .00 | .57 | 39\% |
| JMA | .17 | .00 | .08 | .00 | .57 | .01 | .00 | .00 | .17 | 34\% |

**Referenced equations:**

$$
    \widehat{\theta}(w)=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} . \qquad (28.29)
$$

$$
    \widehat{w} _ {\mathrm{mma}}=\underset{w \in 𝒮}{\mathop{\mathrm{argmin}}\nolimits} C(w) . \qquad (28.30)
$$

$$
    \widehat{w} _ {\text {jma }}=\underset{w \in 𝒮}{\mathop{\mathrm{argmin}}\nolimits} \mathrm{CV}(w) . \qquad (28.31)
$$

**Note (addendum).** Mathematical completion: Checking the numerical entries of Table 28.2 against Table 28.1: (1) In the `SBIC` row, the printed weights sum to $.02 + .96 + .04 = 1.02$ rather than ${1.00}$, and Model 1's printed ${.02}$ is a typographical slip relative to Table 28.1's $\mathrm{BIC} _ {1} = 956$ versus $\mathrm{BIC} _ {2} = 907$ ($\Delta\mathrm{BIC} _ {1} = 49 \implies w _ {1} \le e^{-24.5} \approx 2.3 \times 10^{-11} \approx .00$, whereas $\Delta\mathrm{BIC} _ {5} = 913 - 907 = 6$ gives $e^{-3}/(1 + e^{-3}) \approx 0.047 \approx .04$ and $w _ {2} \approx 0.953 \approx .96$; `SAIC` weights sum to ${0.99}$ from two-decimal rounding). (2) Applying (28.29) to the nine return estimates $(13, 22, 20, 29, 40, 37, 33, 47, 45){\char"25}$ reproduces the final `Return` column ($\approx 22{\char"25}, 38{\char"25}, 39{\char"25}, 34{\char"25}$), and illustrates theoretically why `JMA` shifts substantial weight away from the 17-parameter 6th-order polynomial Model 9 (${.17}$ vs `MMA`'s ${.57}$) toward quartic Model 5 (${.57}$): high-degree experience powers generate high-leverage tail observations $h _ {9,i i}$ where heteroskedastic log-wage errors are penalized by $(1 - h _ {9,ii})^{-2}\widehat{e} _ {9,i}^{2}$ in `JMA` rather than homoskedastic $2\widetilde{\sigma}^{2}K _ {9}$ in `MMA`.

**Note.** Applies SBIC, SAIC, MMA, and JMA across the nine CPS Asian women log-wage models from Section 28.18 and compares model weights and 30-year return-to-experience estimates (Table 28.2). Section 28.31 Empirical Illustration. Source passage: Ch_28/Ch_28.md, lines 1535-1550; manuscript p. 913.
