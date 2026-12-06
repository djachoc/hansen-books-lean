[Econometrics: records](../README.md) / [`examples_ch26`](README.md)

### Example (26.8 Koppelman transportation simple multinomial probit)

**Depends on:** Example (26.4 Koppelman transportation conditional logit), Definition (26.8 simple multinomial probit and MLE), Theorem 26.3

**Statement.**
To illustrate, we estimate a simple conditional multinomial probit model for transportation choice using the same specification as before. The results are reported in the fourth column of Table 26.1. We report average marginal effects in Table 26.2. We see that the estimated AME are very close to those of the conditional logit model.

**Note (addendum).** Mathematical completion: Although Table 26.2 confirms nearly identical average marginal effects between conditional logit and simple conditional multinomial probit, the raw slope estimates in Table 26.1 (`Cost` $-0.018$ vs $-0.022$; `Intime` $-0.011$ vs $-0.015$) reflect the different error-variance normalizations: conditional logit sets $\mathop{\mathrm{var}}\nolimits[\varepsilon _ {j}] = \pi^{2}/6$ ($\mathop{\mathrm{sd}}\nolimits[\varepsilon _ {j}] = \pi/\sqrt{6} \approx 1.283$), whereas simple multinomial probit (`Definition (26.8 simple multinomial probit and MLE)`) sets $\mathop{\mathrm{var}}\nolimits[\varepsilon _ {j}] = 1$ ($\mathop{\mathrm{sd}}\nolimits[\varepsilon _ {j}] = 1$), predicting a logit-to-simple-probit coefficient ratio near $\pi/\sqrt{6} \approx 1.283$ ($-0.022/-0.018 \approx 1.22$, $-0.015/-0.011 \approx 1.36$; note this differs from the binary logit-to-probit factor $\pi/\sqrt{3} \approx 1.814$ in `Result (25.4 scale non-identification and identified parameters)` by $\sqrt{2}$ because binary probit normalizes $\mathop{\mathrm{var}}\nolimits[\varepsilon _ {1} - \varepsilon _ {2}] = 1$ rather than ${2}$).

**Note.** Section 26.8 Simple Multinomial Probit. Source passage: Ch_26/Ch_26.md, lines 435-435; manuscript p. 842.
