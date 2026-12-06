[Econometrics: records](../README.md) / [`examples_ch25`](README.md)

### Example (25.3 linear probability model for marriage)

**Depends on:** Example (25.2 marriage probability given age), Definition (25.3 linear probability model)

**Statement.**
To illustrate, in Figure 25.1(b) we plot with the dash-dotted line the linear probability model fit to the observations in the sample described in the previous section. The fitted values are a poor approximation to the response probabilities. They also violate the [0,1] boundary for men above the age of 67. According to the model an 80-year-old is married with probability 113\%!

**Note (addendum).** Mathematical completion: Numerically, an affine fit $\widehat{P}(a) = \widehat{\beta} _ {0} + \widehat{\beta} _ {1}a$ that crosses $\widehat{P}(67) \approx 1.00$ and reaches $\widehat{P}(80) \approx 1.13$ has slope $\widehat{\beta} _ {1} \approx (1.13 - 1.00)/(80 - 67) = 0.010$ per year and intercept $\widehat{\beta} _ {0} \approx 0.33$ (predicting $\widehat{P}(19) \approx 0.52$ vs near $0{\char"25}$ empirically), illustrating both boundary violation $\widehat{P}(a) \gt 1$ for $a \gt (1 - \widehat{\beta} _ {0})/\widehat{\beta} _ {1} \approx 67$ and severe misspecification bias in the slope ($1.0{\char"25}$ vs $4.5{\char"25}$ per year on ages ${19}\text{–}{35}$ in Table 25.1); moreover, negative variance weights $\widehat{P}(X _ {i})(1 - \widehat{P}(X _ {i})) \lt 0$ for $\mathit{age} _ {i} \gt 67$ render naive feasible GLS for the linear probability model ill-posed without weight truncation.

**Note.** Section 25.3 Models for the Response Probability. Source passage: Ch_25/Ch_25.md, lines 74-74; manuscript p. 813.
