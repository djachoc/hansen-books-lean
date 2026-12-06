[Econometrics: records](../README.md) / [`examples_ch25`](README.md)

### Example (25.3 comparing linear and series models for marriage)

**Depends on:** Example (25.2 marriage probability given age), Example (25.3 linear probability model for marriage), Definition (25.3 probit model), Definition (25.3 linear series model), Definition (25.3 index series model)

**Statement.**
To illustrate the approximating capabilities of the models view Figure 25.1(b) which plots four estimated response probability functions: (1) Linear; (2) Probit; (3) Linear Series; (4) Probit Series. The first
two models are specified as linear in age. The two series models use a quadratic spline in age with kinks at 40 and 60.

As discussed earlier, in this application the linear probability model is a particularly poor fit. It overpredicts the probability for men under 30 and over 50, under-predicts the others, and violates the [0, 1] boundary. The simple probit model is also quite poor. It produces an estimated response probability function which is similar to the linear probability model for ages up to 60. Its advantage is that for ages over 60 it does not violate the [0, 1] boundary. In contrast, the two series models produce excellent fitted response probability functions. The two estimates are nearly identical for ages above 25. The main difference between the estimated functions is that the probit series model provides a globally excellent fit, while the linear series model fails for ages less than 25, severely violating the [0,1] boundary. The linear series model estimates that a 19-year-old is married with negative probability: -27\%!

To summarize, a probit series model has several excellent features. It is simple, based on a popular link function, globally approximates any continuous response probability function, and respects the [0,1] boundary. A linear series model is also a reasonable candidate, but has the disadvantage of not necessarily respecting the [0,1] boundary.

**Note (addendum).** Mathematical completion: A quadratic spline in age $a$ with knots ("kinks" in the second derivative) at ${40}$ and ${60}$ is represented by the $K = 5$ truncated-power basis $x _ {K}(a) = (1, a, a^{2}, (a - 40) _ {+}^{2}, (a - 60) _ {+}^{2})^{\prime}$ where $(u) _ {+} := \max(u, 0)$, spanning $C^{1}(ℝ)$ piecewise-quadratic functions with continuous first derivatives at $a = 40, 60$. Fitting $\Phi(x _ {K}(a)^{\prime}\beta _ {K})$ by probit MLE maps every real index value smoothly into $(0, 1)$, whereas fitting $x _ {K}(a)^{\prime}\beta _ {K}$ by least squares applies quadratic loss across dense interior ages and extrapolates steeply below age ${25}$ ($\widehat{P}(19) \approx -0.27 \lt 0$).

**Note.** Section 25.3 Models for the Response Probability. Source passage: Ch_25/Ch_25.md, lines 94-99; manuscript p. 813-814.
