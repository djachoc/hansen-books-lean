[Econometrics: records](../README.md) / [`exercises_ch27`](README.md)

### Exercise 27.8

**Depends on:** Definition (27.3 inverse Mills ratio), Definition (27.10 Heckman sample selection model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.8 Show (27.7).

**Referenced equations:**

$$
    𝔼[Y \mid X, Z, S=1]=X^{\prime} \beta+\sigma _ {21} \lambda\left(Z^{\prime} \gamma\right) \qquad (27.7)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Inheriting `Definition (27.10 Heckman sample selection model)`, assume that the bivariate normal error specification holds conditionally on $(X, Z)$, namely

$$
    (e, u)' \mid (X, Z) \sim \mathrm{N}\bigl(0, \begin{pmatrix} \sigma^{2} & \sigma _ {21} \cr \sigma _ {21} & 1 \end{pmatrix}\bigr)
$$

(equivalently $(e, u) \perp (X, Z){}$), with $\sigma^{2} \ge \sigma _ {21}^{2}$.

**Note.** Asks for a proof of equation (27.7) in Result (27.10 selected sample CEF in Heckman model). Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 641-641; manuscript p. 868.
