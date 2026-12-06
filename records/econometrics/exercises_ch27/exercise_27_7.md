[Econometrics: records](../README.md) / [`exercises_ch27`](README.md)

### Exercise 27.7

**Depends on:** Definition (27.3 inverse Mills ratio)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.7 Take the model

$$
    \begin{aligned}
    S & =\mathbb{1}\left\lbrace X^{\prime} \gamma+u\gt0\right\rbrace \cr
    Y & =\left\lbrace\begin{array}{cc}
    X^{\prime} \beta+e & \text { if } S=1 \cr
    \text { missing } & \text { if } S=0
    \end{array}\right. \cr
    \binom{e}{u} & \sim \mathrm{\nobreakspace N}\left(0,\left(\begin{array}{cc}
    \sigma^{2} & \sigma _ {21} \cr
    \sigma _ {21} & 1
    \end{array}\right)\right)
    \end{aligned}
$$

Show $𝔼[Y \mid X, S=1]=X^{\prime} \beta+\sigma _ {21} \lambda\left(X^{\prime} \gamma\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): The displayed bivariate normal error distribution must hold conditionally on $X$,

$$
    (e, u)' \mid X \sim \mathrm{N}\bigl(0, \begin{pmatrix} \sigma^{2} & \sigma _ {21} \cr \sigma _ {21} & 1 \end{pmatrix}\bigr)
$$

(i.e., $(e, u)$ independent of $X$, omitted in the display), together with the covariance positive-semidefiniteness constraint $\sigma^{2} \ge \sigma _ {21}^{2}$.

**Note.** Establishes the normal-selection conditional expectation cited in Result (27.9 sample selection CEF under normal selection error). Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 623-639; manuscript p. 868.
