[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.15 homoskedastic linear CEF model)

**Depends on:** Definition (2.15 linear CEF model), Definition 2.3

**Statement.**
**Homoskedastic Linear CEF Model**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e^{2} \mid X\right] & =\sigma^{2}
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Requires $𝔼\vert Y\vert \lt \infty$ and $𝔼[e^{2}] \lt \infty$, with both $𝔼[e \mid X] = 0$ and $𝔼[e^{2} \mid X] = \sigma^{2} \in [0, \infty)$ holding $ℙ$-almost surely. Note that $𝔼[Y^{2}] \lt \infty$ follows if and only if $𝔼[(X^{\prime}\beta)^{2}] \lt \infty$ (in which case $𝔼[Y^{2}] = \beta^{\prime}𝔼[XX^{\prime}]\beta + \sigma^{2}$), and even joint conditional mean-and-variance constancy ($𝔼[e \mid X] = 0$, $𝔼[e^{2} \mid X] = \sigma^{2}$) is strictly weaker than $e {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} X$.

**Note.** Section 2.15 Linear CEF. Source passage: Ch_02/Ch_02.md, lines 757-765; manuscript p. 30.
