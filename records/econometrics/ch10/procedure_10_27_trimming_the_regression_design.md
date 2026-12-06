[Econometrics: records](../README.md) / [`ch10`](README.md)

### Procedure (10.27 trimming the regression design)

**Depends on:** Definition (10.27 pairs bootstrap)

**Statement.**
The standard approach to circumvent this problem is to compute $\widehat{\beta}^{\ast}$ only if $𝑿^{\ast \prime} 𝑿^{\ast}$ is non-singular as defined by a conventional numerical tolerance and treat it as missing otherwise. A better solution is to define a tolerance which bounds $𝑿^{\ast \prime} 𝑿^{\ast}$ away from non-singularity. Define the ratio of the smallest eigenvalue of the bootstrap design matrix to that of the data design matrix

$$
    \lambda^{\ast}=\frac{\lambda _ {\min }\left(𝑿^{\ast \prime} 𝑿^{\ast}\right)}{\lambda _ {\min }\left(𝑿^{\prime} 𝑿\right)} .
$$

If, in a given bootstrap replication, $\lambda^{\ast}\lt\tau$ is smaller than a given tolerance (Shao and Tu (1995, p. 291) recommend $\tau=1 / 2$ ) then the estimator can be treated as missing, or we can define the trimming rule

$$
    \widehat{\beta}^{\ast}=\left\lbrace\begin{array}{cc}
    \widehat{\beta}^{\ast} & \text { if } \lambda^{\ast} \geq \tau \cr
    \widehat{\beta} & \text { if } \lambda^{\ast}\lt\tau .
    \end{array}\right. \qquad (10.34)
$$

This ensures that the bootstrap estimator $\widehat{\beta}^{\ast}$ will be well behaved.

**Note (printed slip).** The text prints “a tolerance which bounds $𝑿^{\ast \prime} 𝑿^{\ast}$ away from non-singularity”. Read “away from singularity”: the rule keeps the bootstrap estimate only when $\lambda^{\ast} \geq \tau$, that is when the smallest eigenvalue of $𝑿^{\ast \prime} 𝑿^{\ast}$ is not too small.

**Note (addendum).** Mathematical completion: Fix any tolerance $\tau \in (0, 1)$ (such as $\tau = 1/2$). Under `Assumption 7.1` ($𝑸 _ {XX} = 𝔼[XX'] \gt 0$), `Theorem 7.1` gives $\lambda _ {\min}(n^{-1}𝑿'𝑿) \xrightarrow{p} \lambda _ {\min}(𝑸 _ {XX}) \gt 0$ and `Theorem 10.2` gives $n^{-1}𝑿^{\ast\prime}𝑿^\ast - n^{-1}𝑿'𝑿 \xrightarrow{p^\ast} 0$; by Weyl's eigenvalue perturbation inequality $\vert\lambda _ {\min}(𝑨) - \lambda _ {\min}(𝑩)\vert \le \Vert 𝑨 - 𝑩\Vert _ 2$ (Horn and Johnson (2012, Corollary 4.3.15)), $\lambda^\ast = \frac{\lambda _ {\min}(n^{-1}𝑿^{\ast\prime}𝑿^\ast)}{\lambda _ {\min}(n^{-1}𝑿'𝑿)} \xrightarrow{p^\ast} 1 \gt \tau$, so $ℙ^\ast(\lambda^\ast \lt \tau) \xrightarrow{p} 0$ and the trimmed estimator $\widehat{\beta} _ {\mathrm{trim}}^\ast$ in (10.34) satisfies $\sqrt{n}(\widehat{\beta} _ {\mathrm{trim}}^\ast - \widehat{\beta}^\ast) = -\sqrt{n}(\widehat{\beta}^\ast - \widehat{\beta})\mathbb{1}\lbrace\lambda^\ast \lt \tau\rbrace \xrightarrow{p^\ast} 0$ (leaving the first-order asymptotic distribution unchanged), while on $\lbrace\lambda^\ast \ge \tau\rbrace$ we have the deterministic spectral bound $\Vert(n^{-1}𝑿^{\ast\prime}𝑿^\ast)^{-1}\Vert _ 2 \le [\tau \lambda _ {\min}(n^{-1}𝑿'𝑿)]^{-1}$, which bounds $\Vert\widehat{\beta} _ {\mathrm{trim}}^\ast - \widehat{\beta}\Vert _ 2 \le [\tau \lambda _ {\min}(n^{-1}𝑿'𝑿)]^{-1} \Vert n^{-1}\sum _ {i=1}^n X _ i^\ast e _ i^\ast\Vert _ 2$ everywhere on $\Omega \times \Omega^\ast$ (Shao and Tu (1995, p. 291)).

**Note.** Section 10.27 Bootstrap Regression. Source passage: Ch_10/Ch_10.md, lines 1442-1457; manuscript p. 293-294.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Shao, Jun and Dongsheng Tu (1995): *The Jackknife and Bootstrap*, Springer. · [DOI 10.1007/978-1-4612-0795-5](https://doi.org/10.1007/978-1-4612-0795-5)
