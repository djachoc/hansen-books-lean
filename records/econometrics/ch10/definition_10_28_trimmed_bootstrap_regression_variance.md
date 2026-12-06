[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.28 trimmed bootstrap regression variance)

**Depends on:** Definition (10.14 trimmed bootstrap variance), Definition (10.27 pairs bootstrap)

**Statement.**
To justify bootstrap standard errors we also need to verify the uniform square integrability of $\widehat{\beta}^{\ast}$ and $\widehat{\theta}^{\ast}$. This is technically challenging because the least squares estimator involves matrix inversion which is not globally continuous. A partial solution is to use the trimmed estimator (10.34). This bounds the moments of $\widehat{\beta}^{\ast}$ by those of $n^{-1} \sum _ {i=1}^{n} X _ {i}^{\ast} e _ {i}^{\ast}$. Since this is a sample mean, Theorem 10.10 applies and $\widehat{𝑽} _ {\beta}^{\ast}$ is bootstrap consistent for $𝑽 _ {\beta}$. However, this does not ensure that $\widehat{𝑽} _ {\theta}^{\ast}$ will be consistent for $\widehat{𝑽} _ {\theta}$ unless the function $r(x)$ satisfies the conditions of Theorem 10.10. For general applications use a trimmed estimator for the bootstrap variance. For some $\tau _ {n}=O\left(e^{n / 8}\right)$ define

$$
    \begin{aligned}
    Z _ {n}^{\ast} & =\sqrt{n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) \cr
    Z^{\ast \ast} & =z^{\ast} \mathbb{1}\left\lbrace\left\Vert Z _ {n}^{\ast}\right\Vert \leq \tau _ {n}\right\rbrace \cr
    Z^{\ast \ast} & =\frac{1}{B} \sum _ {b=1}^{B} Z^{\ast \ast}(b) \cr
    \widehat{𝑽} _ {\theta}^{\text {boot, } \tau} & =\frac{1}{B-1} \sum _ {b=1}^{B}\left(Z^{\ast \ast}(b)-Z^{\ast \ast}\right)\left(Z^{\ast \ast}(b)-Z^{\ast \ast}\right)^{\prime} .
    \end{aligned}
$$

The matrix $\widehat{𝑽} _ {\theta}^{\text {boot }}$ is a trimmed bootstrap estimator of the variance of $Z _ {n}=\sqrt{n}(\widehat{\theta}-\theta)$. The associated bootstrap standard error for $\widehat{\theta}$ (in the scalar case) is $s(\widehat{\theta})=\sqrt{n^{-1} \widehat{𝑽} _ {\theta}^{\text {boot }}}$.

**Referenced equations:**

$$
    \widehat{\beta}^{\ast}=\left\lbrace\begin{array}{cc}
    \widehat{\beta}^{\ast} & \text { if } \lambda^{\ast} \geq \tau \cr
    \widehat{\beta} & \text { if } \lambda^{\ast}\lt\tau .
    \end{array}\right. \qquad (10.34)
$$

**Note (printed slip).** In the display defining the trimmed estimator, the second line prints $Z^{\ast \ast}=z^{\ast} \mathbb{1}\left\lbrace\left\Vert Z _ {n}^{\ast}\right\Vert \leq \tau _ {n}\right\rbrace$: read $Z^{\ast \ast}=Z _ {n}^{\ast} \mathbb{1}\left\lbrace\left\Vert Z _ {n}^{\ast}\right\Vert \leq \tau _ {n}\right\rbrace$. The third line and the terms subtracted in the fourth line use the same symbol $Z^{\ast \ast}$ for the average of the $B$ trimmed draws: read that average with a bar, $\bar{Z}^{\ast \ast}=\frac{1}{B} \sum _ {b=1}^{B} Z^{\ast \ast}(b)$.

**Note (printed slip).** After the display, the trimmed estimator and its standard error are printed as $\widehat{𝑽} _ {\theta}^{\text{boot}}$, without $\tau$. The estimator just defined is $\widehat{𝑽} _ {\theta}^{\text{boot},\tau}$. After Theorem 10.19 the book uses $\widehat{𝑽} _ {\theta}^{\text{boot}}$ for the untrimmed estimator.

**Note (addendum).** Mathematical completion: Notice why design trimming (10.34) alone makes $n\widehat{𝑽} _ {\widehat{\beta} _ {\mathrm{trim}}}^{\mathrm{boot}}$ consistent without trimming $Z _ n^\ast$: on $\lbrace\lambda^\ast \ge \tau\rbrace$, $\sqrt{n}(\widehat{\beta} _ {\mathrm{trim}}^\ast - \widehat{\beta}) = (n^{-1}𝑿^{\ast\prime}𝑿^\ast)^{-1}(n^{-1/2}\sum _ {i=1}^n X _ i^\ast e _ i^\ast)$ satisfies $\Vert\sqrt{n}(\widehat{\beta} _ {\mathrm{trim}}^\ast - \widehat{\beta})\Vert^4 \le [\tau\lambda _ {\min}(n^{-1}𝑿'𝑿)]^{-4} \Vert n^{-1/2}\sum _ {i=1}^n X _ i^\ast e _ i^\ast\Vert^4$ (and vanishes on $\lbrace\lambda^\ast \lt \tau\rbrace$), whose conditional expectation $𝔼^\ast[\Vert\sqrt{n}(\widehat{\beta} _ {\mathrm{trim}}^\ast - \widehat{\beta})\Vert^4] = O _ p(1)$ under `Assumption 7.2` by Rosenthal's inequality as in `Result (10.13 variance consistency for the mean)`! For a nonlinear transformation $\widehat{\theta}^\ast = r(\widehat{\beta}^\ast)$ whose derivatives are not globally bounded (such as a ratio $\beta _ 1/\beta _ 2$), output trimming $Z _ n^{\ast\ast} = Z _ n^\ast \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert \le \tau _ n\rbrace$ with $\tau _ n \to \infty$ and $\tau _ n = O(\exp(c n^{1/2}))$ is additionally required.

**Note.** Section 10.28 Bootstrap Regression Asymptotic Theory. Source passage: Ch_10/Ch_10.md, lines 1516-1527; manuscript p. 295.
