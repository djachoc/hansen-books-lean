[Econometrics: records](../README.md) / [`examples_ch29`](README.md)

### Example (29.16 Buhlmann and Yu bagged selection estimator)

**Depends on:** Definition (29.16 bagging estimator), Theorem 28.17

**Statement.**
To understand the bagging process we use an example from Bühlmann and Yu (2002). As in Section 28.16 suppose that $\widehat{\theta} \sim \mathrm{N}(\theta, 1)$ and consider a selection estimator based on a 5\% test, $\widehat{\theta} _ {\text {pms }}=\widehat{\theta} \mathbb{1}\left\lbrace\widehat{\theta}^{2} \geq c\right\rbrace=h(\widehat{\theta})$ where $c=3.84$ and $h(t)=t \mathbb{1}\left\lbrace t^{2} \geq c\right\rbrace$. Applying Theorem 28.17, equation (28.38), we can calculate that $𝔼\left[\widehat{\theta} _ {\mathrm{pms}}\right]=g(\theta)$ where $g(t)=t\left(1-F _ {3}\left(c, t^{2}\right)\right)$ and $F _ {r}(x, \lambda)$ is the non-central chi-square distribution function ${ }^{3}$. This representation is not intuitive so it is better to visualize its graph. The functions $h(t)$ and $g(t)$ are plotted in Figure 29.5(a). The selection function $h(t)$ is identical to the plot in Figure 29.4(a). The function $g(t)$ is a smoothed version of $h(t)$, everywhere continuous and differentiable.

Suppose that the bagging estimator is constructed using the parametric bootstrap $\widehat{\theta}^{\ast} \sim \mathrm{\nobreakspace N}(\widehat{\theta}, 1)$. The bootstrap selection estimator is $\widehat{\theta} _ {\text {pms }}^{\ast}=h\left(\widehat{\theta}^{\ast}\right)$. It follows that the bagging estimator is $\widehat{\theta} _ {\text {bag }}=𝔼^{\ast}\left[\widehat{\theta} _ {\text {pms }}^{\ast}\right]=$ $𝔼^{\ast}\left[h\left(\widehat{\theta}^{\ast}\right)\right]=g(\widehat{\theta})$. Thus while the selection estimator $\widehat{\theta} _ {\mathrm{pms}}=h(\widehat{\theta})$ is the hard threshold transformation $h(t)$ applied to $\widehat{\theta}$, the bagging estimator $\widehat{\theta} _ {\text {bag }}=g(\widehat{\theta})$ is the smoothed transformation $g(t)$ applied to $\widehat{\theta}$. Thus Figure 29.5(a) displays how $\widehat{\theta} _ {\text {pms }}$ and $\widehat{\theta} _ {\text {bag }}$ are transformations of $\widehat{\theta}$, with the bagging estimator a smooth transformation rather than a hard threshold transformation.

*[Figure 29.5: image not reproduced; see manuscript p. 941.]*
Figure 29.5: Bagging and Selection

Bühlmann and Yu (2002) argue that smooth transformations generally have lower variances than hard threshold transformations, and thus argue that $\widehat{\theta} _ {\text {bag }}$ will generally have lower variance than $\widehat{\theta} _ {\text {pms }}$. This is difficult to demonstrate as a general principle but seems satisfied in specific examples. For our example we display ${ }^{4}$ in Figure 29.5(b) the MSE of the selection estimator $\widehat{\theta} _ {\text {pms }}$ and its bagged verion $\widehat{\theta} _ {\text {bag }}$ as functions of $\theta$. As we learned in Section 28.16, the MSE of the selection estimator $\widehat{\theta} _ {\mathrm{pms}}$ is a humpshaped function of $\theta$. In Figure 29.5(b) we can see that the MSE of the bagged estimator is considerably reduced relative to the selection estimator for most values of $\theta$. The reduction in MSE is greatest in the region where the MSE of $\widehat{\theta} _ {\mathrm{pms}}$ is greatest. Bühlmann and Yu (2002) also calculate that most of this MSE reduction is due to a reduction in the variance of the bagged estimator.

**Referenced equations:**

$$
    \begin{aligned}
    𝔼\left[X h\left(X^{\prime} X\right)\right] & =\theta 𝔼\left[h\left(Q _ {K+2}\right)\right]  \qquad (28.38)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: In applying `Theorem 28.17` eq. (28.38) ($𝔼[X\tilde{h}(X^{\prime}X)] = \theta 𝔼[\tilde{h}(Q _ {K+2})]$) to $\widehat{\theta} \sim \mathrm{N}(\theta, 1)$, set $K = 1$ and $\tilde{h}(u) := \mathbb{1}\lbrace u \ge c\rbrace$ (distinguishing $\tilde{h}(u)$ on $[0, \infty)$ from $h(t) = t\mathbb{1}\lbrace t^{2} \ge c\rbrace = t\tilde{h}(t^{2})$ on $ℝ$); since $Q _ {3} \sim \chi _ {3}^{2}(\theta^{2})$ is absolutely continuous ($ℙ[Q _ {3} = c] = 0$), $𝔼[\widehat{\theta} _ {\mathrm{pms}}] = \theta 𝔼[\mathbb{1}\lbrace Q _ {3} \ge c\rbrace] = \theta(1 - F _ {3}(c, \theta^{2})) = g(\theta)$. Equivalently, direct Gaussian integration of $Z \sim \mathrm{N}(t, 1)$ ($c \gt 0$) using $(z - t)\phi(z - t) = -\phi^{\prime}(z - t)$ yields the explicit $C^{\infty}$ closed form cited in Footnote 3 (Bühlmann and Yu (2002, Proposition 2.2)): $g(t) = \int _ {\vert z\vert \ge \sqrt{c}} z\phi(z - t)\thinspace dz = t\bigl[\Phi(t - \sqrt{c}) + \Phi(-t - \sqrt{c})\bigr] + \phi(t - \sqrt{c}) - \phi(t + \sqrt{c})$, whose derivative $g^{\prime}(t) = \Phi(t - \sqrt{c}) + \Phi(-t - \sqrt{c}) + \sqrt{c}\bigl[\phi(t - \sqrt{c}) + \phi(t + \sqrt{c})\bigr] \gt 0$ is smooth and bounded on $ℝ$ and satisfies $\vert g(t) - t\vert \to 0$ super-exponentially as $\vert t\vert \to \infty$. Conditioning on $\widehat{\theta}$ under $\widehat{\theta}^{\ast} \mid \widehat{\theta} \sim \mathrm{N}(\widehat{\theta}, 1)$ immediately gives $\widehat{\theta} _ {\mathrm{bag}} = 𝔼^{\ast}[h(\widehat{\theta}^{\ast})] = g(\widehat{\theta})$.

**Note.** Section 29.16 Bagging. Source passage: Ch_29/Ch_29.md, lines 628-635; manuscript p. 940-941.

**Note (references).** (1) Bühlmann, Peter and Bin Yu (2002): “Analyzing bagging,” *The Annals of Statistics*, 30, 927-961 . · [DOI 10.1214/aos/1031689014](https://doi.org/10.1214/aos/1031689014)
