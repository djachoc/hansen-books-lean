[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Definition (16.4 Bayes estimator and posterior mean)

**Depends on:** Definition (16.3 posterior density)

**Statement.**
Recall that the the maximum likelihood estimator maximizes the likelihood $L(X \mid \theta)$ over $\theta \in \Theta$.
In contrast the standard Bayes estimator is the mean of the posterior density

$$
    \widehat{\theta} _ {\text {Bayes }}=\int _ {\Theta} \theta \pi(\theta \mid X) d \theta=\frac{\int _ {\Theta} \theta L _ {n}(X \mid \theta) \pi(\theta) d \theta}{m(X)} .
$$

This is called the **Bayes estimator** or the **posterior mean**.

**Note (addendum).** Mathematical completion: For $\Theta \subseteq ℝ^{k}$, existence and finiteness of $\widehat{\theta} _ {\mathrm{Bayes}}$ at realization $X = x$ require $0 \lt m(x) \lt \infty$ and finite posterior first moment $\int _ {\Theta} \Vert\theta\Vert\pi(\theta \mid x)\thinspace d\nu _ {\Theta}(\theta) \lt \infty$ (`Theorem 4.23`; equivalently $\int _ {\Theta} \Vert\theta\Vert L _ {n}(x \mid \theta)\pi(\theta)\thinspace d\nu _ {\Theta}(\theta) \lt \infty$). Under a proper prior with finite prior first moment $\int _ {\Theta} \Vert\theta\Vert\pi(\theta)\thinspace d\nu _ {\Theta}(\theta) \lt \infty$, the Fubini-Tonelli theorem (Bass (2024, Theorem 11.3)) gives $\int _ {𝒳^{n}} (\int _ {\Theta} \Vert\theta\Vert L _ {n}(x \mid \theta)\pi(\theta)\thinspace d\nu _ {\Theta}(\theta))\thinspace d\mu^{\otimes n}(x) = \int _ {\Theta} \Vert\theta\Vert\pi(\theta)\thinspace d\nu _ {\Theta}(\theta) \lt \infty$, ensuring $\widehat{\theta} _ {\mathrm{Bayes}}$ exists and is finite $P _ {X}$-almost surely (matching `Theorem 4.26`); without posterior $L^{1}$ integrability (for instance, a Cauchy $t _ {1}$ posterior in `Result (16.6 normal-gamma means)` with $\alpha = 1/2$), $\widehat{\theta} _ {\mathrm{Bayes}}$ is undefined. Terminologically, in statistical decision theory (Lehmann and Casella (1998, Chapter 4); van der Vaart (1998, Section 10.3)) "a Bayes estimator" refers more generally to any minimizer of Bayes risk under a specified loss function, with the posterior mean being specifically the Bayes estimator under quadratic loss (`Result (16.4 optimality under quadratic loss)`).

**Note.** Section 16.4 Bayesian Estimation. Source passage: Ch_16/Ch_16.md, lines 86-93; manuscript p. 318.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
