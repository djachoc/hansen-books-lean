[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition (10.7 likelihood Hessian)

**Depends on:** Definition 10.5

**Statement.**
The **likelihood Hessian** is the negative second derivative of the likelihood function (when it exists). When $\theta$ is a vector the Hessian is a matrix of second partial derivatives

$$
    ℋ _ {n}(\theta)=-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}(\theta)=-\sum _ {i=1}^{n} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \log f\left(X _ {i} \mid \theta\right) .
$$

**Note (printed slip).** The prose defines the likelihood Hessian as 'the negative second derivative of the likelihood function'; as the display shows, read 'the negative second derivative of the log-likelihood function'.

**Note (addendum).** Mathematical completion: Requires $\theta \in \mathop{\mathrm{int}}\nolimits(\Theta)$, $f(X _ {i} \mid \theta) \gt 0$ for all $i = 1, \dots, n$, and twice differentiability of $\theta \mapsto f(X _ {i} \mid \theta)$ at $\theta$, producing the $m \times m$ matrix $[ℋ _ {n}(\theta)] _ {jk} = -\frac{\partial^{2}}{\partial \theta _ {j}\partial \theta _ {k}}\ell _ {n}(\theta)$. When $\theta \mapsto f(X _ {i} \mid \theta)$ is $C^{2}$ in a neighborhood of $\theta$, Schwarz's theorem ensures $ℋ _ {n}(\theta)$ is symmetric, and at any interior maximizer $\widehat{\theta} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ the second-order necessary condition implies $ℋ _ {n}(\widehat{\theta}) \ge 0$ (positive semidefinite: for every $v \in ℝ^{m}$, $0 \ge \left.\frac{d^{2}}{dt^{2}}\ell _ {n}(\widehat{\theta} + tv)\right\vert _ {t=0} = -v'ℋ _ {n}(\widehat{\theta})v$).

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 445-449; manuscript p. 203.
