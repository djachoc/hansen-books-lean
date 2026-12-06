[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.22 asymptotic local power)

**Depends on:** Definition (9.22 local alternatives), Definition (9.5 Type II error and power)

**Statement.**
Consider a t-test of $ℍ _ {0}$ against the one-sided alternative $ℍ _ {1}: \theta\gt\theta _ {0}$ which rejects $ℍ _ {0}$ for $T\gt c$ where $\Phi(c)=1-\alpha$. The **asymptotic local power** of this test is the limit (as the sample size diverges) of the rejection probability under the local alternative (9.17)

$$
    \begin{aligned}
    \lim _ {n \rightarrow \infty} ℙ\left[\text { Reject } ℍ _ {0}\right] & =\lim _ {n \rightarrow \infty} ℙ[T\gt c] \cr
    & =ℙ[Z+\delta\gt c] \cr
    & =1-\Phi(c-\delta) \cr
    & =\Phi(\delta-c) \cr
    & \stackrel{\text { def }}{=} \pi(\delta) .
    \end{aligned}
$$

We call $\pi(\delta)$ the **asymptotic local power function**.

**Referenced equations:**

$$
    \theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h \qquad (9.17)
$$

**Note (addendum).** Mathematical completion: Along the triangular array $\lbrace ℙ _ {n}\rbrace$ of `Theorem 9.10`, $\pi(\delta) = \lim _ {n \to \infty} ℙ _ {n}[T(\theta _ {0}) \gt c] = \Phi(\delta - c)$ ($c = \Phi^{-1}(1 - \alpha)$, $\alpha \in (0, 1){}$) satisfies $\pi(0) = \alpha$, $\pi^{\prime}(\delta) = \phi(\delta - c) \gt 0$ for all $\delta \in ℝ$, $\lim _ {\delta \to -\infty}\pi(\delta) = 0$, and $\lim _ {\delta \to +\infty}\pi(\delta) = 1$; thus the one-sided asymptotic $t$-test is **asymptotically unbiased** ($\pi(\delta) \gt \alpha$ for all ${\delta \gt 0}$ and $\pi(\delta) \le \alpha$ for all ${\delta \le 0}$; van der Vaart (1998, Chapter 14)).

**Note.** The derivation of (9.18) identifies Z as standard normal and δ as the localizing parameter h divided by the asymptotic standard deviation. Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 965-977; manuscript p. 247.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
