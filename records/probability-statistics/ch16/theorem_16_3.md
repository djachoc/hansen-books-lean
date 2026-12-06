[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.3

**Depends on:** Theorem 16.2, Definition (16.4 Bayes estimator and posterior mean), Definition (16.13 recentered posterior density), Theorem 10.9

**Regime.** i.i.d. parametric model under the Bernstein-von Mises hypotheses. inherited: Theorem 16.2.

**Delivers.** Asymptotic equivalence to the MLE and convergence in distribution of the centered, scaled posterior mean to a normal vector with inverse Fisher information as covariance.

**Statement.**
**Theorem 16.3** Assume the conditions of Theorem 16.2 hold. As $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\theta} _ {\text {Bayes }}-\theta _ {0}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, ℐ _ {\theta}^{-1}\right) .
$$

**Referenced equations:**

$$
    \begin{aligned}
    \ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta\right)-\ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}\right) & =-n^{-1 / 2} \frac{\partial}{\partial \theta} \ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}\right)^{\prime} \zeta+\frac{1}{2 n} \zeta^{\prime} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}\left(\theta^{\ast}\right) \zeta \cr
    & =\frac{1}{2 n} \zeta^{\prime} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}\left(\theta^{\ast}\right) \zeta \cr
    & \xrightarrow[p]{ }-\frac{1}{2} \zeta^{\prime} ℐ _ {\theta} \zeta
    \end{aligned} \qquad (16.4)
$$

**Proof.**
A technical demonstration shows that for any ${\eta\gt0}$ it is possible to find a compact set $C$ symmetric about zero such that the posterior $\pi^{\ast}(\zeta \mid X)$ concentrates in $C$ with probability exceeding $1-\eta$. Consequently it it sufficient to treat the posterior as if it is truncated on this set. For a full proof of this technical detail see Section 10.3 of van der Vaart (1998).

Theorem 16.2 showed that the recentered posterior density converges pointwise to a normal density. We extend this result to uniform convergence over $C$. Since $\frac{1}{n} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}(\theta)$ converges uniformly in probability to its expectation in a neighborhood of $\theta _ {0}$ under the assumptions of Theorem 10.9, the convergence in (16.4) is uniform for $\zeta \in C$. This implies that the remaining convergence statements are uniform as well and we conclude that the recentered posterior density converges uniformly to a normal density $\phi _ {\theta}(\zeta)$.

The difference between the posterior mean and the MLE equals

$$
    \begin{aligned}
    \sqrt{n}\left(\widehat{\theta} _ {\text {Bayes }}-\widehat{\theta} _ {\mathrm{mle}}\right) & =\sqrt{n} \int\left(\theta-\widehat{\theta} _ {\mathrm{mle}}\right) \pi(\theta \mid X) d \theta-\widehat{\theta} _ {\mathrm{mle}} \cr
    & =\int \zeta \pi\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta \mid X\right) d \zeta \cr
    & =\int \zeta \pi^{\ast}(\zeta \mid X) d \zeta \cr
    & =\widehat{m},
    \end{aligned}
$$

the mean of the recentered posterior density. We calculate that

$$
    \begin{aligned}
    \vert\widehat{m}\vert & =\left\vert\int _ {C} \zeta \pi^{\ast}(\zeta \mid X) d \zeta\right\vert \cr
    & =\left\vert\int _ {C} \zeta \phi _ {\theta}(\zeta) d \zeta+\int _ {C} \zeta\left(\pi^{\ast}(\zeta \mid X)-\phi _ {\theta}(\zeta)\right) d \zeta\right\vert \cr
    & =\left\vert\int _ {C} \zeta\left(\pi^{\ast}(\zeta \mid X)-\phi _ {\theta}(\zeta)\right) d \zeta\right\vert \cr
    & \leq \int _ {C}\vert\zeta\vert\left\vert\pi^{\ast}(\zeta \mid X)-\phi _ {\theta}(\zeta)\right\vert d \zeta \cr
    & \leq \int _ {C}\vert\zeta\vert d \zeta \sup _ {\zeta \in C}\left\vert\pi^{\ast}(\zeta \mid X)-\phi _ {\theta}(\zeta)\right\vert \cr
    & =o _ {p}(1).
    \end{aligned}
$$

The third equality uses the fact that the mean of the normal density $\phi _ {\theta}(\zeta)$ is zero and the final $o _ {p}(1)$ holds because the posterior converges uniformly to the normal density and the set $C$ is compact.

We have showed that

$$
    \sqrt{n}\left(\widehat{\theta} _ {\text {Bayes }}-\widehat{\theta} _ {\mathrm{mle}}\right)=\widehat{m} \underset{p}{\longrightarrow} 0 .
$$

This shows that $\widehat{\theta} _ {\text {Bayes }}$ and $\widehat{\theta} _ {\text {mle }}$ are asymptotically equivalent. Since the latter has the asymptotic distribution $\mathrm{N}\left(0, ℐ _ {\theta}^{-1}\right)$ under Theorem 10.9, so does $\widehat{\theta} _ {\text {Bayes }}$.

**Note (printed slip).** In the display for $\sqrt{n}(\widehat{\theta} _ {\mathrm{Bayes}}-\widehat{\theta} _ {\mathrm{mle}})$, the first line prints a trailing $-\widehat{\theta} _ {\mathrm{mle}}$ after $\sqrt{n}\int(\theta-\widehat{\theta} _ {\mathrm{mle}})\pi(\theta\mid X)\thinspace d\theta$; omit that trailing $-\widehat{\theta} _ {\mathrm{mle}}$, since $\widehat{\theta} _ {\mathrm{mle}}$ is already subtracted inside the integral.

**Note (addendum).** The proof identifies the scaled posterior mean minus the MLE with the mean of the recentered parameter. With $\zeta=\sqrt n(\widehat\theta _ {\mathrm{mle}}-\theta)$ the sign is negative, and integration in the new coordinates requires the normalized transformed density.

**Note (addendum).** Mathematical completion (valid proof of Theorem 16.3, tail integrability, and asymptotic efficiency): Classic provenance: van der Vaart (1998, Theorem 10.8) (generalizing polynomial-loss Bayes estimators via LAN). Posterior probability concentration $\int _ {ℝ^{k} \setminus C} \tilde{\pi}^{\ast}(\zeta \mid X)\thinspace d\zeta \lt \eta$ alone does *not* justify dropping the exterior integral in $\widehat{m} := \int _ {ℝ^{k}} \zeta\tilde{\pi}^{\ast}(\zeta \mid X)\thinspace d\zeta$ (with Euclidean norms $\Vert\widehat{m}\Vert, \Vert\zeta\Vert$ in place of scalar bars and $\sqrt{n}(\widehat{\theta} _ {\mathrm{Bayes}} - \widehat{\theta} _ {\mathrm{mle}}) = -\widehat{m}$ under the normalized density $\tilde{\pi}^{\ast}$ of `Definition (16.13 recentered posterior density)`), because small tail probability can carry unbounded first moment unless $\Vert\zeta\Vert\tilde{\pi}^{\ast}(\zeta \mid X)$ is uniformly integrable; on a general (possibly unbounded) $\Theta \subseteq ℝ^{k}$, one must explicitly assume finite prior first moment $\int _ {\Theta} \Vert\theta\Vert\pi(\theta)\thinspace d\theta \lt \infty$ (automatic when $\Theta$ is compact as in `Theorem 10.8`) together with uniform exponential likelihood separation outside neighborhoods of $\theta _ {0}$ (van der Vaart (1998, Lemma 10.3); van der Vaart (1998, Theorem 10.8)). Under the conditions and notation ($A _ {n}, E _ {n}, r _ {n}, I _ {n} \xrightarrow{p} c _ {0} := (2\pi)^{k/2}\det(ℐ _ {\theta})^{-1/2} \gt 0$) of our completion of `Theorem 16.2` plus $\int _ {\Theta} \Vert\theta\Vert\pi(\theta)\thinspace d\theta \lt \infty$, fix ${\varepsilon \gt 0}$ and take a closed ball $C = \lbrace u \in ℝ^{k} : \Vert u\Vert \le M\rbrace$: (1) on $C = -C$, odd symmetry $\int _ {C} u\phi _ {\theta}(u)\thinspace du = 0$ (`Theorem 2.16`) and $L^{1}$ convergence from `Theorem 16.2` give $\Vert\int _ {C} u\tilde{\pi}^{\ast}(u \mid X)\thinspace du\Vert = \Vert\int _ {C} u(\tilde{\pi}^{\ast}(u \mid X) - \phi _ {\theta}(u))\thinspace du\Vert \le M\int _ {ℝ^{k}} \vert\tilde{\pi}^{\ast}(u \mid X) - \phi _ {\theta}(u)\vert\thinspace du \xrightarrow{p} 0$ for every fixed $M \gt 0$; (2) on $A _ {n} \setminus C = \lbrace M \lt \Vert u\Vert \le \delta\sqrt{n}\rbrace$, on $E _ {n} \cap \lbrace I _ {n} \ge c _ {0}/2\rbrace$ (probability ${\to 1}$) the Gaussian bound $r _ {n}(u) \le 4e^{-\lambda _ {\min}\Vert u\Vert^{2}/4}$ gives $\int _ {A _ {n} \setminus C} \Vert u\Vert\tilde{\pi}^{\ast}(u \mid X)\thinspace du \le \frac{8}{c _ {0}}\int _ {\Vert u\Vert \gt M} \Vert u\Vert e^{-\lambda _ {\min}\Vert u\Vert^{2}/4}\thinspace du \lt \varepsilon/2$ for $M$ sufficiently large; and (3) on $A _ {n}^{c} = \lbrace\Vert u\Vert \gt \delta\sqrt{n}\rbrace$, changing variables back to $\theta = \widehat{\theta} _ {\mathrm{mle}} - n^{-1/2}u$ (`Theorem 4.24`) with $\Vert u\Vert \le \sqrt{n}(\Vert\theta _ {0}\Vert + \delta + \Vert\theta\Vert)$ on $E _ {n}$ gives, w.p.a. ${1}$, $\int _ {A _ {n}^{c}} \Vert u\Vert\tilde{\pi}^{\ast}(u \mid X)\thinspace du \le \frac{4n^{(k+1)/2}e^{-n\varepsilon _ {\delta}}}{c _ {0}\pi(\theta _ {0})}\int _ {\Theta} (\Vert\theta _ {0}\Vert + \delta + \Vert\theta\Vert)\pi(\theta)\thinspace d\theta \to 0$. Since ${\varepsilon \gt 0}$ is arbitrary, $\Vert\widehat{m}\Vert \xrightarrow{p} 0$, so $\sqrt{n}(\widehat{\theta} _ {\mathrm{Bayes}} - \widehat{\theta} _ {\mathrm{mle}}) = -\widehat{m} \xrightarrow{p} 0$, and Slutsky's theorem (`Theorem 8.7`) combined with `Theorem 10.9` yields $\sqrt{n}(\widehat{\theta} _ {\mathrm{Bayes}} - \theta _ {0}) = \sqrt{n}(\widehat{\theta} _ {\mathrm{mle}} - \theta _ {0}) - \widehat{m} \xrightarrow{d} \mathrm{N}(0, ℐ _ {\theta}^{-1})$, proving that $\widehat{\theta} _ {\mathrm{Bayes}}$ is asymptotically Cramér-Rao and locally asymptotically minimax efficient (`Definition 10.10`, `Theorem 10.10`; van der Vaart (1998, Theorem 8.8) and van der Vaart (1998, Theorem 8.11)). Under misspecification (`Theorem 10.16`, replacing $ℐ _ {\theta}$ by $ℋ _ {\theta} \gt 0$ in `Theorem 16.2`), the same argument gives $\sqrt{n}(\widehat{\theta} _ {\mathrm{Bayes}} - \widehat{\theta} _ {\mathrm{qmle}}) \xrightarrow{p} 0$ and hence $\sqrt{n}(\widehat{\theta} _ {\mathrm{Bayes}} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, ℋ _ {\theta}^{-1}ℐ _ {\theta}ℋ _ {\theta}^{-1})$.

**Note.** The proof cites Section 10.3 of van der Vaart (1998) for the technical concentration step. Section 16.13 Asymptotic Distribution. Source passage: Ch_16/Ch_16.md, lines 611-615; proof lines 666-702; manuscript p. 332.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_PSE/Ch16/BernsteinVonMises.lean#L1136-L1216). Added: the density is positive at every observation and at every parameter value in the parameter space. So its support cannot depend on the parameter.
