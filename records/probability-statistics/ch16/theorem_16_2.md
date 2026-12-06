[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.2

**Depends on:** Definition (16.13 recentered posterior density), Theorem 10.9

**Regime.** i.i.d. parametric model. The true parameter is interior to the prior support and the prior is continuous near it. inherited: Theorem 10.9.

**Delivers.** Pointwise convergence in probability to the stated normal density with Fisher information as its precision.

**Statement.**
**Theorem 16.2** **Bernstein-von Mises**. Assume the conditions of Theorem 10.9 hold, $\theta _ {0}$ is in the interior of the support of the prior $\pi(\theta)$, and the prior is continuous in a neighborhood of $\theta _ {0}$. As $n \rightarrow \infty$

$$
    \pi^{\ast}(\zeta \mid X) \underset{p}{\longrightarrow} \frac{\mathop{\mathrm{det}}\nolimits\left(ℐ _ {\theta}\right)^{k / 2}}{(2 \pi)^{k / 2}} \exp \left(-\frac{1}{2} \zeta^{\prime} ℐ _ {\theta} \zeta\right) .
$$

**Referenced equations:**

$$
    \pi^{\ast}(\zeta \mid X)=\pi\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta \mid X\right) . \qquad (16.3)
$$

**Proof.**
Using the ratio of recentered densities (16.3) we see that

$$
    \begin{aligned}
    \frac{\pi^{\ast}(\zeta \mid X)}{\pi^{\ast}(0 \mid X)} & =\frac{\pi\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2}+\zeta \mid X\right)}{\pi\left(\widehat{\theta} _ {\mathrm{mle}} \mid X\right)} \cr
    & =\frac{L _ {n}\left(X \mid \widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta\right)}{L _ {n}\left(X \mid \widehat{\theta} _ {\mathrm{mle}}\right)} \frac{\pi\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta\right)}{\pi\left(\widehat{\theta} _ {\mathrm{mle}}\right)} .
    \end{aligned}
$$

For fixed $\zeta$ the prior satisfies

$$
    \frac{\pi\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta\right)}{\pi\left(\widehat{\theta} _ {\mathrm{mle}}\right)} \underset{p}{\longrightarrow} 1 .
$$

By a Taylor series expansion and the first-order condition for the MLE

$$
    \begin{aligned}
    \ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta\right)-\ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}\right) & =-n^{-1 / 2} \frac{\partial}{\partial \theta} \ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}\right)^{\prime} \zeta+\frac{1}{2 n} \zeta^{\prime} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}\left(\theta^{\ast}\right) \zeta \cr
    & =\frac{1}{2 n} \zeta^{\prime} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}\left(\theta^{\ast}\right) \zeta \cr
    & \xrightarrow[p]{ }-\frac{1}{2} \zeta^{\prime} ℐ _ {\theta} \zeta
    \end{aligned} \qquad (16.4)
$$

where $\theta^{\ast}$ is intermediate between $\widehat{\theta} _ {\text {mle }}$ and $\widehat{\theta} _ {\text {mle }}-n^{-1 / 2} \zeta$. Therefore the ratio of likelihoods satisfies

$$
    \frac{L _ {n}\left(X \mid \widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta\right)}{L _ {n}\left(X \mid \widehat{\theta} _ {\mathrm{mle}}\right)}=\exp \left(\ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta\right)-\ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}\right)\right) \xrightarrow[p]{ } \exp \left(-\frac{1}{2} \zeta^{\prime} ℐ _ {\theta} \zeta\right) .
$$

Together we have shown that

$$
    \frac{\pi^{\ast}(\zeta \mid X)}{\pi^{\ast}(0 \mid X)} \underset{p}{\longrightarrow} \exp \left(-\frac{1}{2} \zeta^{\prime} ℐ _ {\theta} \zeta\right) .
$$

This shows that the posterior density $\pi^{\ast}(\zeta \mid X)$ is asymptotically proportional to $\exp \left(-\frac{1}{2} \zeta^{\prime} ℐ _ {\theta} \zeta\right)$, which is the multivariate normal distribution, as stated.

**Note (printed slip).** The printed determinant exponent is $k/2$, whereas the normal density with precision $ℐ _ \theta$ takes exponent ${1}/2$.

**Note (printed slip).** In the first display of the proof, the numerator prints $\pi(\widehat{\theta} _ {\mathrm{mle}}-n^{-1/2}+\zeta\mid X)$; read $\pi(\widehat{\theta} _ {\mathrm{mle}}-n^{-1/2}\zeta\mid X)$, as in (16.3) and the next line.

**Note (addendum).** Mathematical completion (valid total-variation proof of the Bernstein-von Mises Theorem 16.2 and misspecification failure): Classic provenance: Le Cam (1953) and van der Vaart (1998, Theorem 10.1) (compare Laplace's expansion in companion `hansen_2022_econometrics :: Theorem 28.1`). (1) *Exact hypotheses*: Assume a proper prior $\int _ {\Theta} \pi(\theta)\thinspace d\theta = 1$ on $\Theta \subseteq ℝ^{k}$, $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, $\pi$ continuous at $\theta _ {0}$, and *strictly positive* $\pi(\theta _ {0}) \gt 0$: assuming $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\mathop{\mathrm{supp}}\nolimits(\pi))$ with $\pi$ continuous does *not* force $\pi(\theta _ {0}) \gt 0$ (counterexample: for $k = 1$, $\Theta = [-1, 1]$, $\theta _ {0} = 0$, and $\pi(\theta) = \frac{3}{2}\theta^{2}\mathbb{1} _ {[-1,1]}(\theta)$, $\mathop{\mathrm{supp}}\nolimits(\pi) = [-1, 1]$ has interior $(-1, 1) \ni 0$, yet $\pi(0) = 0$ and with $Z _ {n} = \sqrt{n}\widehat{\theta} _ {\mathrm{mle}} \xrightarrow{d} Z \sim \mathrm{N}(0, ℐ _ {\theta}^{-1})$ the rescaled posterior converges in distribution to a random bimodal density proportional to $(Z - \zeta)^{2}e^{-ℐ _ {\theta}\zeta^{2}/2}$!). In addition, because `Theorem 10.9` assumes only a locally Lipschitz score rather than $C^{2}$ smoothness, step (16.4) requires $\theta \mapsto \log f(x \mid \theta)$ to be $C^{2}$ on an open ball $B(\theta _ {0}, 2\delta) \subseteq \Theta$ with uniform Hessian convergence $\sup _ {\theta \in B(\theta _ {0}, 2\delta)} \Vert\frac{1}{n}\frac{\partial^{2}\ell _ {n}(\theta)}{\partial\theta\partial\theta^{\prime}} + ℋ _ {\theta}(\theta)\Vert \xrightarrow{p} 0$, where the expected Hessian function $ℋ _ {\theta}(\theta)$ of `Definition (10.13 expected Hessian function)` is continuous at $\theta _ {0}$ with $ℋ _ {\theta}(\theta _ {0}) = ℐ _ {\theta}$ (under correct specification $ℋ _ {\theta} = ℐ _ {\theta} \gt 0$ by `Theorem 10.5`, with smallest eigenvalue $\lambda _ {\min} \gt 0$ by Horn and Johnson (2012, Theorem 4.1.5)), plus global likelihood separation outside neighborhoods of $\theta _ {0}$ (`Theorem 10.8` when $\Theta$ is compact, or uniformly exponentially powerful tests on non-compact $\Theta$ as in van der Vaart (1998, Lemma 10.3) and van der Vaart (1998, Theorem 10.1)). (2) *Closing the normalizing-constant and* $L^{1}$ */ total-variation gap*: Showing $r _ {n}(\zeta) := \tilde{\pi}^{\ast}(\zeta \mid X)/\tilde{\pi}^{\ast}(0 \mid X) \xrightarrow{p} e^{-\zeta^{\prime}ℐ _ {\theta}\zeta/2}$ for fixed $\zeta$ yields $\tilde{\pi}^{\ast}(\zeta \mid X) = r _ {n}(\zeta)/I _ {n} \xrightarrow{p} \phi _ {\theta}(\zeta) := (2\pi)^{-k/2}\det(ℐ _ {\theta})^{1/2}e^{-\zeta^{\prime}ℐ _ {\theta}\zeta/2}$ (for the normalized density $\tilde{\pi}^{\ast}$ of `Definition (16.13 recentered posterior density)`) only after proving $I _ {n} := \int _ {ℝ^{k}} r _ {n}(u)\thinspace du \xrightarrow{p} (2\pi)^{k/2}\det(ℐ _ {\theta})^{-1/2}$. Shrinking ${\delta \gt 0}$ so $\frac{1}{2}\pi(\theta _ {0}) \le \pi(\theta) \le 2\pi(\theta _ {0})$ and $\Vert ℋ _ {\theta}(\theta) - ℐ _ {\theta}\Vert \le \lambda _ {\min}/4$ on $B(\theta _ {0}, 2\delta)$, let $E _ {n}$ be the event where $\Vert\widehat{\theta} _ {\mathrm{mle}} - \theta _ {0}\Vert \lt \delta/2$, $\frac{\partial\ell _ {n}(\widehat{\theta} _ {\mathrm{mle}})}{\partial\theta} = 0$, and $\sup _ {\theta \in B(\theta _ {0}, 2\delta)} \Vert\frac{1}{n}\frac{\partial^{2}\ell _ {n}(\theta)}{\partial\theta\partial\theta^{\prime}} + ℐ _ {\theta}\Vert \le \lambda _ {\min}/2$, so $ℙ[E _ {n}] \to 1$. Splitting $ℝ^{k}$ into $A _ {n} = \lbrace\Vert u\Vert \le \delta\sqrt{n}\rbrace$ and $A _ {n}^{c} = \lbrace\Vert u\Vert \gt \delta\sqrt{n}\rbrace$: on $E _ {n} \cap A _ {n}$, integral-form Taylor expansion (16.4) (`Theorem A.16`) gives $r _ {n}(u) \le 4\exp(-\frac{1}{4}\lambda _ {\min}\Vert u\Vert^{2}) \in L^{1}(ℝ^{k})$ while $\sup _ {u \in K} \vert r _ {n}(u) - e^{-u^{\prime}ℐ _ {\theta}u/2}\vert \xrightarrow{p} 0$ on every compact $K \subset ℝ^{k}$, so Lebesgue's Dominated Convergence Theorem (Bass (2024, Theorem 7.9); `Theorem A.26`, applied along a.s.-convergent subsequences) gives $\int _ {A _ {n}} \vert r _ {n}(u) - e^{-u^{\prime}ℐ _ {\theta}u/2}\vert\thinspace du \xrightarrow{p} 0$; on $A _ {n}^{c}$, $\Vert\theta - \theta _ {0}\Vert \gt \delta/2$ for $\theta = \widehat{\theta} _ {\mathrm{mle}} - n^{-1/2}u$ on $E _ {n}$, so by the uniform convergence (10.6) in the proof of `Theorem 10.8` (`Theorem 18.2`), together with identification, continuity of $\ell$ and compactness of $\Theta$, there exists $\varepsilon _ {\delta} \gt 0$ such that w.p.a. ${1}$, $\ell _ {n}(\theta) - \ell _ {n}(\widehat{\theta} _ {\mathrm{mle}}) \le -n\varepsilon _ {\delta}$ uniformly on $\lbrace\theta \in \Theta : \Vert\theta - \theta _ {0}\Vert \ge \delta/2\rbrace$, giving $\int _ {A _ {n}^{c}} r _ {n}(u)\thinspace du \le \frac{2n^{k/2}}{\pi(\theta _ {0})}e^{-n\varepsilon _ {\delta}}\int _ {\Theta} \pi(\theta)\thinspace d\theta = \frac{2n^{k/2}e^{-n\varepsilon _ {\delta}}}{\pi(\theta _ {0})} \to 0$ (confirming $0 \lt m(X) \lt \infty$ w.p.a. ${1}$). Hence $I _ {n} \xrightarrow{p} (2\pi)^{k/2}\det(ℐ _ {\theta})^{-1/2}$, yielding Scheffe's $L^{1}$ / total-variation convergence $2\Vert P _ {\theta \mid X} - \mathrm{N}(\widehat{\theta} _ {\mathrm{mle}}, n^{-1}ℐ _ {\theta}^{-1})\Vert _ {\mathrm{TV}} = 2\Vert P _ {\zeta \mid X} - \mathrm{N}(0, ℐ _ {\theta}^{-1})\Vert _ {\mathrm{TV}} = \int _ {ℝ^{k}} \vert\tilde{\pi}^{\ast}(\zeta \mid X) - \phi _ {\theta}(\zeta)\vert\thinspace d\zeta \xrightarrow{p} 0$ (van der Vaart (1998, Theorem 10.1)), which implies that $1 - \eta$ equal-tailed ($k = 1$) credible intervals have asymptotic frequentist coverage $1 - \eta$ under correct specification. The same holds for $1 - \eta$ HPD sets, because the convergence is also locally uniform: in the $\zeta$ scale an HPD set is $C _ {n} = \lbrace\zeta : \tilde{\pi}^{\ast}(\zeta \mid X) \ge t _ {n}\rbrace$ with posterior probability $1 - \eta$, and $\sup _ {\zeta \in K} \vert\tilde{\pi}^{\ast}(\zeta \mid X) - \phi _ {\theta}(\zeta)\vert \xrightarrow{p} 0$ on every compact $K$ since $\tilde{\pi}^{\ast} = r _ {n}/I _ {n}$. Let $E _ {t} = \lbrace\phi _ {\theta} \ge t\rbrace$, an ellipsoid with Lebesgue-null boundary for $0 \lt t \lt \max \phi _ {\theta}$, and let $t^{\ast}$ solve $\int _ {E _ {t^{\ast}}} \phi _ {\theta} = 1 - \eta$; since $t \mapsto \int _ {E _ {t}} \phi _ {\theta}$ is continuous and strictly decreasing, and the $L^{1}$ and locally uniform convergence give $\int _ {\lbrace\tilde{\pi}^{\ast} \ge t\rbrace} \tilde{\pi}^{\ast} \xrightarrow{p} \int _ {E _ {t}} \phi _ {\theta}$ for each such $t$, we get $t _ {n} \xrightarrow{p} t^{\ast}$. Fix $\epsilon \in (0, t^{\ast}/2)$ and a closed ball $K \supseteq E _ {t^{\ast}/2}$ with $\int _ {K^{c}} \phi _ {\theta} \lt \epsilon$; then w.p.a. ${1}$, $E _ {t^{\ast} + \epsilon} \subseteq C _ {n}$ and $C _ {n} \cap K \subseteq E _ {t^{\ast} - \epsilon}$. Now $\theta _ {0} \in C(X)$ iff $\zeta _ {0} := \sqrt{n}(\widehat{\theta} _ {\mathrm{mle}} - \theta _ {0}) \in C _ {n}$, and $\zeta _ {0} \xrightarrow{d} Z \sim \mathrm{N}(0, ℐ _ {\theta}^{-1})$, whose density is $\phi _ {\theta}$, by `Theorem 10.9`. `Theorem 8.6` applied to the indicators of $E _ {t^{\ast} \pm \epsilon}$ and $K$ (whose boundaries are $Z$-null) puts the coverage $ℙ[\zeta _ {0} \in C _ {n}]$ between $ℙ[Z \in E _ {t^{\ast} + \epsilon}] - o(1)$ and $ℙ[Z \in E _ {t^{\ast} - \epsilon}] + \epsilon + o(1)$, and letting ${\epsilon \downarrow 0}$ gives $1 - \eta$. (3) *Failure of credible-set frequentist coverage under misspecification* (Kleijn and van der Vaart (2012, Theorem 2.1)): Under model misspecification (`Definition 10.12`, `Theorem 10.15`, `Theorem 10.16`, where $\theta _ {0}$ is the pseudo-true parameter and $ℋ _ {\theta} \ne ℐ _ {\theta}$), the exact same Taylor expansion (16.4) around the QMLE $\widehat{\theta} _ {\mathrm{qmle}}$ replaces $ℐ _ {\theta}$ by the expected Hessian $ℋ _ {\theta} \gt 0$, giving $\Vert P _ {\theta \mid X} - \mathrm{N}(\widehat{\theta} _ {\mathrm{qmle}}, n^{-1}ℋ _ {\theta}^{-1})\Vert _ {\mathrm{TV}} \xrightarrow{p} 0$, whereas `Theorem 10.16` shows $\sqrt{n}(\widehat{\theta} _ {\mathrm{qmle}} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, ℋ _ {\theta}^{-1}ℐ _ {\theta}ℋ _ {\theta}^{-1})$! Consequently, for $k = 1$ the $1 - \eta$ Bayes credible interval $C _ {n}(X) = \widehat{\theta} _ {\mathrm{qmle}} \pm z _ {1 - \eta/2}(nℋ _ {\theta})^{-1/2} + o _ {p}(n^{-1/2})$ has limiting frequentist coverage $\lim _ {n \to \infty} ℙ _ {0}[\theta _ {0} \in C _ {n}(X)] = 2\Phi(z _ {1 - \eta/2}\sqrt{ℋ _ {\theta}/ℐ _ {\theta}}) - 1 \ne 1 - \eta$ whenever $ℋ _ {\theta} \ne ℐ _ {\theta}$ (systematically undercovering $\theta _ {0}$ whenever $ℐ _ {\theta} \gt ℋ _ {\theta}$, formalizing Section 16.1's warning).

**Note.** Here $ℐ _ \theta$ is the Fisher information matrix at $\theta _ 0$ from Theorem 10.9, and pointwise convergence holds once $\pi^\ast(\zeta\mid X)$ includes the change-of-variables Jacobian $n^{-k/2}$ omitted in (16.3). Section 16.13 Asymptotic Distribution. Source passage: Ch_16/Ch_16.md, lines 601-605; proof lines 627-664; manuscript p. 332.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Kleijn, Bas J. K. and Aad W. van der Vaart (2012): “The Bernstein-von-Mises theorem under misspecification,” *Electronic Journal of Statistics*, 6, 354-381. · [DOI 10.1214/12-ejs675](https://doi.org/10.1214/12-ejs675) (5) Le Cam, Lucien (1953): “On some asymptotic properties of maximum likelihood estimates and related Bayes’ estimates,” *University of California Publications in Statistics*, 1, 277-330. · No DOI, ISBN or JSTOR identifier found. (6) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_PSE/Ch16/BernsteinVonMises.lean#L1088-L1134). Added: the density is positive at every observation and at every parameter value in the parameter space. So its support cannot depend on the parameter.
