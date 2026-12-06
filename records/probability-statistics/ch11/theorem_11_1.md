[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.1

**Depends on:** Definition 10.6, Theorem 10.6

**Regime.** i.i.d. observations from any finite-variance distribution, with unbiasedness over that entire class.

**Delivers.** Finite-sample lower bound σ²/n on the variance of every such unbiased mean estimator.

**Statement.**
**Theorem 11.1** If $\widetilde{\mu}$ is unbiased for $\mu$ for all distributions with a finite variance then $\mathop{\mathrm{var}}\nolimits[\widetilde{\mu}] \geq n^{-1} \sigma^{2}$.

**Proof.**
We complete this section with a proof of Theorem 11.1 under simplified assumptions. If desired, the argument is can be skipped without any loss of flow.

For simplicity, assume that $X$ has a distribution $F(x)$ with $\text{density}{ }^{1}$ $f(x)$ which has $\text{bounded}{ }^{2}$ support $𝒳$. Without loss of generality assume that the true mean satisfies $𝔼[X]=0$.

${ }^{1}$ The assumption of a density can be replaced by a derivation using the Radon-Nikodym derivative of the distribution function, which applies to all distributions.

${ }^{2}$ The assumption of bounded support can be replaced by a technical argument involving truncation and limits.

Define the auxiliary density function

$$
    f _ {\mu}(x)=f(x)\left(1+\frac{x \mu}{\sigma^{2}}\right) . \qquad (11.2)
$$

Since $X$ has bounded support $𝒳$ there is a set $B$ such that $f _ {\mu}(x) \geq 0$ for all $\mu \in B$ and $x \in 𝒳$. You can check that $\int _ {𝒳} f _ {\mu}(x) d x=1$, so $f _ {\mu}(x)$ is a valid density function. Over $\mu \in B, f _ {\mu}$ is a parametric family of density functions with associated distribution functions $F _ {\mu}$. Since $F _ {0}=F$, the parametric family $F _ {\mu}$ is correctly-specified with true parameter value $\mu _ {0}=0$.

To illustrate, Figure 11.1(a) displays an example density $f(x)=(3 / 4)\left(1-x^{2}\right)$ on [-1, 1] with auxiliary density $f _ {\mu}(x)=f(x)(1+x)$. We can see how the auxiliary density is a tilted version of the original density $f(x)$.

Let $𝔼 _ {\mu}$ denote expectation with respect to the auxiliary density. Since $\int _ {𝒳} x f(x) d x=0$ and $\int _ {𝒳} x^{2} f(x) d x=$ $\sigma^{2}$, we find

$$
    𝔼 _ {\mu}[X]=\int _ {𝒳} x f _ {\mu}(x) d x=\int _ {𝒳} x f(x) d x+\int _ {𝒳} x^{2} f(x) d x \mu / \sigma^{2}=\mu .
$$

Thus the auxiliary density has expectation $\mu$. In Figure 11.1(a), the mean of the two densities are indicated by the arrows to the x-axis. In this example we can see how the auxiliary density has a larger expected value, since the density has been tilted to the right. You can also show that the auxiliary density has a finite variance.

To summarize, the auxiliary model $F _ {\mu}$ is a regular parametric family over $\mu \in B$ with the properties that its expectation is $\mu$, its variance is finite, the true value $\mu _ {0}$ lies in the interior of $B$, and the support of the density does not depend on $\mu$. To visualize, Figure 11.1(b) displays $𝐅 _ {2}$, the space of distributions with a finite variance, by the large circle. The dot indicates the true distribution $F=F _ {0}$. The curved line represents the distribution family $F _ {\mu}$. This family $F _ {\mu}$ is a sliver in the general space of distributions $𝐅 _ {2}$ but includes the true distribution $F$.

Now, let $\widetilde{\mu}$ be an estimator for $\mu$ which (as stated in the assumptions) is unbiased for all distributions with a finite variance (the large circle in Figure 11.1(b)). This means that $\widetilde{\mu}$ is unbiased over the subset $F _ {\mu}$ (the curve in Figure 11.1(b)) as it is a strict subset.

The likelihood score of the auxiliary model is

$$
    S=\left.\frac{\partial}{\partial \mu}\left(\log f(X)+\log \left(1+\frac{X \mu}{\sigma^{2}}\right)\right)\right\vert _ {\mu=0}=\frac{X}{\sigma^{2}} .
$$

*[Figure 11.1: image not reproduced; see manuscript p. 233.]*

(a) True and Auxiliary Densities

(b) Space of Distribution Functions

Figure 11.1: Best Unbiased Estimation

Using Definition 10.6 and $𝔼\left[X^{2}\right]=\sigma^{2}$, we find that the model's information at $\mu=0$ is

$$
    ℐ _ {0}=𝔼\left[S^{2}\right]=\frac{𝔼\left[X^{2}\right]}{\sigma^{4}}=\frac{1}{\sigma^{2}} .
$$

Since $\widetilde{\mu}$ is unbiased within the model (11.2) and the latter is a regular parametric model, we can apply the Cramér-Rao Theorem (Theorem 10.6), which states that

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\mu}] \geq\left(n ℐ _ {0}\right)^{-1}=\sigma^{2} / n .
$$

This completes the proof.

**Note (addendum).** Mathematical completion (valid proof of Theorem 11.1 for arbitrary finite-variance distributions): Let $𝒫 _ {2}$ denote the class of all Borel probability measures $P$ on $ℝ$ with $𝔼 _ {P}[X^{2}] \lt \infty$, let $X _ {1}, \dots, X _ {n} \stackrel{\text{i.i.d.}}{\sim} P \in 𝒫 _ {2}$ ($n \ge 1$) with $\mu _ {0} = 𝔼 _ {P}[X]$ and $\sigma^{2} = \mathop{\mathrm{var}}\nolimits _ {P}[X]$, and let $\widetilde{\mu} : ℝ^{n} \to ℝ$ be Borel measurable with $𝔼 _ {Q^{\otimes n}}\vert\widetilde{\mu}\vert \lt \infty$ and $𝔼 _ {Q^{\otimes n}}[\widetilde{\mu}] = 𝔼 _ {Q}[X]$ for every $Q \in 𝒫 _ {2}$. If $\sigma^{2} = 0$ (where (11.2) divides by zero) or $𝔼 _ {P^{\otimes n}}[\widetilde{\mu}^{2}] = \infty$, then $\mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu}] \ge n^{-1}\sigma^{2}$ holds trivially in $[0, \infty]$. Now assume $\sigma^{2} \gt 0$ and $𝔼 _ {P^{\otimes n}}[\widetilde{\mu}^{2}] \lt \infty$ (implementing footnotes 1-2; cf. Halmos (1946, Theorem 1) for finite-sample UMVUE theory and van der Vaart (1998, Example 25.24) and van der Vaart (1998, Theorem 25.21) for the bounded Radon-Nikodym tilting submodel in semiparametric efficiency). For $M \gt 0$, define the bounded zero-mean score $Y _ {M}(x) := W _ {M}(x) - c _ {M}$ where $W _ {M}(x) := (x - \mu _ {0})\mathbb{1}\lbrace\vert x - \mu _ {0}\vert \le M\rbrace$ and $c _ {M} := 𝔼 _ {P}[W _ {M}(X)]$. Since $\vert Y _ {M}(x)\vert \le 2M$ everywhere and $𝔼 _ {P}[Y _ {M}(X)] = 0$, for every $\vert\theta\vert \lt (2M)^{-1}$ the Radon-Nikodym tilt $dP _ {\theta}/dP(x) := 1 + \theta Y _ {M}(x) \in (0, 2)$ defines a probability measure $P _ {\theta} \in 𝒫 _ {2}$ (as $\int x^{2}\thinspace dP _ {\theta} \le 2\int x^{2}\thinspace dP \lt \infty$) with mean $𝔼 _ {P _ {\theta}}[X] = \mu _ {0} + \theta\thinspace 𝔼 _ {P}[(X - \mu _ {0})Y _ {M}(X)] = \mu _ {0} + \theta u _ {M}$, where $u _ {M} := 𝔼 _ {P}[W _ {M}(X)^{2}]$ (since $𝔼 _ {P}[X - \mu _ {0}] = 0$). Under $P _ {\theta}^{\otimes n}$, $dP _ {\theta}^{\otimes n}/dP^{\otimes n}(x _ {1}, \dots, x _ {n}) = \prod _ {i=1}^{n}(1 + \theta Y _ {M}(x _ {i})) = 1 + \theta\sum _ {i=1}^{n}Y _ {M}(x _ {i}) + \sum _ {k=2}^{n}\theta^{k}e _ {k}(x _ {1}, \dots, x _ {n})$ is an exact $\text{degree-}n$ polynomial in $\theta$ with bounded coefficients $\vert e _ {k}\vert \le \binom{n}{k}(2M)^{k}$. Because $𝔼 _ {P^{\otimes n}}\vert\widetilde{\mu}\vert \lt \infty$, finite-sum linearity of expectation gives $\mu _ {0} + \theta u _ {M} = 𝔼 _ {P _ {\theta}^{\otimes n}}[\widetilde{\mu}] = \mu _ {0} + \theta\thinspace 𝔼 _ {P^{\otimes n}}[(\widetilde{\mu} - \mu _ {0})\sum _ {i=1}^{n}Y _ {M}(X _ {i})] + \sum _ {k=2}^{n}\theta^{k}𝔼 _ {P^{\otimes n}}[\widetilde{\mu}e _ {k}]$ for all $\vert\theta\vert \lt (2M)^{-1}$ without needing extra differentiability assumptions on $\widetilde{\mu}$. Differentiating this polynomial identity at $\theta = 0$ yields $u _ {M} = 𝔼 _ {P^{\otimes n}}[(\widetilde{\mu} - \mu _ {0})\sum _ {i=1}^{n}Y _ {M}(X _ {i})]$. By Monotone Convergence (Theorem A.25), $u _ {M} \uparrow \sigma^{2} \gt 0$ as $M \to \infty$, so $u _ {M} \gt 0$ for all sufficiently large $M$; applying Cauchy-Schwarz (Theorem 4.11) and i.i.d. variance additivity with $\mathop{\mathrm{var}}\nolimits _ {P}[Y _ {M}(X)] = u _ {M} - c _ {M}^{2} \le u _ {M}$ gives $u _ {M}^{2} \le \mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu}]\cdot n(u _ {M} - c _ {M}^{2}) \le \mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu}]\cdot n u _ {M}$, whence $\mathop{\mathrm{var}}\nolimits _ {P}[\widetilde{\mu}] \ge u _ {M}/n \uparrow \sigma^{2}/n$ as $M \to \infty$.

**Note.** Section 11.6 gives a running proof under the simplifying assumptions of a density and bounded support. The two footnotes attached to those assumptions describe the extensions to general distributions. Here μ is the expectation, σ² is the variance, and n is the sample size (Section 11.6). Section 11.6 Best Unbiased Estimation. Source passage: Ch_11/Ch_11.md, lines 424-424; proof lines 436-438, 1225-1227, 440-466, 468-488; manuscript p. 231.

**Note (references).** (1) Halmos, Paul R. (1946): “The theory of unbiased estimation,” *The Annals of Mathematical Statistics*, 17, 34-43. · [DOI 10.1214/aoms/1177731020](https://doi.org/10.1214/aoms/1177731020) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L1162-L1174). Also: [`theorem_11_1_evariance`](../../../lean/Hansen_PSE/Ch11/MomentInferenceAndUMVUE.lean#L1176-L1193)
