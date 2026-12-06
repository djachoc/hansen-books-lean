[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.9

**Depends on:** Theorem 10.8, Definition (10.7 efficient score), Definition 10.6, Definition 10.7, Definition (10.13 expected Hessian function)

**Regime.** i.i.d. sample, finite second score moment, continuous expected Hessian, local Lipschitz score with square-integrable bound, positive Hessian, interior true value and information equality, inherited: Theorem 10.8.

**Delivers.** The centered, root-n scaled MLE converges in distribution to a normal law with inverse Fisher information as covariance.

**Statement.**
**Theorem 10.9** Assume the conditions of Theorem 10.8 hold, plus

1. $𝔼\left\Vert\frac{\partial}{\partial \theta} \log f\left(X \mid \theta _ {0}\right)\right\Vert^{2}\lt\infty$.

2. $ℋ _ {\theta}(\theta)$ is continuous in $\theta \in 𝒩$.
3. $\frac{\partial}{\partial \theta} \log f(X \mid \theta)$ is Lipschitz-continuous in $𝒩$, meaning that for all $\theta _ {1}, \theta _ {2} \in 𝒩$

$$
    \left\Vert\frac{\partial}{\partial \theta} \log f\left(x \mid \theta _ {1}\right)-\frac{\partial}{\partial \theta} \log f\left(x \mid \theta _ {1}\right)\right\Vert \leq B(x)\left\Vert\theta _ {1}-\theta _ {2}\right\Vert
$$

where $𝔼\left[B(X)^{2}\right]\lt\infty$.

4. $ℋ _ {\theta}\gt0$.
5. $\theta _ {0}$ is in the interior of $\Theta$.
6. $ℐ _ {\theta}=ℋ _ {\theta}$.

Then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, ℐ _ {\theta}^{-1}\right) .
$$

**Proof.** Not proved in source. The book says: "The proof is deferred to the chapter on M-estimation in Econometrics."

**Note (printed slip).** In Assumption 3, the displayed Lipschitz bound prints log f(x ∣ θ₁) in both terms on the left-hand side; read log f(x ∣ θ₂) in the second term.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 10.9): Assume explicitly that on an open convex ball $U = B(\theta _ {0}, r) \subseteq 𝒩 \cap \mathop{\mathrm{int}}\nolimits(\Theta)$ (using assumption 5), $f(X \mid \theta) \gt 0$ and $\theta \mapsto \log f(X \mid \theta)$ is differentiable on $U$ a.s. (or more generally $\sqrt{n}\bar{s} _ {n}(\widehat{\theta}) = o _ {p}(1)$ as in van der Vaart (1998, Theorem 5.21)), with measurable $B(X)$ in (corrected) assumption 3; compare the companion M-estimator proof in `hansen_2022_econometrics :: Theorem 22.4` and `hansen_2022_econometrics :: Theorem 22.5` (as well as the DQM specialization in van der Vaart (1998, Theorem 5.39) and classical $C^{2}$ specialization in Newey and McFadden (1994, Theorem 3.3)). Write $s(x, \theta) = \frac{\partial}{\partial \theta}\log f(x \mid \theta)$ and $\bar{s} _ {n}(\theta) = \frac{1}{n}\sum _ {i=1}^{n} s(X _ {i}, \theta)$. *Step 1 (Zero-mean score and population expansion)*: For all $\theta \in U$, assumptions 1 and 3 give $\Vert s(X, \theta)\Vert \le \Vert s(X, \theta _ {0})\Vert + r B(X) =: M(X)$ with $𝔼[M(X)^{2}] \le 2𝔼\Vert s(X, \theta _ {0})\Vert^{2} + 2r^{2}𝔼[B(X)^{2}] \lt \infty$, hence $M \in L^{1}$. By `Theorem A.14` and `Theorem A.26`, $\ell(\theta) = 𝔼[\log f(X \mid \theta)]$ is differentiable on $U$ with $\nabla _ {\theta}\ell(\theta) = 𝔼[s(X, \theta)]$; since $\theta _ {0} \in U$ maximizes $\ell$ over $\Theta$ (`Theorem 10.8`), interior optimality yields $𝔼[s(X, \theta _ {0})] = \nabla _ {\theta}\ell(\theta _ {0}) = 0$. Moreover, since $-\frac{\partial}{\partial \theta'}\nabla _ {\theta}\ell(\theta) = ℋ _ {\theta}(\theta)$ is continuous on $U$ (assumption 2), `Theorem A.20` gives $\nabla _ {\theta}\ell(\theta) = -\left(\int _ {0}^{1}ℋ _ {\theta}(\theta _ {0} + t(\theta - \theta _ {0}))\thinspace dt\right)(\theta - \theta _ {0})$ for all $\theta \in U$. Setting $\overline{ℋ} _ {n} := \int _ {0}^{1}ℋ _ {\theta}(\theta _ {0} + t(\widehat{\theta} - \theta _ {0}))\thinspace dt$ on $\lbrace\widehat{\theta} \in U\rbrace$, $\Vert\overline{ℋ} _ {n} - ℋ _ {\theta}\Vert \le \sup _ {\Vert\theta - \theta _ {0}\Vert \le \Vert\widehat{\theta} - \theta _ {0}\Vert}\Vert ℋ _ {\theta}(\theta) - ℋ _ {\theta}(\theta _ {0})\Vert \xrightarrow{p} 0$ by $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ (`Theorem 10.8`) and continuity of $ℋ _ {\theta}(\cdot)$, so $\overline{ℋ} _ {n} \xrightarrow{p} ℋ _ {\theta} \gt 0$ (assumption 4). *Step 2 (Euclidean asymptotic equicontinuity of the score process)*: Restrict $\nu _ {n}(\theta) := \sqrt{n}(\bar{s} _ {n}(\theta) - \nabla _ {\theta}\ell(\theta))$ to the bounded compact ball $\overline{U _ {0}} = \overline{B(\theta _ {0}, r/2)} \subseteq U$. On $\overline{U _ {0}}$, $𝔼\Vert s(X, \theta _ {0})\Vert^{2} \lt \infty$ (assumption 1) and $\sup _ {\theta \in \overline{U _ {0}} : \Vert\theta - \theta _ {1}\Vert \lt \delta}\Vert s(X, \theta) - s(X, \theta _ {1})\Vert \le \delta B(X)$ with $(𝔼[B(X)^{2}])^{1/2} \lt \infty$ (assumption 3, i.e., `Definition 18.8`), so `Theorem 18.5` (Andrews (1994, Theorem 5)) yields $J _ {[]}(\delta, L _ {2}) \lt \infty$ and Euclidean asymptotic equicontinuity (`Definition 18.7`) of $\nu _ {n}$ on $\overline{U _ {0}}$; since $\widehat{\theta} \xrightarrow{p} \theta _ {0}$, $\nu _ {n}(\widehat{\theta}) - \nu _ {n}(\theta _ {0}) \xrightarrow{p} 0$. *Step 3 (Asymptotic linearity and Gaussian limit)*: On $E _ {n} := \lbrace\widehat{\theta} \in B(\theta _ {0}, r/2)\rbrace \cap \lbrace\det \overline{ℋ} _ {n} \ne 0\rbrace$ ($ℙ(E _ {n}) \to 1$), `Result (10.7 score at an interior maximum)` gives $\bar{s} _ {n}(\widehat{\theta}) = 0$, so $\nu _ {n}(\widehat{\theta}) = -\sqrt{n}\nabla _ {\theta}\ell(\widehat{\theta}) = \overline{ℋ} _ {n}\sqrt{n}(\widehat{\theta} - \theta _ {0})$ while $\nu _ {n}(\theta _ {0}) = \sqrt{n}\bar{s} _ {n}(\theta _ {0})$. Inverting $\overline{ℋ} _ {n}$ on $E _ {n}$ gives $\sqrt{n}(\widehat{\theta} - \theta _ {0}) = \overline{ℋ} _ {n}^{-1}\sqrt{n}\bar{s} _ {n}(\theta _ {0}) + \overline{ℋ} _ {n}^{-1}(\nu _ {n}(\widehat{\theta}) - \nu _ {n}(\theta _ {0}))$. By `Theorem 7.7`, $\overline{ℋ} _ {n}^{-1} \xrightarrow{p} ℋ _ {\theta}^{-1}$; by `Theorem 8.5`, $\sqrt{n}\bar{s} _ {n}(\theta _ {0}) \xrightarrow{d} Z _ {S} \sim \mathrm{N}(0, ℐ _ {\theta})$; hence `Theorem 8.6` and `Theorem 8.7` yield $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} ℋ _ {\theta}^{-1}Z _ {S} \sim \mathrm{N}(0, ℋ _ {\theta}^{-1}ℐ _ {\theta}ℋ _ {\theta}^{-1}) = \mathrm{N}(0, ℐ _ {\theta}^{-1})$ by assumption 6. Omitting interiority (assumption 5) replaces the normal limit by projection of $Z \sim \mathrm{N}(0, ℐ _ {\theta}^{-1})$ onto the Bouligand tangent cone $T _ {\Theta}(\theta _ {0})$ in the $ℐ _ {\theta}$-inner product (Chernoff (1954, Theorem 2), van der Vaart (1998, Theorem 7.12), Andrews (1999, Theorem 3)): for $X _ {i} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(\theta _ {0}, 1)$ on $\Theta = [0, \infty)$ at $\theta _ {0} = 0$, $\widehat{\theta} = \max(\bar{X} _ {n}, 0)$ satisfies $\sqrt{n}(\widehat{\theta} - 0) \xrightarrow{d} \max(Z, 0)$ ($Z \sim \mathrm{N}(0, 1){}$), a censored half-normal distribution.

**Note.** The neighborhood and Hessian function are introduced immediately before the theorem. Section 10.13 also gives a classical Taylor sketch under different smoothness conditions. Section 10.13 Asymptotic Normality. Source passage: Ch_10/Ch_10.md, lines 846-863; manuscript p. 210-211.

**Note (references).** (1) Andrews, Donald W. K. (1999): “Estimation when a parameter is on a boundary,” *Econometrica*, 67, 1341-1383. · [DOI 10.1111/1468-0262.00082](https://doi.org/10.1111/1468-0262.00082) (2) Andrews, Donald W.K. (1994): “Empirical process methods in econometrics”, in *Handbook of Econometrics*, *Volume 4*, ch 37. Robert F. Engle and Daniel L. McFadden, eds., 2247-2294, Elsevier. · [DOI 10.1016/S1573-4412(05)80006-6](https://doi.org/10.1016/S1573-4412%2805%2980006-6) (3) Chernoff, Herman (1954): “On the distribution of the likelihood ratio,” *The Annals of Mathematical Statistics*, 25, 573-578. · [DOI 10.1214/aoms/1177728725](https://doi.org/10.1214/aoms/1177728725) (4) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (5) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (6) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L1584-L1638). Also: [`theorem_10_9`](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L637-L692)
