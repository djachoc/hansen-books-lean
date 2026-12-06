[Probability and Statistics: records](../README.md) / [`ch16`](../ch16.md) / part 1 of 3

### Definition (16.1 frequentist and Bayesian methods)

**Depends on:** none

**Statement.**
The statistical methods reviewed up to this point are called **classical** or **frequentist**. An alternative class of statistical methods are called **Bayesian**. Frequentist statistical theory takes the probability distribution and parameters as fixed unknowns. Bayesian statistical theory treats the parameters of the probability model as random variables and conducts inference on the parameters conditional on the observed sample. There are advantages and disadvantages to each approach.

**Note.** Section 16.1 Introduction. Source passage: Ch_16/Ch_16.md, lines 7-7; manuscript p. 316.

---

### Definition (16.2 Bayesian probability model)

**Depends on:** none

**Statement.**
Bayesian methods are applied in contexts of complete probability models. This means that the user has a probability model $f(x \mid \theta)$ for a random variable $X$ with parameter space $\theta \in \Theta$. In Bayesian analysis we assume that the model is correctly specified in the sense that the true distribution $f(x)$ is a member of this parametric family.

**Note (addendum).** Mathematical completion: In `Mathlib` / `StatLean` measure-theoretic terms, let $(𝒳, 𝒜, \mu)$ be a $\sigma$-finite sample space (such as Lebesgue measure on $ℝ^{d}$ or counting measure on a countable set) and $(\Theta, ℬ _ {\Theta})$ a measurable parameter space (typically a standard Borel subset of $ℝ^{k}$). Well-posedness of a Bayesian probability model requires that every sampling law $P _ {\theta}$ ($\theta \in \Theta$) be dominated by the common $\sigma$-finite reference measure $\mu$ with Radon-Nikodym density $f(\cdot \mid \theta) = dP _ {\theta}/d\mu \ge 0$ satisfying $\int _ {𝒳} f(x \mid \theta)\thinspace d\mu(x) = 1$ (`Theorem 2.3`), and that $(x, \theta) \mapsto f(x \mid \theta)$ be jointly $𝒜 \otimes ℬ _ {\Theta}$-measurable so that every section is measurable by Bass (2024, Lemma 11.1) and $\theta \mapsto P _ {\theta}$ defines a Markov kernel from $(\Theta, ℬ _ {\Theta})$ to $(𝒳, 𝒜)$ (conceptually motivated for exchangeable infinite sequences by de Finetti's representation theorem in Kallenberg (2005, Theorem 1.1)). Note that correct specification ($f(x) = f(x \mid \theta _ {0})$ $\mu$-almost everywhere for some true $\theta _ {0} \in \Theta$; `Definition 10.2`) is a frequentist data-generating hypothesis invoked in Sections 16.12 to 16.13, whereas finite-sample Bayesian conditioning requires only the joint probability measure on $𝒳^{n} \times \Theta$ (Kallenberg (2005, Theorem A5.1)), and under frequentist misspecification $\theta _ {0}$ is replaced by the KLIC-minimizing pseudo-true parameter of `Definition 10.12`.

**Note.** Section 16.2 Bayesian Probability Model. Source passage: Ch_16/Ch_16.md, lines 19-19; manuscript p. 317.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Kallenberg, Olav (2005): *Probabilistic Symmetries and Invariance Principles*, Springer. · [DOI 10.1007/0-387-28861-9](https://doi.org/10.1007/0-387-28861-9) · [ISBN 978-0-387-25115-8](https://openlibrary.org/isbn/9780387251158)

---

### Definition (16.2 prior)

**Depends on:** Definition (16.2 Bayesian probability model)

**Statement.**
A key feature of Bayesian inference is that the parameter $\theta$ is treated as random. A way to think about this is that anything unknown (e.g. a parameter) is random until the uncertainty is resolved. To do so, it is necessary that the user specify a probability density $\pi(\theta)$ for $\theta$ called a **prior**. This is the distribution of $\theta$ before the data are observed. The prior should have support equal to $\Theta$. Otherwise if the support of $\pi(\theta)$ is a strict subset of $\Theta$ this is equivalent to restricting $\theta$ to that subset.

**Note (addendum).** Mathematical completion: Equipping $(\Theta, ℬ _ {\Theta})$ with a $\sigma$-finite reference measure $\nu _ {\Theta}$ (typically Lebesgue measure on $\Theta \subseteq ℝ^{k}$), a proper prior density is a $ℬ _ {\Theta}$-measurable function $\pi : \Theta \to [0, \infty)$ satisfying $\int _ {\Theta} \pi(\theta)\thinspace d\nu _ {\Theta}(\theta) = 1$ (`Theorem 2.3`), inducing the prior probability measure $\Pi(B) = \int _ {B} \pi(\theta)\thinspace d\nu _ {\Theta}(\theta)$ ($B \in ℬ _ {\Theta}$). When $\Theta$ is a second-countable topological space and $\nu _ {\Theta}$ charges every nonempty open subset of $\Theta$, the topological support $\mathop{\mathrm{supp}}\nolimits(\Pi) = \lbrace\theta \in \Theta : \Pi(U) \gt 0 \text{ for every open } U \ni \theta\rbrace$ equals $\overline{\lbrace\theta \in \Theta : \pi(\theta) \gt 0\rbrace}$ when $\pi$ is continuous. By Doob's martingale consistency theorem (van der Vaart (1998, Theorem 10.10)), posterior consistency holds at $\Pi$-almost every $\theta _ {0} \in \Theta$ under point identification, whereas if $\theta _ {0} \notin \mathop{\mathrm{supp}}\nolimits(\Pi)$ the posterior assigns zero mass to a neighborhood of $\theta _ {0}$ for every $n$; moreover, $\mathop{\mathrm{supp}}\nolimits(\Pi) = \Theta$ still permits $\pi(\theta _ {0}) = 0$ at isolated interior points (for example, $\pi(\theta) = \frac{3}{2}\theta^{2}$ on $\Theta = [-1, 1]$ at $\theta _ {0} = 0$), whereas large-sample posterior normality in `Theorem 16.2` (van der Vaart (1998, Theorem 10.1)) requires strict positivity $\pi(\theta _ {0}) \gt 0$.

**Note.** Section 16.2 Bayesian Probability Model. Source passage: Ch_16/Ch_16.md, lines 21-21; manuscript p. 317.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition (16.2 approaches to prior selection)

**Depends on:** Definition (16.2 prior)

**Statement.**
The choice of prior distribution is a critically important step in Bayesian analysis. There are more than one approach for the selection of a prior, including the subjectivist, the objectivist, and for shrinkage.
The **subjectivist** approach states that the prior should reflect the user’s prior beliefs about the parameter. Effectively the prior should summarize the current state of knowledge. In this case the goal of estimation and inference is to use the current data set to improve the state of knowledge. This approach is useful for personal use, business decisions, and policy decisions where the state of knowledge is well articulated. However it is less clear if it has a role for scientific discourse where the researcher and reader may have different prior beliefs.
The **objectivist** approach states that the prior should be non-informative about the parameter. The goal of estimation and inference is to learn what this data set tells us about the world. This is a scientific approach. A challenge is that there are multiple ways to describe a prior as non-informative.
The **shrinkage** approach uses the prior as a tool to regularize estimation and improve estimation precision. For shrinkage, the prior is selected similar to the restrictions used in Stein-Rule estimation. An advantage of Bayesian shrinkage is that it can be flexibly applied outside the narrow confines of Stein-Rule estimation theory. A disadvantage is that there are no guidelines for selecting the degree of shrinkage.

**Note (addendum).** Mathematical completion: Two mathematical qualifications underlie these three prior classes: (1) *Reparameterization and non-informative priors*: a flat Lebesgue prior $\pi _ {\theta}(\theta) \propto 1$ on $\Theta \subseteq ℝ^{k}$ is not invariant under smooth nonlinear bijections $\psi = h(\theta)$ because `Theorem 4.24` (`Theorem 2.4` for $k = 1$) introduces the Jacobian factor $\pi _ {\psi}(\psi) = \pi _ {\theta}(h^{-1}(\psi))\vert\det(\partial h^{-1}(\psi)/\partial\psi^{\prime})\vert$, whereas Jeffreys (1946)'s prior $\pi _ {J}(\theta) \propto (\det ℐ _ {\theta}(\theta))^{1/2}$ (`Definition 10.6`; Robert and Casella (2004, Section 1.2)) is invariant under $C^{1}$ diffeomorphisms since $ℐ _ {\psi}(\psi) = 𝑱(\psi)^{\prime}ℐ _ {\theta}(h^{-1}(\psi))𝑱(\psi)$ with $𝑱(\psi) = \partial h^{-1}(\psi)/\partial\psi^{\prime}$, though on unbounded parameter spaces both flat and Jeffreys priors are typically improper ($\int _ {\Theta} \pi(\theta)\thinspace d\theta = \infty$). (2) *Shrinkage priors and penalized estimation*: in the normal linear model $𝒀 \mid 𝑿, \beta \sim \mathrm{N}(𝑿\beta, \sigma^{2}𝑰 _ {n})$ ($\beta \in ℝ^{k}$), an isotropic Gaussian shrinkage prior $\beta \sim \mathrm{N}(0, \tau^{2}𝑰 _ {k})$ (${\tau \gt 0}$) has negative log-posterior $\frac{1}{2\sigma^{2}}(\Vert 𝒀 - 𝑿\beta\Vert^{2} + \lambda\Vert\beta\Vert^{2}) + \text{const}$ with $\lambda = \sigma^{2}/\tau^{2}$, so both its posterior mean and maximum a posteriori (MAP) mode coincide exactly with ridge regression $\widehat{\beta} _ {\mathrm{ridge}} = (𝑿^{\prime}𝑿 + \lambda 𝑰 _ {k})^{-1}𝑿^{\prime}𝒀$ (companion `hansen_2022_econometrics :: Definition (29.5 ridge regression estimator)` and `hansen_2022_econometrics :: Result (29.5 ridge as penalized least squares)`), while an i.i.d. Laplace prior $\pi(\beta) \propto \exp(-\frac{\lambda}{2\sigma^{2}}\Vert\beta\Vert _ {1})$ yields MAP mode equal to the Lasso (companion `hansen_2022_econometrics :: Definition (29.8 Lasso estimator)`), empirical Bayes plug-in estimation of $\tau^{2}$ recovers Stein-Rule and James-Stein shrinkage (`Definition (15.3 Stein-Rule estimators)`, `Definition (15.4 James-Stein estimator)`, companion `hansen_2022_econometrics :: Definition (28.19 Stein-Rule estimator)`), and hierarchical spike-and-slab normal mixture priors perform Bayesian variable selection (Koop and Korobilis (2016), Section 2.1).

**Note.** Section 16.2 Bayesian Probability Model. Source passage: Ch_16/Ch_16.md, lines 23-26; manuscript p. 317.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Jeffreys, Harold (1946): “An invariant form for the prior probability in estimation problems,” *Proceedings of the Royal Society of London, Series A*, 186, 453-461. · [DOI 10.1098/rspa.1946.0056](https://doi.org/10.1098/rspa.1946.0056) (3) Koop, G. and Korobilis, D. (2016). "Model uncertainty in Panel Vector Autoregressive models." European Economic Review 81, 115–131. · [DOI 10.1016/j.euroecorev.2015.09.006](https://doi.org/10.1016/j.euroecorev.2015.09.006) (4) Robert, C. P. and G. Casella (2004). "Monte Carlo Statistical Methods." 2nd ed. Springer Texts in Statistics. Springer, New York. · [DOI 10.1007/978-1-4757-4145-2](https://doi.org/10.1007/978-1-4757-4145-2) · ISBN 978-1-4419-1939-7 (softcover reprint of the hardcover 2nd edition)

---

### Definition (16.2 marginal density)

**Depends on:** Definition (16.2 prior)

**Statement.**
The joint density of $X$ and $\theta$ is

$$
    f(x, \theta)=f(x \mid \theta) \pi(\theta) .
$$

This is a standard factorization of a joint density into the product of a conditional $f(x \mid \theta)$ and marginal $\pi(\theta)$. The implied **marginal density** of $X$ is obtained by integrating over $\theta$

$$
    m(x)=\int _ {\Theta} f(x, \theta) d \theta.
$$

The joint distribution for $n$ independent draws $X=\left(X _ {1}, \ldots, X _ {n}\right)$ from $f(x \mid \theta)$ is

$$
    L _ {n}(x \mid \theta)=\prod _ {i=1}^{n} f\left(x _ {i} \mid \theta\right)
$$

where $x=\left(x _ {1}, \ldots, x _ {n}\right)$. The joint density of $X$ and $\theta$ is

$$
    f(x, \theta)=L _ {n}(x \mid \theta) \pi(\theta) .
$$

The marginal density of $X$ is

$$
    m(x)=\int _ {\Theta} f(x, \theta) d \theta=\int _ {\Theta} L _ {n}(x \mid \theta) \pi(\theta) d \theta.
$$

**Note (addendum).** Mathematical completion: Let $(𝒳, 𝒜, \mu)$ and $(\Theta, ℬ _ {\Theta}, \nu _ {\Theta})$ be $\sigma$-finite measure spaces, suppose $(x _ {i}, \theta) \mapsto f(x _ {i} \mid \theta) \ge 0$ is $𝒜 \otimes ℬ _ {\Theta}$-measurable with $\int _ {𝒳} f(u \mid \theta)\thinspace d\mu(u) = 1$ for all $\theta \in \Theta$, and let $\pi : \Theta \to [0, \infty)$ be a $ℬ _ {\Theta}$-measurable proper prior density ($\int _ {\Theta} \pi(\theta)\thinspace d\nu _ {\Theta}(\theta) = 1$). For $n \ge 1$ conditionally independent draws on $(𝒳^{n}, 𝒜^{\otimes n}, \mu^{\otimes n})$, $(x, \theta) \mapsto L _ {n}(x \mid \theta)\pi(\theta) = (\prod _ {i=1}^{n} f(x _ {i} \mid \theta))\pi(\theta)$ is $𝒜^{\otimes n} \otimes ℬ _ {\Theta}$-measurable and nonnegative, so by the Fubini-Tonelli theorem (Bass (2024, Theorem 11.3)), $x \mapsto m(x) = \int _ {\Theta} L _ {n}(x \mid \theta)\pi(\theta)\thinspace d\nu _ {\Theta}(\theta) \in [0, \infty]$ is $𝒜^{\otimes n}$-measurable (Bass (2024, Proposition 11.2)) and satisfies $\int _ {𝒳^{n}} m(x)\thinspace d\mu^{\otimes n}(x) = \int _ {\Theta} (\prod _ {i=1}^{n} \int _ {𝒳} f(x _ {i} \mid \theta)\thinspace d\mu(x _ {i}))\pi(\theta)\thinspace d\nu _ {\Theta}(\theta) = \int _ {\Theta} \pi(\theta)\thinspace d\nu _ {\Theta}(\theta) = 1$. Hence $m$ is a valid probability density for $X$ with respect to $\mu^{\otimes n}$ (`Theorem 2.3`), $m(x) \lt \infty$ holds $\mu^{\otimes n}$-almost everywhere, and under the marginal law $dP _ {X} = m\thinspace d\mu^{\otimes n}$ we have $P _ {X}(\lbrace x \in 𝒳^{n} : m(x) = 0\rbrace) = \int _ {\lbrace m=0\rbrace} m\thinspace d\mu^{\otimes n} = 0$, proving $0 \lt m(X) \lt \infty$ $P _ {X}$-almost surely (and consequently $P _ {\theta}^{\otimes n}$-almost surely for $\Pi$-almost every $\theta \in \Theta$).

**Note.** Section 16.2 Bayesian Probability Model. Source passage: Ch_16/Ch_16.md, lines 28-38, 42-58; manuscript p. 317-318.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Definition (16.3 marginal likelihood)

**Depends on:** Definition (16.2 marginal density)

**Statement.**
The user has a random sample of size $n$. The maintained assumption is that the observations are i.i.d. draws from the model $f(x \mid \theta)$ for some $\theta$. The joint conditional density $L _ {n}(x \mid \theta)$ evaluated at the observations $X$ is the likelihood function $L _ {n}(X \mid \theta)=L _ {n}(\theta)$. The marginal density $m(x)$ evaluated at the observations $X$ is called the **marginal likelihood** $m(X)$.

**Note (addendum).** Mathematical completion: The marginal likelihood $m(X) = \int _ {\Theta} L _ {n}(X \mid \theta)\pi(\theta)\thinspace d\nu _ {\Theta}(\theta)$ (denoted $p(Y)$ in companion `hansen_2022_econometrics :: Definition (28.3 Schwarz Criterion and marginal likelihood)`) plays two distinct roles: (1) across competing models (Section 16.11), $m _ {j}(X)$ is the model evidence whose Laplace expansion yields the Schwarz Criterion / BIC (`hansen_2022_econometrics :: Theorem 28.1` and `hansen_2022_econometrics :: Result (28.3 BIC as approximate Bayes model selection)`); and (2) within a single model when $m(X) \in (0, \infty)$ lacks a closed form, Markov chain Monte Carlo (MCMC) algorithms sample $\Pi(d\theta \mid X) = \pi(\theta \mid X)\thinspace d\nu _ {\Theta}(\theta)$ without computing $m(X)$ because $m(X)$ cancels in the Metropolis-Hastings acceptance probability $\alpha(\theta, \theta^{\prime}) = \min\lbrace\frac{L _ {n}(X \mid \theta^{\prime})\pi(\theta^{\prime})q(\theta^{\prime}, \theta)}{L _ {n}(X \mid \theta)\pi(\theta)q(\theta, \theta^{\prime})}, 1\rbrace$ for proposal density $q(\theta, \theta^{\prime})$ (setting $\alpha(\theta, \theta^{\prime}) = 1$ if the denominator vanishes): the off-diagonal transition density $p(\theta, \theta^{\prime}) = q(\theta, \theta^{\prime})\alpha(\theta, \theta^{\prime})$ ($\theta \ne \theta^{\prime}$) satisfies exact detailed balance (reversibility) $\pi(\theta \mid X)p(\theta, \theta^{\prime}) = m(X)^{-1}\min\lbrace L _ {n}(X \mid \theta)\pi(\theta)q(\theta, \theta^{\prime}), L _ {n}(X \mid \theta^{\prime})\pi(\theta^{\prime})q(\theta^{\prime}, \theta)\rbrace = \pi(\theta^{\prime} \mid X)p(\theta^{\prime}, \theta)$, so with holding probability $r(\theta) = 1 - \int _ {\Theta} p(\theta, u)\thinspace d\nu _ {\Theta}(u)$ and kernel $P(\theta, d\theta^{\prime}) = p(\theta, \theta^{\prime})\thinspace d\nu _ {\Theta}(\theta^{\prime}) + r(\theta)\delta _ {\theta}(d\theta^{\prime})$, Fubini-Tonelli (Bass (2024, Theorem 11.3)) gives $\int _ {\Theta} P(\theta, B)\Pi(d\theta \mid X) = \int _ {B} (\int _ {\Theta} p(\theta^{\prime}, \theta)\thinspace d\nu _ {\Theta}(\theta))\pi(\theta^{\prime} \mid X)\thinspace d\nu _ {\Theta}(\theta^{\prime}) + \int _ {B} r(\theta)\pi(\theta \mid X)\thinspace d\nu _ {\Theta}(\theta) = \Pi(B \mid X)$ for all $B \in ℬ _ {\Theta}$ (Robert and Casella (2004, Theorem 7.2); Tierney (1994, Section 2.3.1)), while deterministic-scan Gibbs sampling draws coordinate blocks from full conditionals as unit-acceptance Metropolis-Hastings steps (Robert and Casella (2004, Theorem 10.6); Robert and Casella (2004, Theorem 10.13); Tierney (1994, Section 2.2)) and slice sampling augments $\theta$ with a uniform vertical slice (Neal (2003, Section 3)); under $\Pi(\cdot \mid X)$-irreducibility and aperiodicity, $P$ is Harris recurrent and ergodic posterior averages converge almost surely to posterior expectations by Tierney (1994, Corollary 2), Tierney (1994, Theorem 1), and Tierney (1994, Theorem 3) (cf. Robert and Casella (2004, Lemma 7.3)).

**Note.** Section 16.3 Posterior Density. Source passage: Ch_16/Ch_16.md, lines 64-64; manuscript p. 318.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Neal, R. M. (2003). "Slice sampling." The Annals of Statistics 31(3), 705–741 (the article; 705–767 with the discussions and the rejoinder). · [DOI 10.1214/aos/1056562461](https://doi.org/10.1214/aos/1056562461) (4) Robert, C. P. and G. Casella (2004). "Monte Carlo Statistical Methods." 2nd ed. Springer Texts in Statistics. Springer, New York. · [DOI 10.1007/978-1-4757-4145-2](https://doi.org/10.1007/978-1-4757-4145-2) · ISBN 978-1-4419-1939-7 (softcover reprint of the hardcover 2nd edition) (5) Tierney, L. (1994). "Markov chains for exploring posterior distributions." The Annals of Statistics 22(4), 1701–1728. · [DOI 10.1214/aos/1176325750](https://doi.org/10.1214/aos/1176325750)

---

### Definition (16.3 posterior density)

**Depends on:** Definition (16.2 prior), Definition (16.3 marginal likelihood)

**Statement.**
Bayes Rule states that the conditional density of the parameters given $X=x$ is

$$
    \pi(\theta \mid x)=\frac{f(x, \theta)}{\int _ {\Theta} f(x, \theta) d \theta}=\frac{L _ {n}(x \mid \theta) \pi(\theta)}{m(x)} .
$$

This is conditional on $X=x$. Because of this many authors describe Bayesian analysis as treating the data as fixed. This is not quite right but if it helps the intuition that’s okay. The correct statement is that Bayesian analysis is conditional on the data.

Evaluated at the observations $X$ this conditional density is called the **posterior density** of $\theta$, or more simply the **posterior**.

$$
    \pi(\theta \mid X)=\frac{f(X, \theta)}{\int _ {\Theta} f(X, \theta) d \theta}=\frac{L _ {n}(X \mid \theta) \pi(\theta)}{m(X)} .
$$

The labels “prior” and “posterior” convey that the prior $\pi(\theta)$ is the distribution for $\theta$ before observing the data, and the posterior $\pi(\theta \mid X)$ is the distribution for $\theta$ after observing the data.

**Note (addendum).** Mathematical completion: Under the joint measurability and proper-prior hypotheses of `Definition (16.2 marginal density)`, Bayes' formula (`Theorem 4.4`) gives a valid probability density $\pi(\theta \mid x) = L _ {n}(x \mid \theta)\pi(\theta)/m(x)$ on $(\Theta, ℬ _ {\Theta}, \nu _ {\Theta})$ for every $x \in E := \lbrace x \in 𝒳^{n} : 0 \lt m(x) \lt \infty\rbrace$, where $P _ {X}(E) = 1$ by Bass (2024, Theorem 11.3); setting $\pi(\cdot \mid x) := \pi(\cdot)$ for $x \notin E$ constructs a globally defined Markov kernel / regular conditional distribution of $\theta$ given $X$ on standard Borel $\Theta$ (Kallenberg (2005, Theorem A5.1)). By contrast, when $\pi : \Theta \to [0, \infty)$ is an improper $\sigma$-finite prior ($\int _ {\Theta} \pi(\theta)\thinspace d\nu _ {\Theta}(\theta) = \infty$; Robert and Casella (2004, Section 1.2)), Tonelli's theorem no longer forces $m(x) \lt \infty$, so posterior propriety $0 \lt m(x) \lt \infty$ is a nontrivial sample-size-dependent integrability condition: (a) for Bernoulli sampling on $\Theta = (0, 1)$ under Haldane's prior $\pi(p) = p^{-1}(1-p)^{-1}$, $m(X) = \int _ {0}^{1} p^{S _ {n}-1}(1-p)^{n-S _ {n}-1}\thinspace dp \lt \infty$ holds if and only if $1 \le S _ {n} \le n - 1$ (impossible for $n = 1$), whereas Jeffreys's prior $\pi(p) \propto p^{-1/2}(1-p)^{-1/2}$ is proper $\mathop{\mathrm{beta}}\nolimits(1/2, 1/2)$ for all $n \ge 0$; (b) for $\mathrm{N}(\mu, \nu^{-1})$ with known ${\nu \gt 0}$ and flat prior $\pi(\mu) = 1$ on $ℝ$, $0 \lt m(X) \lt \infty$ holds if and only if $n \ge 1$, giving $\mu \mid X \sim \mathrm{N}(\bar{X} _ {n}, (n\nu)^{-1})$; and (c) for $\mathrm{N}(\mu, \sigma^{2})$ with unknown $(\mu, \sigma^{2})$ under Jeffreys's location-scale prior $\pi(\mu, \sigma^{2}) \propto \sigma^{-2}$ (equivalently $\pi(\mu, \nu) \propto \nu^{-1}$ on $ℝ \times (0, \infty){}$), $n = 1$ yields $m(X _ {1}) = \int _ {0}^{\infty} (2\pi)^{-1/2}\nu^{-1/2}(\int _ {-\infty}^{\infty} e^{-\nu(X _ {1}-\mu)^{2}/2}\thinspace d\mu)\thinspace d\nu = \int _ {0}^{\infty} \nu^{-1}\thinspace d\nu = \infty$ (improper!), whereas for $n \ge 2$ with $s^{2} = (n-1)^{-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} \gt 0$ ($P _ {\mu,\sigma^{2}}$-a.s.), $m(X) = (2\pi)^{-(n-1)/2}n^{-1/2}\Gamma(\frac{n-1}{2})(\frac{1}{2}(n-1)s^{2})^{-(n-1)/2} \in (0, \infty)$ is proper. Moreover, even if all full conditional densities are proper, an improper joint posterior ($m(x) = \infty$) renders any Gibbs sampler non-positive-recurrent (Hobert and Casella (1996); Robert and Casella (2004, Result (a Gibbs sampler for an improper posterior is not positive recurrent))).

**Note.** Section 16.3 Posterior Density. Source passage: Ch_16/Ch_16.md, lines 66-80; manuscript p. 318.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hobert, James P. and George Casella (1996): “The effect of improper priors on Gibbs sampling in hierarchical linear mixed models,” *Journal of the American Statistical Association*, 91, 1461-1473. · [DOI 10.1080/01621459.1996.10476714](https://doi.org/10.1080/01621459.1996.10476714) (3) Kallenberg, Olav (2005): *Probabilistic Symmetries and Invariance Principles*, Springer. · [DOI 10.1007/0-387-28861-9](https://doi.org/10.1007/0-387-28861-9) · [ISBN 978-0-387-25115-8](https://openlibrary.org/isbn/9780387251158) (4) Robert, C. P. and G. Casella (2004). "Monte Carlo Statistical Methods." 2nd ed. Springer Texts in Statistics. Springer, New York. · [DOI 10.1007/978-1-4757-4145-2](https://doi.org/10.1007/978-1-4757-4145-2) · ISBN 978-1-4419-1939-7 (softcover reprint of the hardcover 2nd edition)

---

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

---

### Definition (16.4 Bayes Risk)

**Depends on:** Definition (16.3 posterior density)

**Statement.**
One way to justify this choice of estimator is as follows. Let $\ell(T, \theta)$ denote the loss associated by using the estimator $T=T(X)$ when $\theta$ is the truth. You can think of this as the cost (lost profit, lost utility) induced by using $T$ instead of $\theta$. The **Bayes Risk** of an estimator $T$ is the expected loss calculated using the posterior density $\pi(\theta \mid X)$. This is

$$
    R(T \mid X)=\int _ {\Theta} \ell(T, \theta) \pi(\theta \mid X) d \theta.
$$

This is the average loss weighted by the posterior.

Given a loss function $\ell(T, \theta)$ the optimal Bayes estimator is the one which minimizes the Bayes Risk. In principle this means that a user can tailor a specialized estimator for a situation where a loss function is well-specified by the economic problem. In practice, however, it is can be difficult to find the estimator $T$ which minimizes the Bayes Risk outside a few well-known loss functions.

**Note (addendum).** Mathematical completion: In statistical decision theory (Lehmann and Casella (1998, Chapter 4)), $R(T \mid x) = \int _ {\Theta} \ell(T(x), \theta)\pi(\theta \mid x)\thinspace d\nu _ {\Theta}(\theta)$ is the posterior expected loss (conditional Bayes risk) at realization $X = x$, whereas the integrated Bayes risk of a measurable estimator $T : 𝒳^{n} \to 𝒟$ is $r(\pi, T) := \int _ {\Theta} R _ {\theta}(T)\pi(\theta)\thinspace d\nu _ {\Theta}(\theta)$ with frequentist risk $R _ {\theta}(T) = \int _ {𝒳^{n}} \ell(T(x), \theta)L _ {n}(x \mid \theta)\thinspace d\mu^{\otimes n}(x)$. To reduce integrated Bayes risk minimization to pointwise minimization of $R(d \mid x)$ for each $x$, assume $(𝒳^{n}, 𝒜^{\otimes n}, \mu^{\otimes n})$ and $(\Theta, ℬ _ {\Theta}, \nu _ {\Theta})$ are $\sigma$-finite, $(d, \theta) \mapsto \ell(d, \theta) \in [0, \infty]$ is $ℬ _ {𝒟} \otimes ℬ _ {\Theta}$-measurable and nonnegative (or $(x, \theta) \mapsto \ell(T(x), \theta)L _ {n}(x \mid \theta)\pi(\theta)$ is jointly integrable; note Fubini's theorem can fail without integrability or joint measurability as in Bass (2024, Example 11.4) and Bass (2024, Example 11.5)), and $T$ is $(𝒜^{\otimes n}, ℬ _ {𝒟})$-measurable. Then $(x, \theta) \mapsto \ell(T(x), \theta)L _ {n}(x \mid \theta)\pi(\theta) \ge 0$ is $𝒜^{\otimes n} \otimes ℬ _ {\Theta}$-measurable, so the Fubini-Tonelli theorem (Bass (2024, Theorem 11.3)) swaps the prior and sample integrals: $r(\pi, T) = \int _ {𝒳^{n}} (\int _ {\Theta} \ell(T(x), \theta)L _ {n}(x \mid \theta)\pi(\theta)\thinspace d\nu _ {\Theta}(\theta))\thinspace d\mu^{\otimes n}(x) = \int _ {\lbrace0 \lt m \lt \infty\rbrace} R(T(x) \mid x)m(x)\thinspace d\mu^{\otimes n}(x) = 𝔼[R(T(X) \mid X)]$ (valid even for improper $\sigma$-finite priors, provided $m(x) \lt \infty$ for $\mu^{\otimes n}$-almost every $x$). Consequently, if a measurable rule $T^{\ast}(x)$ satisfies $R(T^{\ast}(x) \mid x) = \inf _ {d \in 𝒟} R(d \mid x)$ for $P _ {X}$-almost every $x$, monotonicity of integration yields $r(\pi, T^{\ast}) \le r(\pi, T)$ for every measurable estimator $T$. Note also that taking local ${0}\text{-}{1}$ ball loss $\ell _ {\varepsilon}(d, \theta) = \mathbb{1}\lbrace\Vert d - \theta\Vert \gt \varepsilon\rbrace$ on $ℝ^{k}$ gives $\varepsilon^{-k}(1 - R _ {\varepsilon}(d \mid x)) \to V _ {k}\pi(d \mid x)$ as ${\varepsilon \downarrow 0}$ ($V _ {k}$ the unit-ball volume) when $\pi(\cdot \mid x)$ is continuous, motivating the maximum a posteriori (MAP) mode $\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} \pi(\theta \mid x)$.

**Note.** Section 16.4 Bayesian Estimation. Source passage: Ch_16/Ch_16.md, lines 95-103; manuscript p. 318-319.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854)

---

### Result (16.4 optimality under quadratic loss)

**Depends on:** Definition (16.4 Bayes Risk), Definition (16.4 Bayes estimator and posterior mean)

**Regime.** Posterior expected loss conditional on the observations, with quadratic loss and no additional sampling or moment condition stated.

**Delivers.** The posterior mean minimizes posterior expected quadratic loss.

**Statement.**
The most common choice for the loss is quadratic

$$
    \ell(T, \theta)=(T-\theta)^{\prime}(T-\theta) .
$$

Thus the posterior mean minimizes the Bayes Risk under quadratic loss.

**Proof.**
In this case the Bayes Risk is

$$
    \begin{aligned}
    R(T \mid X) & =\int _ {\Theta}(T-\theta)^{\prime}(T-\theta) \pi(\theta \mid X) d \theta. \cr
    & =T^{\prime} T \int _ {\Theta} \pi(\theta \mid X) d \theta-2 T^{\prime} \int _ {\Theta} \pi(\theta \mid X) d \theta+\int _ {\Theta} \theta^{\prime} \theta \pi(\theta \mid X) d \theta \cr
    & =T^{\prime} T-2 T^{\prime} \widehat{\theta} _ {\text {Bayes }}+\widehat{\mu} _ {2}
    \end{aligned}
$$

where $\widehat{\theta} _ {\text {Bayes }}$ is the posterior mean and $\widehat{\mu} _ {2}=\int _ {\Theta} \theta^{\prime} \theta \pi(\theta \mid X) d \theta$. This risk is linear-quadratic in $T$. The F.O.C. for minimization is $0=2 T-2 \widehat{\theta} _ {\text {Bayes }}$ which implies $T=\widehat{\theta} _ {\text {Bayes }}$.

**Note (printed slip).** In the expansion of $R(T\mid X)$, the cross term prints $-2T'\int _ {\Theta}\pi(\theta\mid X)\thinspace d\theta$; read $-2T'\int _ {\Theta}\theta\pi(\theta\mid X)\thinspace d\theta$, as used on the next line to obtain $-2T'\widehat{\theta} _ {\mathrm{Bayes}}$.

**Note (addendum).** Mathematical completion: Requires $0 \lt m(X) \lt \infty$ and finite posterior second moment $\widehat{\mu} _ {2} = 𝔼[\Vert\theta\Vert^{2} \mid X] = \int _ {\Theta} \theta^{\prime}\theta\pi(\theta \mid X)\thinspace d\nu _ {\Theta}(\theta) \lt \infty$ (which implies $𝔼[\Vert\theta\Vert \mid X] \le (𝔼[\Vert\theta\Vert^{2} \mid X])^{1/2} \lt \infty$ by `Theorem 2.11`, so $\widehat{\theta} _ {\mathrm{Bayes}} \in ℝ^{k}$ is finite, assuming action space $ℝ^{k}$ or convex $\Theta$ so $\widehat{\theta} _ {\mathrm{Bayes}} \in \Theta$). Without $𝔼[\Vert\theta\Vert^{2} \mid X] \lt \infty$, splitting the integral into three finite terms is invalid and the minimization becomes trivial (all posterior risks equal $+\infty$, so uniqueness fails): if scalar $\theta \mid X \sim t _ {2}$ (`Definition (3.14 Student t distribution)`), $\widehat{\theta} _ {\mathrm{Bayes}} = 0$ is finite because $𝔼[\vert\theta\vert \mid X] \lt \infty$, yet $\theta^{2} \le 2(T - \theta)^{2} + 2T^{2}$ forces $R(T \mid X) = +\infty$ for every $T \in ℝ$. When $𝔼[\Vert\theta\Vert^{2} \mid X] \lt \infty$, completing the square around $\widehat{\theta} _ {\mathrm{Bayes}}$ avoids matrix calculus and proves unique global optimality directly under weighted quadratic loss $\ell _ {𝑾}(T, \theta) = (T - \theta)^{\prime}𝑾(T - \theta)$ for any symmetric positive definite matrix $𝑾 \gt 0$ (recovering $𝑾 = 𝑰 _ {k}$ as a special case; cf. `Definition (15.2 weighted mean squared error)`): writing $T - \theta = (T - \widehat{\theta} _ {\mathrm{Bayes}}) - (\theta - \widehat{\theta} _ {\mathrm{Bayes}})$ and using $𝔼[\theta - \widehat{\theta} _ {\mathrm{Bayes}} \mid X] = 0$ (by linearity in Bass (2024, Theorem 7.4)), the cross term $2(T - \widehat{\theta} _ {\mathrm{Bayes}})^{\prime}𝑾𝔼[\theta - \widehat{\theta} _ {\mathrm{Bayes}} \mid X]$ vanishes, leaving $R _ {𝑾}(T \mid X) = (T - \widehat{\theta} _ {\mathrm{Bayes}})^{\prime}𝑾(T - \widehat{\theta} _ {\mathrm{Bayes}}) + \mathop{\mathrm{tr}}\nolimits(𝑾\mathop{\mathrm{var}}\nolimits[\theta \mid X]) \ge \mathop{\mathrm{tr}}\nolimits(𝑾\mathop{\mathrm{var}}\nolimits[\theta \mid X])$, with equality if and only if $T = \widehat{\theta} _ {\mathrm{Bayes}}$ by Horn and Johnson (2012, Observation 7.1.6); if $𝔼 _ {\pi}[\Vert\theta\Vert^{2}] \lt \infty$ under a proper prior, `Definition (16.4 Bayes Risk)` (via Bass (2024, Theorem 11.3)) implies $\widehat{\theta} _ {\mathrm{Bayes}}(X)$ uniquely (up to $P _ {X}$-null sets) minimizes integrated Bayes risk $r(\pi, T)$ over all measurable estimators.

**Note.** The intervening display expands the risk and the paragraph below it gives the first-order condition. Section 16.4 Bayesian Estimation. Source passage: Ch_16/Ch_16.md, lines 105-109, 122-122; proof lines 111-121; manuscript p. 319.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/DecisionAndNormalGamma.lean#L76-L97). Also: [`result_16_4_optimality_quadratic_loss_lintegral`](../../../lean/Hansen_PSE/Ch16/DecisionAndNormalGamma.lean#L99-L131), [`result_16_4_optimality_quadratic_loss_bayesEstimator`](../../../lean/Hansen_PSE/Ch16/DecisionAndNormalGamma.lean#L133-L142)

---

### Definition (16.5 parametric prior)

**Depends on:** Definition (16.2 prior)

**Statement.**
It is typical to specify the prior density $\pi(\theta \mid \alpha)$ as a parametric distribution on $\Theta$. A parametric prior depends on a parameter vector $\alpha$ which is used to control the shape (centering and spread) of the prior. The prior density is typically selected from a standard parametric family.

Choices for the prior parametric family will be partly determined by the parameter space $\Theta$.

1. Probabilities (such as $p$ in a Bernoulli model) lie in [0, 1] so need a distribution constrained to that interval. The Beta distribution is a natural choice.
2. Variances lie in $ℝ _ {+}$ so need a distribution on the positive real line. The gamma or inverse-gamma are natural choices.
3. The mean $\mu$ from a normal distribution is unconstrained so needs an unconstrained distribution. The normal is a typical choice.

Given a parametric prior $\pi(\theta \mid \alpha)$ the user needs to select the prior parameters $\alpha$. When selecting the prior parameters it is useful to think about centering and spread.

**Note (addendum).** Mathematical completion: Precise parameter-space domains are required for proper normalized Lebesgue densities: in `Definition (3.20 beta distribution and beta function)`, $\mathop{\mathrm{beta}}\nolimits(\alpha, \beta)$ requires ${\alpha \gt 0}$ and ${\beta \gt 0}$ on the open unit interval $\Theta = (0, 1)$ when ${\alpha \lt 1}$ or ${\beta \lt 1}$ (where $p^{\alpha - 1}(1 - p)^{\beta - 1} \to \infty$ at the boundary, although endpoints have Lebesgue measure ${0}$), and in `Definition (3.17 gamma distribution)`, $ℝ _ {+}$ must be read as the strictly positive half-line $(0, \infty)$ (excluding ${0}$ so variance or precision parameters in `Definition (16.9 normal precision)` are nondegenerate) with strictly positive shape ${\alpha \gt 0}$ and rate ${\beta \gt 0}$.

**Note.** Section 16.5 Parametric Priors. Source passage: Ch_16/Ch_16.md, lines 142-150; manuscript p. 319-320.

---

### Definition (16.6 normal-gamma distribution)

**Depends on:** none

**Statement.**
The following hierarchical distribution is widely used in the Bayesian analysis of the normal sampling model.

$$
    \begin{gathered}
    X \mid \nu \sim \mathrm{\nobreakspace N}(\mu, 1 /(\lambda \nu)) \cr
    \nu \sim \mathop{\mathrm{gamma}}\nolimits(\alpha, \beta)
    \end{gathered}
$$

with parameters $(\mu, \lambda, \alpha, \beta)$. We write it as $(X, \nu) \sim \mathop{\mathrm{NormalGamma}}\nolimits(\mu, \lambda, \alpha, \beta)$.

The joint density of $(X, \nu)$ is

$$
    f(x, \nu \mid \mu, \lambda, \alpha, \beta)=\frac{\lambda^{1 / 2} \beta^{\alpha}}{\sqrt{2 \pi}} \nu^{\alpha-1 / 2} \exp (-\nu \beta) \exp \left(-\frac{\lambda \nu(X-\mu)^{2}}{2}\right) .
$$

**Note (printed slip).** The exponent prints uppercase $X$ where the density argument is lowercase $x$.

**Note (addendum).** The printed joint density has prefactor $\lambda^{1/2}\beta^\alpha/\sqrt{2\pi}$. Multiplying the two normalized densities in the hierarchy also gives a factor $1/\Gamma(\alpha)$, so the displayed expression is generally unnormalized.

**Note (addendum).** Mathematical completion: Requires location $\mu \in ℝ$ and strictly positive parameters ${\lambda \gt 0}$, ${\alpha \gt 0}$, and ${\beta \gt 0}$, with joint support $(x, \nu) \in ℝ \times (0, \infty)$ (setting $f(x, \nu \mid \mu, \lambda, \alpha, \beta) = 0$ for ${\nu \le 0}$). Under the chapter's shape-rate gamma convention $f(\nu) = \frac{\beta^{\alpha}}{\Gamma(\alpha)}\nu^{\alpha - 1}e^{-\beta\nu}$ (${\nu \gt 0}$; note `Definition (3.17 gamma distribution)` also writes $\beta$ as rate), multiplying by $f(x \mid \nu) = \frac{(\lambda\nu)^{1/2}}{\sqrt{2\pi}}e^{-\lambda\nu(x-\mu)^{2}/2}$ yields the normalized joint Lebesgue density $f(x, \nu \mid \mu, \lambda, \alpha, \beta) = \frac{\lambda^{1/2}\beta^{\alpha}}{\Gamma(\alpha)\sqrt{2\pi}}\nu^{\alpha - 1/2}\exp(-\nu[\beta + \frac{1}{2}\lambda(x-\mu)^{2}])$, which is nonnegative, jointly Borel measurable, and integrates to ${1}$ over $ℝ \times (0, \infty)$ by the Fubini-Tonelli theorem (Bass (2024, Theorem 11.3)).

**Note.** Section 16.6 Normal-Gamma Distribution. Source passage: Ch_16/Ch_16.md, lines 157-172; manuscript p. 320.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Result (16.6 normal-gamma means)

**Depends on:** Definition (16.6 normal-gamma distribution)

**Regime.** Normal-gamma hierarchy for the observation and precision as specified in Section 16.6.

**Delivers.** First moments of both coordinates.

**Statement.**
The distribution has the following moments

$$
    \begin{aligned}
    𝔼[X] & =\mu \cr
    𝔼[\nu] & =\frac{\alpha}{\beta} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of normal-gamma first moments): Assume $\mu \in ℝ$ and ${\lambda, \alpha, \beta \gt 0}$. For $\nu \sim \mathop{\mathrm{gamma}}\nolimits(\alpha, \beta)$, substituting $u = \beta\nu$ and using $\Gamma(\alpha + 1) = \alpha\Gamma(\alpha)$ (`Theorem A.28`) gives $𝔼[\nu] = \int _ {0}^{\infty} \nu \frac{\beta^{\alpha}}{\Gamma(\alpha)}\nu^{\alpha - 1}e^{-\beta\nu}\thinspace d\nu = \frac{1}{\beta\Gamma(\alpha)}\int _ {0}^{\infty} u^{\alpha}e^{-u}\thinspace du = \frac{\Gamma(\alpha + 1)}{\beta\Gamma(\alpha)} = \frac{\alpha}{\beta} \lt \infty$ for all ${\alpha, \beta \gt 0}$ (`Result (3.17 gamma moments)`). By contrast, $𝔼[X] = \mu$ requires the omitted integrability hypothesis $\alpha \gt 1/2$: when $0 \lt \alpha \le 1/2$ (such as $\alpha = 1/2$, where $X - \mu$ has a scaled Cauchy $t _ {1}$ marginal by `Result (16.6 scaled t marginal)`), $𝔼\vert X\vert = +\infty$ (`Result (3.14 Student t moments)`) so $𝔼[X]$ does not exist in $L^{1}$ even though $𝔼[X \mid \nu] = \mu$ for every ${\nu \gt 0}$ (illustrating why Fubini's theorem requires joint integrability; cf. Bass (2024, Example 11.4)). When $\alpha \gt 1/2$, $X - \mu \mid \nu \sim \mathrm{N}(0, (\lambda\nu)^{-1})$ has $𝔼[\vert X - \mu\vert \mid \nu] = \sqrt{2/(\pi\lambda)}\thinspace\nu^{-1/2}$, so Tonelli's theorem (Bass (2024, Theorem 11.3)) gives $𝔼\vert X - \mu\vert = \sqrt{\frac{2}{\pi\lambda}}\frac{\beta^{\alpha}}{\Gamma(\alpha)}\int _ {0}^{\infty} \nu^{\alpha - 3/2}e^{-\beta\nu}\thinspace d\nu = \sqrt{\frac{2\beta}{\pi\lambda}}\frac{\Gamma(\alpha - 1/2)}{\Gamma(\alpha)} \lt \infty$, whence $𝔼\vert X\vert \le \vert\mu\vert + 𝔼\vert X - \mu\vert \lt \infty$; the law of iterated expectations (`Theorem 4.13`; Fubini's part of Bass (2024, Theorem 11.3)) then applies legitimately and yields $𝔼[X] = 𝔼[𝔼[X \mid \nu]] = 𝔼[\mu] = \mu$.

**Note.** Section 16.6 Normal-Gamma Distribution. Source passage: Ch_16/Ch_16.md, lines 174-181; manuscript p. 320.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/DecisionAndNormalGamma.lean#L532-L577). Also: [`result_16_6_normal_gamma_means_not_integrable`](../../../lean/Hansen_PSE/Ch16/DecisionAndNormalGamma.lean#L603-L634), [`result_16_6_normal_gamma_means_compProd`](../../../lean/Hansen_PSE/Ch16/DecisionAndNormalGamma.lean#L579-L601)

---

### Result (16.6 scaled t marginal)

**Depends on:** Definition (16.6 normal-gamma distribution)

**Regime.** Normal-gamma hierarchy with parameters μ, λ, α and β. No extra moment condition is used.

**Delivers.** A scaled Student t marginal with 2α degrees of freedom.

**Statement.**
The marginal distribution of $X$ is a scaled student t.

**Proof.**
To see this, define $Z=\sqrt{\lambda \nu}(X-\mu)$ which is scaled so that $Z \mid \nu \sim \mathrm{\nobreakspace N}(0,1)$. Since this is independent of $\nu$ this means that $Z$ and $\nu$ are independent. This implies that $Z$ and $Q=2 \beta \nu \sim \chi _ {2 \alpha}^{2}$ are independent. Hence $Z / \sqrt{Q / 2 \alpha}$ is distributed student t with ${2 \alpha}$ degrees of freedom. We can write $X$ as

$$
    X-\mu=\sqrt{\frac{\beta}{\lambda \alpha}} \frac{Z}{\sqrt{Q / 2 \alpha}}
$$

which is scaled student t with scale parameter $\beta / \lambda \alpha$ and degrees of freedom ${2 \alpha}$.

**Note (addendum).** Mathematical completion: Requires $\mu \in ℝ$ and ${\lambda, \alpha, \beta \gt 0}$. In the printed proof, $Z = \sqrt{\lambda\nu}(X - \mu) \mid \nu \sim \mathrm{N}(0, 1)$ implies $Z {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \nu$ (`Definition 4.11`) because for all Borel sets $A \subseteq ℝ$ and $B \subseteq (0, \infty)$, $ℙ[Z \in A, \nu \in B] = 𝔼[\mathbb{1} _ {B}(\nu)ℙ[Z \in A \mid \nu]] = \Phi(A)ℙ[\nu \in B] = ℙ[Z \in A]ℙ[\nu \in B]$; moreover, writing $Q = 2\beta\nu \sim \chi^{2} _ {2\alpha}$ for arbitrary real ${\alpha \gt 0}$ uses the continuous gamma extension $\chi^{2} _ {r} := \mathop{\mathrm{gamma}}\nolimits(r/2, 1/2)$ ($r \gt 0$; `Result (3.17 gamma special cases and rescaling)`). Integrating the normalized joint density of `Definition (16.6 normal-gamma distribution)` directly over $\nu \in (0, \infty)$ via Fubini-Tonelli (Bass (2024, Theorem 11.3)) and the substitution $u = (\beta + \frac{1}{2}\lambda(x - \mu)^{2})\nu$ avoids integer degree-of-freedom restrictions altogether: $f _ {X}(x) = \frac{\lambda^{1/2}\beta^{\alpha}}{\Gamma(\alpha)\sqrt{2\pi}}\frac{\Gamma(\alpha + 1/2)}{(\beta + \frac{1}{2}\lambda(x - \mu)^{2})^{\alpha + 1/2}} = \frac{\Gamma(\alpha + 1/2)}{\Gamma(\alpha)\sqrt{2\pi\alpha s}}(1 + \frac{(x - \mu)^{2}}{2\alpha s})^{-(\alpha + 1/2)}$ with $s = \beta/(\lambda\alpha) \gt 0$ (`Theorem A.28`). Note a Chapter 3 vs Chapter 16 parameter-convention difference: `Definition (3.14 scaled Student t distribution)` calls the standard-deviation multiplier $\sigma _ {t} = \sqrt{s}$ the scale parameter, whereas Chapter 16 calls the squared scale $s = \beta/(\lambda\alpha)$ the "scale parameter" (so $X = \mu + \sqrt{s}\thinspace T _ {2\alpha}$ with $T _ {2\alpha} \sim t _ {2\alpha}$, and `Result (3.14 scaled Student t variance)` gives $\mathop{\mathrm{var}}\nolimits[X] = \frac{2\alpha}{2\alpha - 2}s = \frac{\beta}{\lambda(\alpha - 1)} \lt \infty$ if and only if ${\alpha \gt 1}$).

**Note.** The argument immediately following the claim standardizes the conditional normal variable and divides it by an independent chi-square scale. Section 16.6 Normal-Gamma Distribution. Source passage: Ch_16/Ch_16.md, lines 183-183; proof lines 184-190; manuscript p. 320.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/DecisionAndNormalGamma.lean#L356-L530)

---

### Definition (16.7 conjugate prior)

**Depends on:** Definition (16.3 posterior density), Definition (16.5 parametric prior)

**Statement.**
We say that the prior $\pi(\theta)$ is **conjugate** to the likelihood $L(X \mid \theta)$ if the prior and posterior $\pi(\theta \mid X)$ are members of the same parametric family. This is convenient for estimation and inference, for in this case the posterior mean and other statistics of interest are simple calculations. It is therefore useful to know how to calculate conjugate priors (when they exist).

**Note (addendum).** Mathematical completion: Conjugacy is a closure property of a parametric family of prior densities $𝒫 = \lbrace\pi(\cdot \mid \alpha) : \alpha \in 𝒜\rbrace$ relative to a statistical likelihood family $\lbrace L _ {n}(x \mid \theta) : \theta \in \Theta\rbrace$ (not a property of a single isolated prior; Robert and Casella (2004, Section 1.2)): $𝒫$ is conjugate if for every $\alpha \in 𝒜$ and every sample realization $x$ with $0 \lt m(x) \lt \infty$, there exists an updated hyperparameter $\alpha^{\prime}(x, \alpha) \in 𝒜$ such that $\pi(\theta \mid x, \alpha) = \pi(\theta \mid \alpha^{\prime}(x, \alpha))$ $\nu _ {\Theta}$-almost everywhere. For conditionally independent subsamples $X _ {(1)}$ and $X _ {(2)}$, Bayes' rule gives $\pi(\theta \mid X _ {(1)}, X _ {(2)}, \alpha) \propto L _ {n _ {2}}(X _ {(2)} \mid \theta)[L _ {n _ {1}}(X _ {(1)} \mid \theta)\pi(\theta \mid \alpha)] \propto L _ {n _ {2}}(X _ {(2)} \mid \theta)\pi(\theta \mid \alpha^{\prime}(X _ {(1)}, \alpha))$, so sequential Bayesian updating across subsamples yields the exact same posterior distribution as one-shot batch updating on $(X _ {(1)}, X _ {(2)})$. Structurally, natural conjugate families arise unconditionally in $s$-parameter canonical exponential families $f(x \mid \theta) = h(x)\exp(\eta(\theta)^{\prime}T(x) - A(\theta))$, where $\pi(\theta \mid \tau _ {0}, n _ {0}) \propto \exp(\eta(\theta)^{\prime}\tau _ {0} - n _ {0}A(\theta))$ updates additively via $(\tau _ {0}, n _ {0}) \mapsto (\tau _ {0} + \sum _ {i=1}^{n} T(X _ {i}), n _ {0} + n)$ through the sufficient statistic $\sum _ {i=1}^{n} T(X _ {i})$.

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 194-194; manuscript p. 321.

**Note (references).** (1) Robert, C. P. and G. Casella (2004). "Monte Carlo Statistical Methods." 2nd ed. Springer Texts in Statistics. Springer, New York. · [DOI 10.1007/978-1-4757-4145-2](https://doi.org/10.1007/978-1-4757-4145-2) · ISBN 978-1-4419-1939-7 (softcover reprint of the hardcover 2nd edition)

---

### Definition (16.7 proportionality to a density)

**Depends on:** none

**Statement.**
For the following discussion it will be useful to define what it means for a function to be proportional to a density. We say that $g(\theta)$ is **proportional** to a density $f(\theta)$, written $g(\theta) \propto f(\theta)$, if $g(\theta)=c f(\theta)$ for some $c\gt0$. When discussing likelihoods and posteriors the constant $c$ may depend on the data $X$ but should not depend on $\theta$. The constant $c$ can be calculated but its value is not important for the purpose of selecting a conjugate prior.

**Note (addendum).** Mathematical completion: If $g : \Theta \to [0, \infty)$ is $ℬ _ {\Theta}$-measurable and $g(\theta) = c f(\theta)$ $\nu _ {\Theta}$-almost everywhere for some finite strictly positive constant $c \in (0, \infty)$ (which may depend on the conditioning data $X$ but not on $\theta$) and some normalized probability density $f$ ($\int _ {\Theta} f(\theta)\thinspace d\nu _ {\Theta}(\theta) = 1$; `Theorem 2.3`), then $\int _ {\Theta} g(\theta)\thinspace d\nu _ {\Theta}(\theta) = c \in (0, \infty)$ holds automatically, and normalizing $g$ recovers $g(\theta)/\int _ {\Theta} g(u)\thinspace d\nu _ {\Theta}(u) = f(\theta)$ $\nu _ {\Theta}$-almost everywhere without evaluating $c$ (conversely, $c = \int _ {\Theta} g(\theta)\thinspace d\nu _ {\Theta}(\theta)$ simultaneously supplies the marginal likelihood $m(X)$ when $g(\theta) = L _ {n}(X \mid \theta)\pi(\theta){}$).

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 196-196; manuscript p. 321.

---

### Result (16.7 sufficient conditions for conjugacy)

**Depends on:** Definition (16.7 conjugate prior), Definition (16.7 proportionality to a density), Definition (16.3 posterior density)

**Regime.** Likelihood kernel in the prior family, with that family closed under products up to proportionality. No moment condition.

**Delivers.** The posterior belongs to the same parametric family as the prior.

**Statement.**
We deduce that the posterior and prior will be members of the same parametric family when two conditions hold:

1. The likelihood viewed as a function of the parameters $\theta$ is proportional to $\pi(\theta \mid \alpha)$ for some $\alpha$.
2. The product $\pi\left(\theta \mid \alpha _ {1}\right) \pi\left(\theta \mid \alpha _ {2}\right)$ is proportional to $\pi(\theta \mid \alpha)$ for some $\alpha$.

**Proof.**
The formula

$$
    \pi(\theta \mid X)=\frac{L _ {n}(X \mid \theta) \pi(\theta \mid \alpha)}{m(X)}
$$

shows that the posterior is proportional to the product of the likelihood and prior.

These conditions imply the posterior is proportional to $\pi(\theta \mid \alpha)$ and consequently the prior is conjugate to the likelihood.

**Note (addendum).** Mathematical completion: Disambiguating the three distinct roles played by $\alpha$ across hyperparameter space $𝒜$, suppose that for sample $X$ and prior hyperparameter $\alpha _ {0} \in 𝒜$: (1) $L _ {n}(X \mid \theta) = c _ {1}(X)\pi(\theta \mid \alpha _ {\mathrm{lik}}(X))$ $\nu _ {\Theta}$-a.e. with $c _ {1}(X) \in (0, \infty)$ and $\alpha _ {\mathrm{lik}}(X) \in 𝒜$, and (2) $\pi(\theta \mid \alpha _ {\mathrm{lik}}(X))\pi(\theta \mid \alpha _ {0}) = c _ {2}(X, \alpha _ {0})\pi(\theta \mid \alpha _ {\ast}(X, \alpha _ {0}))$ $\nu _ {\Theta}$-a.e. with $c _ {2}(X, \alpha _ {0}) \in (0, \infty)$ and $\alpha _ {\ast}(X, \alpha _ {0}) \in 𝒜$. Multiplying gives $L _ {n}(X \mid \theta)\pi(\theta \mid \alpha _ {0}) = c _ {1}(X)c _ {2}(X, \alpha _ {0})\pi(\theta \mid \alpha _ {\ast}(X, \alpha _ {0}))$ $\nu _ {\Theta}$-a.e.; integrating over $\Theta$ immediately proves posterior propriety $m(X) = c _ {1}(X)c _ {2}(X, \alpha _ {0}) \in (0, \infty)$, and dividing by $m(X)$ gives $\pi(\theta \mid X, \alpha _ {0}) = \pi(\theta \mid \alpha _ {\ast}(X, \alpha _ {0}))$ $\nu _ {\Theta}$-a.e. Note that condition 2 typically holds only on an integrable subdomain of $𝒜 \times 𝒜$ (such as $\alpha _ {1} + \alpha _ {2} \gt 1$ in `Example (16.7 Beta)` and `Example (16.7 Gamma)`), and condition 1 is sufficient but *not necessary* for conjugacy: when $n = 1$ in `Result (16.9 joint posterior of mean and precision)` or `Exercise 16.7`, $L _ {1}(X \mid \theta)$ alone is not integrable in $\theta$, yet $L _ {1}(X \mid \theta)\pi(\theta \mid \alpha _ {0})$ is proportional to a proper member of the conjugate family.

**Note.** The section applies the posterior formula immediately before the two conditions and draws the conclusion just after them. Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 211-214; proof lines 204-210, 216-216; manuscript p. 321.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/ConjugacyAndNormalSampling.lean#L69-L107). Also: [`result_16_7_sufficient_conditions_conjugacy`](../../../lean/Hansen_PSE/Ch16/ConjugacyAndNormalSampling.lean#L28-L67)

---

### Result (16.8 beta posterior for Bernoulli sampling)

**Depends on:** Definition (16.3 posterior density), Definition (16.4 Bayes estimator and posterior mean), Definition (16.7 conjugate prior), Definition (16.7 proportionality to a density), Result (16.7 sufficient conditions for conjugacy)

**Regime.** Random sample of Bernoulli observations with common success probability p and a beta prior with shape parameters α and β.

**Delivers.** Beta posterior shape parameters and the posterior mean of the success probability.

**Statement.**
The probability mass function is $f(x \mid p)=p^{x}(1-p)^{1-x}$.

Consider a random sample with $n$ observations. Let $S _ {n}=\sum _ {i=1}^{n} X _ {i}$. The likelihood is

$$
    L _ {n}(X \mid p)=p^{S _ {n}}(1-p)^{n-S _ {n}} .
$$

It follows that the posterior density for $p$ is

$$
    \begin{aligned}
    \pi(p \mid X) & =\mathop{\mathrm{beta}}\nolimits\left(x \mid S _ {n}+\alpha, n-S _ {n}+\beta\right) \cr
    & =\frac{p^{S _ {n}+\alpha-1}(1-p)^{n-S _ {n}+\beta-1}}{B\left(S _ {n}+\alpha, n-S _ {n}+\beta\right)} .
    \end{aligned}
$$

Since the mean of beta $(\alpha, \beta)$ is $\alpha /(\alpha+\beta)$, the posterior mean (the Bayes estimator for $p$) is

$$
    \begin{aligned}
    \widehat{p} _ {\text {Bayes }} & =\int _ {0}^{1} p \pi(p \mid X) d p \cr
    & =\frac{S _ {n}+\alpha}{n+\alpha+\beta}.
    \end{aligned}
$$

**Proof.**
This likelihood is proportional to a $p \sim$ beta ($1+S _ {n}, 1+n-S _ {n}$) density.

Since multiples of beta densities are beta densities, this shows that the conjugate prior for the Bernoulli likelihood is the beta density.

Given the beta prior

$$
    \pi(p \mid \alpha, \beta)=\frac{p^{\alpha-1}(1-p)^{\beta-1}}{B(\alpha, \beta)}
$$

the product of the likelihood and prior is

$$
    \begin{aligned}
    L _ {n}(X \mid p) \pi(p \mid \alpha, \beta) & \propto p^{S _ {n}}(1-p)^{n-S _ {n}} p^{\alpha-1}(1-p)^{\beta-1} \cr
    & =p^{S _ {n}+\alpha-1}(1-p)^{n-S _ {n}+\beta-1} \cr
    & \propto \mathop{\mathrm{beta}}\nolimits\left(p \mid S _ {n}+\alpha, n-S _ {n}+\beta\right) .
    \end{aligned}
$$

**Note (printed slip).** In the display for $\pi(p\mid X)$, the first line prints $\mathop{\mathrm{beta}}\nolimits(x\mid S _ n+\alpha,n-S _ n+\beta)$; read $\mathop{\mathrm{beta}}\nolimits(p\mid S _ n+\alpha,n-S _ n+\beta)$, matching the density in $p$ on the next line.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$, $X _ {1}, \dots, X _ {n} \in \lbrace0, 1\rbrace$ (so $0 \le S _ {n} = \sum _ {i=1}^{n} X _ {i} \le n$ under counting measure on $\lbrace0, 1\rbrace^{n}$), $p \in (0, 1)$, and strictly positive prior hyperparameters ${\alpha \gt 0}$ and ${\beta \gt 0}$ (`Definition (3.20 beta distribution and beta function)`; Robert and Casella (2004, Example 1.7)). Then $a := S _ {n} + \alpha \gt 0$ and $b := n - S _ {n} + \beta \gt 0$ for every sample realization $X \in \lbrace0, 1\rbrace^{n}$, so the exact marginal likelihood (Beta-Binomial probability mass function) is $m(X) = \frac{1}{B(\alpha, \beta)}\int _ {0}^{1} p^{a - 1}(1 - p)^{b - 1}\thinspace dp = \frac{B(S _ {n} + \alpha, n - S _ {n} + \beta)}{B(\alpha, \beta)} \in (0, \infty)$, and dividing $L _ {n}(X \mid p)\pi(p \mid \alpha, \beta)$ by $m(X)$ proves $p \mid X \sim \mathop{\mathrm{beta}}\nolimits(a, b)$. Using $B(a, b) = \Gamma(a)\Gamma(b)/\Gamma(a + b)$ and $\Gamma(z + 1) = z\Gamma(z)$ (`Theorem A.28`, `Result (3.20 beta moments)`), the posterior mean is $\widehat{p} _ {\mathrm{Bayes}} = \frac{B(a + 1, b)}{B(a, b)} = \frac{a}{a + b} = \frac{S _ {n} + \alpha}{n + \alpha + \beta} = \frac{n}{n + \alpha + \beta}\widehat{p} _ {\mathrm{mle}} + \frac{\alpha + \beta}{n + \alpha + \beta}\frac{\alpha}{\alpha + \beta}$ (with posterior variance $\frac{ab}{(a + b)^{2}(a + b + 1)}$), an explicit shrinkage convex combination of $\widehat{p} _ {\mathrm{mle}} = S _ {n}/n$ and prior mean $\alpha/(\alpha + \beta)$.

**Note.** The intervening passage gives the beta prior and multiplies it by the likelihood. The source then uses the beta mean in the statement’s final display. Section 16.8 Bernoulli Sampling. Source passage: Ch_16/Ch_16.md, lines 270-276, 298-314; proof lines 278-296; manuscript p. 322-323.

**Note (references).** (1) Robert, C. P. and G. Casella (2004). "Monte Carlo Statistical Methods." 2nd ed. Springer Texts in Statistics. Springer, New York. · [DOI 10.1007/978-1-4757-4145-2](https://doi.org/10.1007/978-1-4757-4145-2) · ISBN 978-1-4419-1939-7 (softcover reprint of the hardcover 2nd edition)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/ConjugacyAndNormalSampling.lean#L111-L140)

---

### Definition (16.9 normal precision)

**Depends on:** none

**Statement.**
As mentioned earlier, in Bayesian analysis it is typical to rewrite the model in terms of the **precision** $\nu=\sigma^{-2}$ rather than the variance.

**Note (addendum).** Mathematical completion: Requires strictly positive variance $\sigma^{2} \gt 0$ (standard deviation ${\sigma \gt 0}$), so that $\sigma^{2} \mapsto \nu = \sigma^{-2}$ is a smooth ($C^{\infty}$) strictly decreasing bijection from $(0, \infty)$ onto $(0, \infty)$ with inverse $\sigma^{2} = \nu^{-1} \gt 0$ and absolute Jacobian $\vert d\sigma^{2}/d\nu\vert = \nu^{-2}$ (`Theorem 2.4`).

**Note.** Section 16.9 Normal Sampling. Source passage: Ch_16/Ch_16.md, lines 330-330; manuscript p. 324.

---

### Result (16.9 normal likelihood in mean and precision)

**Depends on:** Definition (16.9 normal precision)

**Regime.** Random sample from the normal model parameterized by mean and precision. No additional moment condition.

**Delivers.** Likelihood factorization in the sample mean and sample variance.

**Statement.**
The likelihood written as a function of $\mu$ and $\nu$ is

$$
    \begin{aligned}
    L(X \mid \mu, \nu) & =\frac{\nu^{n / 2}}{(2 \pi)^{n / 2}} \exp \left(-\frac{\sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2}}{2 / \nu}\right) \cr
    & =\frac{\nu^{n / 2}}{(2 \pi)^{n / 2}} \exp \left(-\nu \frac{n \widehat{\sigma} _ {\mathrm{mle}}^{2}}{2}\right) \exp \left(-n \nu \frac{\left(\bar{X} _ {n}-\mu\right)^{2}}{2}\right) .
    \end{aligned} \qquad (16.2)
$$

where $\widehat{\sigma} _ {\text {mle }}^{2}=n^{-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of (16.2)): Let $X _ {1}, \dots, X _ {n}$ ($n \ge 1$) be conditionally independent draws from $\mathrm{N}(\mu, \nu^{-1})$ with $\mu \in ℝ$ and ${\nu \gt 0}$, and set $\bar{X} _ {n} = n^{-1}\sum _ {i=1}^{n} X _ {i}$ and $\widehat{\sigma} _ {\mathrm{mle}}^{2} = n^{-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} \ge 0$. Multiplying the univariate normal densities $f(x _ {i} \mid \mu, \nu) = (\nu/(2\pi))^{1/2}\exp(-\frac{1}{2}\nu(x _ {i} - \mu)^{2})$ over $i = 1, \dots, n$ (`Theorem A.7`) yields the first line of (16.2). Adding and subtracting $\bar{X} _ {n}$ inside each square gives the orthogonal decomposition $\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} = \sum _ {i=1}^{n}[(X _ {i} - \bar{X} _ {n}) + (\bar{X} _ {n} - \mu)]^{2} = \sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} + 2(\bar{X} _ {n} - \mu)\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n}) + \sum _ {i=1}^{n}(\bar{X} _ {n} - \mu)^{2}$; since $\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n}) = n\bar{X} _ {n} - n\bar{X} _ {n} = 0$, the cross term vanishes identically, leaving $\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} = n\widehat{\sigma} _ {\mathrm{mle}}^{2} + n(\bar{X} _ {n} - \mu)^{2}$. Multiplying by $-\nu/2$ and applying $\exp(a + b) = \exp(a)\exp(b)$ (`Theorem A.7`) establishes the second line of (16.2), demonstrating by Neyman's factorization criterion that $(\bar{X} _ {n}, \widehat{\sigma} _ {\mathrm{mle}}^{2})$ is a two-dimensional sufficient statistic for $(\mu, \nu)$.

**Note.** The sample mean is denoted by X-bar with subscript n. The variance estimate uses divisor n. Section 16.9 Normal Sampling. Source passage: Ch_16/Ch_16.md, lines 331-340; manuscript p. 324.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/ConjugacyAndNormalSampling.lean#L165-L215)

---

[Next part](part_02.md)
