[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Definition (16.2 prior)

**Depends on:** Definition (16.2 Bayesian probability model)

**Statement.**
A key feature of Bayesian inference is that the parameter $\theta$ is treated as random. A way to think about this is that anything unknown (e.g. a parameter) is random until the uncertainty is resolved. To do so, it is necessary that the user specify a probability density $\pi(\theta)$ for $\theta$ called a **prior**. This is the distribution of $\theta$ before the data are observed. The prior should have support equal to $\Theta$. Otherwise if the support of $\pi(\theta)$ is a strict subset of $\Theta$ this is equivalent to restricting $\theta$ to that subset.

**Note (addendum).** Mathematical completion: Equipping $(\Theta, ℬ _ {\Theta})$ with a $\sigma$-finite reference measure $\nu _ {\Theta}$ (typically Lebesgue measure on $\Theta \subseteq ℝ^{k}$), a proper prior density is a $ℬ _ {\Theta}$-measurable function $\pi : \Theta \to [0, \infty)$ satisfying $\int _ {\Theta} \pi(\theta)\thinspace d\nu _ {\Theta}(\theta) = 1$ (`Theorem 2.3`), inducing the prior probability measure $\Pi(B) = \int _ {B} \pi(\theta)\thinspace d\nu _ {\Theta}(\theta)$ ($B \in ℬ _ {\Theta}$). When $\Theta$ is a second-countable topological space and $\nu _ {\Theta}$ charges every nonempty open subset of $\Theta$, the topological support $\mathop{\mathrm{supp}}\nolimits(\Pi) = \lbrace\theta \in \Theta : \Pi(U) \gt 0 \text{ for every open } U \ni \theta\rbrace$ equals $\overline{\lbrace\theta \in \Theta : \pi(\theta) \gt 0\rbrace}$ when $\pi$ is continuous. By Doob's martingale consistency theorem (van der Vaart (1998, Theorem 10.10)), posterior consistency holds at $\Pi$-almost every $\theta _ {0} \in \Theta$ under point identification, whereas if $\theta _ {0} \notin \mathop{\mathrm{supp}}\nolimits(\Pi)$ the posterior assigns zero mass to a neighborhood of $\theta _ {0}$ for every $n$; moreover, $\mathop{\mathrm{supp}}\nolimits(\Pi) = \Theta$ still permits $\pi(\theta _ {0}) = 0$ at isolated interior points (for example, $\pi(\theta) = \frac{3}{2}\theta^{2}$ on $\Theta = [-1, 1]$ at $\theta _ {0} = 0$), whereas large-sample posterior normality in `Theorem 16.2` (van der Vaart (1998, Theorem 10.1)) requires strict positivity $\pi(\theta _ {0}) \gt 0$.

**Note.** Section 16.2 Bayesian Probability Model. Source passage: Ch_16/Ch_16.md, lines 21-21; manuscript p. 317.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
