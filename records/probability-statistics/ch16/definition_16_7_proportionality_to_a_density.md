[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Definition (16.7 proportionality to a density)

**Depends on:** none

**Statement.**
For the following discussion it will be useful to define what it means for a function to be proportional to a density. We say that $g(\theta)$ is **proportional** to a density $f(\theta)$, written $g(\theta) \propto f(\theta)$, if $g(\theta)=c f(\theta)$ for some $c\gt0$. When discussing likelihoods and posteriors the constant $c$ may depend on the data $X$ but should not depend on $\theta$. The constant $c$ can be calculated but its value is not important for the purpose of selecting a conjugate prior.

**Note (addendum).** Mathematical completion: If $g : \Theta \to [0, \infty)$ is $ℬ _ {\Theta}$-measurable and $g(\theta) = c f(\theta)$ $\nu _ {\Theta}$-almost everywhere for some finite strictly positive constant $c \in (0, \infty)$ (which may depend on the conditioning data $X$ but not on $\theta$) and some normalized probability density $f$ ($\int _ {\Theta} f(\theta)\thinspace d\nu _ {\Theta}(\theta) = 1$; `Theorem 2.3`), then $\int _ {\Theta} g(\theta)\thinspace d\nu _ {\Theta}(\theta) = c \in (0, \infty)$ holds automatically, and normalizing $g$ recovers $g(\theta)/\int _ {\Theta} g(u)\thinspace d\nu _ {\Theta}(u) = f(\theta)$ $\nu _ {\Theta}$-almost everywhere without evaluating $c$ (conversely, $c = \int _ {\Theta} g(\theta)\thinspace d\nu _ {\Theta}(\theta)$ simultaneously supplies the marginal likelihood $m(X)$ when $g(\theta) = L _ {n}(X \mid \theta)\pi(\theta){}$).

**Note.** Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 196-196; manuscript p. 321.
