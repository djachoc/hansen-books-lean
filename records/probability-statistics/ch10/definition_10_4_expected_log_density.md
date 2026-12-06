[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition (10.4 expected log density)

**Depends on:** Definition 10.1

**Statement.**
Define the **expected log density** function

$$
    \ell(\theta)=𝔼[\log f(X \mid \theta)]
$$

which is a function of the parameter $\theta$.

**Note (addendum).** Mathematical completion: With $\log 0 := -\infty$, the Lebesgue expectation $\ell(\theta) = 𝔼[\log f(X \mid \theta)] = 𝔼[(\log f(X \mid \theta)) _ {+}] - 𝔼[(\log f(X \mid \theta)) _ {-}] \in [-\infty, \infty)$ is well-defined whenever $𝔼[(\log f(X \mid \theta)) _ {+}] \lt \infty$ (avoiding $\infty - \infty$), and finite when $𝔼\vert\log f(X \mid \theta)\vert \lt \infty$. Under correct specification ($X \sim P _ {\theta _ {0}}$) with $𝔼 _ {\theta _ {0}}[(\log f(X \mid \theta _ {0})) _ {+}] \lt \infty$, the elementary bound $\log u \le u - 1$ ($u \gt 0$) yields $(\log f(X \mid \theta)) _ {+} \le (\log f(X \mid \theta _ {0})) _ {+} + (f(X \mid \theta)/f(X \mid \theta _ {0}) - 1) _ {+} \in L^{1}(P _ {\theta _ {0}})$, so $\ell(\theta) \in [-\infty, \infty)$ is well-defined for every $\theta \in \Theta$ (and equals $-\infty$ whenever $P _ {\theta _ {0}}(\lbrace x : f(x \mid \theta) = 0\rbrace) \gt 0$).

**Note.** Section 10.4 Likelihood Analog Principle. Source passage: Ch_10/Ch_10.md, lines 158-164; manuscript p. 196.
