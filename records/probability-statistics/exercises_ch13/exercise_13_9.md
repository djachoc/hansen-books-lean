[Probability and Statistics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.9

**Depends on:** Definition 13.10

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.9** Take the model $X \sim \mathrm{\nobreakspace N}(\mu, 1)$. Consider testing $ℍ _ {0}: \mu \in\lbrace0,1\rbrace$ against $ℍ _ {1}: \mu \notin\lbrace0,1\rbrace$. Consider the test statistic

$$
    T=\min \left\lbrace\left\vert\sqrt{n} \bar{X} _ {n}\right\vert,\left\vert\sqrt{n}\left(\bar{X} _ {n}-1\right)\right\vert\right\rbrace .
$$

Let the critical value be the $1-\alpha$ quantile of the random variable $\min \lbrace\vert Z\vert,\vert Z-\sqrt{n}\vert\rbrace$, where $Z \sim \mathrm{\nobreakspace N}(0,1)$. Show that $ℙ[T\gt c \mid \mu=0]=ℙ[T\gt c \mid \mu=1]=\alpha$. Conclude that the size of the test $\phi _ {n}=\mathbb{1}\lbrace T\gt c\rbrace$ is $\alpha$.

This is an example where the null distribution is the same under different points in a composite null. The test $\phi _ {n}=1(T\gt c)$ is called a **similar test** because $\inf _ {\theta _ {0} \in \Theta _ {0}} ℙ\left[T\gt c \mid \theta=\theta _ {0}\right]=\sup _ {\theta _ {0} \in \Theta _ {0}} ℙ\left[T\gt c \mid \theta=\theta _ {0}\right]$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Use the fact that $Z$ and $-Z$ have the same distribution.

**Note (addendum).** Mathematical completion (problem hypotheses and notation): Assume an i.i.d. sample $(X _ {1}, \dots, X _ {n})$ of size $n \ge 1$ from $\mathrm{N}(\mu, 1)$ and $\alpha \in (0, 1)$; note that $W := \min\lbrace\vert Z\vert, \vert Z - \sqrt{n}\vert\rbrace$ ($Z \sim \mathrm{N}(0, 1){}$) has a continuous, strictly increasing CDF on $[0, \infty)$ so its $1 - \alpha$ quantile $c \gt 0$ uniquely satisfies $ℙ[W \gt c] = \alpha$, and "size" in the conclusion refers to **uniform size** over $\Theta _ {0} = \lbrace0, 1\rbrace$ (`Definition 13.10`).

**Note.** Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 810-816, 820-820; manuscript p. 294.
