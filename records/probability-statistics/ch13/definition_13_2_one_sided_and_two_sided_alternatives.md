[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition (13.2 one-sided and two-sided alternatives)

**Depends on:** Definition 13.1, Definition 13.2

**Statement.**
Alternative hypotheses can be **one-sided**: $ℍ _ {1}: \theta\gt\theta _ {0}$ or $ℍ _ {1}: \theta\lt\theta _ {0}$, or **two-sided**: $ℍ _ {1}: \theta \neq \theta _ {0}$. A one-sided alternative arises when the null lies on the boundary of the parameter space, e.g. $\Theta=\left\lbrace\theta \geq \theta _ {0}\right\rbrace$. This can be relevant in the context of a policy which is known to have a non-negative effect. A two-sided alternative arises when the hypothesized value lies in the interior of the parameter space. Two-sided alternatives are more common in applications than one-sided alternatives, but one-sided are simpler to analyze.

**Note (addendum).** Mathematical completion: Under `Definition 13.2` ($ℍ _ {1} = \Theta \setminus \Theta _ {0}$ with $\Theta _ {0} = \lbrace\theta _ {0}\rbrace \subseteq \Theta$), a one-sided alternative $ℍ _ {1} : \theta \gt \theta _ {0}$ is the exact complement of the point null $\Theta _ {0} = \lbrace\theta _ {0}\rbrace$ when the maintained parameter space is restricted to $\Theta = [\theta _ {0}, \infty)$ (and similarly $\Theta = (-\infty, \theta _ {0}]$ for $ℍ _ {1} : \theta \lt \theta _ {0}$). When the ambient parameter space is unrestricted (e.g., $\Theta = ℝ$ in `Theorem 13.2`, `Theorem 13.3`, and `hansen_2022_econometrics :: Definition (9.4 one-sided t tests)`), testing $ℍ _ {0} : \theta = \theta _ {0}$ against $ℍ _ {1} : \theta \gt \theta _ {0}$ either treats $[\theta _ {0}, \infty)$ as the maintained parameter submodel or equivalently tests the composite one-sided null $\Theta _ {0} = (-\infty, \theta _ {0}]$ against $\Theta _ {1} = (\theta _ {0}, \infty)$, for which any test with nondecreasing power $\theta \mapsto \pi(\theta)$ attains its worst-case Type I error on the boundary $\theta = \theta _ {0}$ ($\sup _ {\theta \le \theta _ {0}} \pi(\theta) = \pi(\theta _ {0}){}$).

**Note.** Section 13.2 Hypotheses. Source passage: Ch_13/Ch_13.md, lines 29-29; manuscript p. 271-272.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
