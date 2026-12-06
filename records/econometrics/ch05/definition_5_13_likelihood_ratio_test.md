[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.13 likelihood ratio test)

**Depends on:** Definition (5.5 likelihood)

**Statement.**
When models are estimated by maximum likelihood a well-accepted testing procedure is to reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ for large values of the Likelihood Ratio – the ratio of the maximized likelihood function under $ℍ _ {1}$ and $ℍ _ {0}$, respectively.

**Note (addendum).** Mathematical completion: In nested parametric testing with $\Theta _ {0} \subset \Theta$ and $\Theta _ {1} = \Theta \setminus \Theta _ {0}$ (`hansen_2022_probabilitystatistics :: Definition (13.16 likelihood ratio test for a composite null)`), the standard likelihood ratio is defined with the unconstrained supremum over the full parameter space $\Theta = \Theta _ {0} \cup \Theta _ {1}$ in the numerator, $\Lambda _ {n} := \bigl(\sup _ {\theta \in \Theta} L _ {n}(\theta)\bigr) / \bigl(\sup _ {\theta \in \Theta _ {0}} L _ {n}(\theta)\bigr) \ge 1$ (which equals $\bigl(\sup _ {\theta \in \Theta _ {1}} L _ {n}(\theta)\bigr) / \bigl(\sup _ {\theta \in \Theta _ {0}} L _ {n}(\theta)\bigr)$ whenever $\ell _ {n}$ is continuous on $\Theta$ and $\Theta _ {1}$ is dense in $\Theta$, as for $\Theta _ {0} = \lbrace\beta _ {2} = 𝟎\rbrace$ in $ℝ^{k} \times (0, \infty){}$), guaranteeing $\mathrm{LR} = 2\log\Lambda _ {n} \ge 0$ on every sample where both suprema are finite and positive.

**Note.** Section 5.13 Likelihood Ratio Test. Source passage: Ch_05/Ch_05.md, lines 609-609; manuscript p. 151.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
