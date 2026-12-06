[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition (13.10 likelihood ratio statistic for simple hypotheses)

**Depends on:** Definition 13.3, Definition (13.3 test statistic and critical value)

**Statement.**
Take the case of simple null and alternative hypotheses. The likelihood at the null and alternative are $L _ {n}\left(\theta _ {0}\right)$ and $L _ {n}\left(\theta _ {1}\right)$. If $L _ {n}\left(\theta _ {1}\right)$ is sufficiently larger than $L _ {n}\left(\theta _ {0}\right)$ this is evidence that $\theta _ {1}$ is more likely than $\theta _ {0}$. We can formalize this by defining a test statistic as the ratio of the two likelihood functions

$$
    \frac{L _ {n}\left(\theta _ {1}\right)}{L _ {n}\left(\theta _ {0}\right)} .
$$

A hypothesis test accepts $ℍ _ {0}$ if $L _ {n}\left(\theta _ {1}\right) / L _ {n}\left(\theta _ {0}\right) \leq c$ for some $c$ and rejects $ℍ _ {0}$ if $L _ {n}\left(\theta _ {1}\right) / L _ {n}\left(\theta _ {0}\right)\gt c$. Since we typically work with the log-likelihood function it is more convenient to take the logarithm of the above statistic. This results in the difference in the log-likelihoods. For historical reasons (and to simplify how critical values are often calculated) it is convenient to multiply this difference by 2. We therefore define the **likelihood ratio statistic** of two simple hypotheses as

$$
    \mathop{\mathrm{LR}}\nolimits _ {n}=2\left(\ell _ {n}\left(\theta _ {1}\right)-\ell _ {n}\left(\theta _ {0}\right)\right) .
$$

The test accepts $ℍ _ {0}$ if $\mathrm{LR} _ {n} \leq c$ for some $c$ and rejects $ℍ _ {0}$ if $\mathrm{LR} _ {n}\gt c$.

**Note (addendum).** Mathematical completion: Formally, let $P _ {0}, P _ {1}$ be any two probability laws on the $n$-observation measurable space $(𝒳^{n}, 𝒜)$; because $\mu := P _ {0} + P _ {1}$ is a finite positive measure ($\mu(𝒳^{n}) = 2$) dominating both $P _ {0} \ll \mu$ and $P _ {1} \ll \mu$ (Bass (2024, Definition 13.1)), the Radon-Nikodym theorem (Bass (2024, Theorem 13.4)) guarantees measurable densities $L _ {n}(\theta _ {0}) = dP _ {0}/d\mu \ge 0$ and $L _ {n}(\theta _ {1}) = dP _ {1}/d\mu \ge 0$ without assuming Lebesgue densities or mutual absolute continuity. On $\lbrace L _ {n}(\theta _ {0}) \gt 0,\thinspace L _ {n}(\theta _ {1}) \gt 0\rbrace$, $\mathrm{LR} _ {n} = 2(\ell _ {n}(\theta _ {1}) - \ell _ {n}(\theta _ {0})) = 2\log(L _ {n}(\theta _ {1})/L _ {n}(\theta _ {0})) \in ℝ$, and for any ratio cutoff $c _ {\mathrm{ratio}} \gt 0$, $L _ {n}(\theta _ {1})/L _ {n}(\theta _ {0}) \gt c _ {\mathrm{ratio}} \iff \mathrm{LR} _ {n} \gt c := 2\log c _ {\mathrm{ratio}}$ (so $c$ in $\mathrm{LR} _ {n} \gt c$ denotes the log-scale threshold $2\log c _ {\mathrm{ratio}} \in ℝ$, while $c _ {\mathrm{ratio}} = 0$ corresponds to $c = -\infty$). On boundary sets in $[-\infty, +\infty]$, set $\mathrm{LR} _ {n} = +\infty$ when $L _ {n}(\theta _ {0}) = 0 \lt L _ {n}(\theta _ {1})$ and $\mathrm{LR} _ {n} = -\infty$ when $L _ {n}(\theta _ {1}) = 0 \lt L _ {n}(\theta _ {0})$, noting $(P _ {0} + P _ {1})(\lbrace L _ {n}(\theta _ {0}) = L _ {n}(\theta _ {1}) = 0\rbrace) = 0$.

**Note.** Section 13.10 uses Lₙ for the sample likelihood and ℓₙ for its logarithm. Section 13.10 Likelihood Ratio Test for Simple Hypotheses. Source passage: Ch_13/Ch_13.md, lines 405-417; manuscript p. 285.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
