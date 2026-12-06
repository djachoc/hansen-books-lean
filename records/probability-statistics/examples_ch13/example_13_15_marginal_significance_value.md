[Probability and Statistics: records](../README.md) / [`examples_ch13`](README.md)

### Example (13.15 marginal significance value)

**Depends on:** Result (13.15 p-value rejection rule)

**Statement.**
A p-value can be interpreted as the "marginal significance value". That is, it tells you how small $\alpha$ would need to be in order to reject the null hypothesis. Suppose, for example, that $p=0.11$. This tells you that if $\alpha=0.12$ you would have "rejected" the null hypothesis, but not if $\alpha=0.10$. On the other hand, suppose that $p=0.005$. This tells you that you would have rejected the null for $\alpha$ as small as 0.006. Thus the p-value can be interpreted as the "degree of evidence" against the null hypothesis. The smaller the p-value, the stronger the evidence.

**Note (addendum).** Mathematical completion: Formally, given any nested family of $\text{level-}\alpha$ rejection regions $\lbrace R(\alpha) : \alpha \in (0, 1)\rbrace$ ($R(\alpha _ {1}) \subseteq R(\alpha _ {2})$ for $\alpha _ {1} \le \alpha _ {2}$ and $\sup _ {F _ {0} \in ℱ _ {0}} P _ {F _ {0}}^{\otimes n}(R(\alpha)) \le \alpha$; Lehmann and Romano (2005, Problem 3.9)), the marginal significance level is the variational functional $\widehat{p}(X) := \inf\lbrace\alpha \in (0, 1) : X \in R(\alpha)\rbrace$ ($\inf \emptyset := 1$). Nesting implies $\lbrace\widehat{p}(X) \lt \alpha\rbrace \subseteq R(\alpha) \subseteq \lbrace\widehat{p}(X) \le \alpha\rbrace$, and for every $u \in (0, 1)$, $\lbrace\widehat{p}(X) \le u\rbrace = \bigcap _ {m=1}^{\infty} R(\min\lbrace u + 1/m, 1\rbrace)$ yields uniform super-uniformity $\sup _ {F _ {0} \in ℱ _ {0}} P _ {F _ {0}}^{\otimes n}(\lbrace\widehat{p}(X) \le u\rbrace) \le \inf _ {m \ge 1} \min\lbrace u + 1/m, 1\rbrace = u$.

**Note.** Section 13.15 P-Value. Source passage: Ch_13/Ch_13.md, lines 606-606; manuscript p. 290.

**Note (references).** (1) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X)
