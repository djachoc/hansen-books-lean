[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition 10.2

**Depends on:** Definition 10.1

**Statement.**
**Definition 10.2** A model is **correctly specified** when there is a unique parameter value $\theta _ {0} \in \Theta$ such that $f\left(x \mid \theta _ {0}\right)=f(x)$, the true data distribution. This parameter value $\theta _ {0}$ is called the **true parameter value**. The parameter $\theta _ {0}$ is **unique** if there is no other $\theta$ such that $f\left(x \mid \theta _ {0}\right)=f(x \mid \theta)$. A model is **mis-specified** if there is no parameter value $\theta \in \Theta$ such that $f(x \mid \theta)=f(x)$.

**Note (addendum).** Mathematical completion: Relative to a $\sigma$-finite dominating measure $\mu$ on $(𝒳, ℬ)$ with true distribution $P _ {0} \ll \mu$ ($dP _ {0}/d\mu = f$), equality of distributions $P _ {\theta} = P _ {0}$ means $f(x \mid \theta) = f(x)$ $\mu$-almost everywhere (Bass (2024, Theorem 13.4)) rather than pointwise at every $x \in 𝒳$, since modifying a density on a $\mu$-null set leaves $P _ {\theta}$ unchanged. Likewise, uniqueness of $\theta _ {0}$ is point identification of the parameterization $\theta \mapsto P _ {\theta}$ at $\theta _ {0}$ (Newey and McFadden (1994, Lemma 2.2)): $P _ {\theta} = P _ {\theta _ {0}}$ ($f(x \mid \theta) = f(x \mid \theta _ {0})$ $\mu$-a.e.) implies $\theta = \theta _ {0}$; compare `hansen_2022_econometrics :: Definition (22.3 population criterion and identification)`. Note also the logical trichotomy between the two printed sentences: when $P _ {0} = P _ {\theta _ {0}}$ for some $\theta _ {0} \in \Theta$ that is not unique ($\exists \theta _ {1} \ne \theta _ {0}$ with $P _ {\theta _ {1}} = P _ {0}$, as in `Example (10.2 normal mixture identification)`), the model is distributionally correctly specified ($P _ {0} \in \lbrace P _ {\theta} : \theta \in \Theta\rbrace$) yet fails point identification, falling strictly between the two stated clauses.

**Note.** Section 10.2 Parametric Model. Source passage: Ch_10/Ch_10.md, lines 31-31; manuscript p. 193.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
