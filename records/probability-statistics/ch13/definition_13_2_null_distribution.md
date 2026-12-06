[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition (13.2 null distribution)

**Depends on:** Definition (13.1 sampling model and parameter space), Definition 13.1

**Statement.**
A hypothesis is a restriction on the distribution $F$. Let $F _ {0}$ be the distribution of $X$ under $ℍ _ {0}$. The set of null distributions $F _ {0}$ can be a singleton (a single distribution function), a parametric family, or a nonparametric family. The set is a singleton when $F(x \mid \theta)$ is parametric with $\theta$ fully determined by $ℍ _ {0}$. In this case $F _ {0}$ is the single model $F\left(x \mid \theta _ {0}\right)$. The set $F _ {0}$ is a parametric family when there are remaining free parameters. For example, if the model is $\mathrm{N}\left(\theta, \sigma^{2}\right)$ and $ℍ _ {0}: \theta=0$ then $F _ {0}$ is the class of models $\mathrm{N}\left(0, \sigma^{2}\right)$. This is a class as it varies across variance parameters $\sigma^{2}$. The set $F _ {0}$ is nonparametric when $F$ is nonparametric. For example, suppose that $F$ is the class of random variables with a finite mean. This is a nonparametric family. Consider the hypothesis $ℍ _ {0}: 𝔼[X]=0$. In this case the set $F _ {0}$ is the class of mean-zero random variables .

**Note (addendum).** Mathematical completion: Distinguish type-theoretically between the **null class** $ℱ _ {0} = \lbrace F \in ℱ : ℍ _ {0} \text{ holds}\rbrace \subseteq ℱ$ (introduced with distinct script notation in Section 13.17, `Definition 13.10`) and an individual **null distribution** $F _ {0} \in ℱ _ {0}$: this passage uses $F _ {0}$ for both when $ℱ _ {0} = \lbrace F _ {0}\rbrace$ is a singleton (`Definition 13.3`) and when $ℱ _ {0}$ is a composite family (`Definition 13.4`). In the parametric normal example $ℱ _ {0} = \lbrace\mathrm{N}(0, \sigma^{2}) : \sigma^{2} \gt 0\rbrace$, nondegeneracy requires $\sigma^{2} \in (0, \infty)$, and in the nonparametric mean-zero example $ℱ _ {0} = \lbrace F \in ℱ : \int _ {ℝ} \vert x\vert\thinspace dF(x) \lt \infty \text{ and } \int _ {ℝ} x\thinspace dF(x) = 0\rbrace$, finite first absolute moment (`Definition (9.5 integrable random variable)`) is required for $𝔼[X]$ to be well-defined.

**Note.** Section 13.2 Hypotheses. Source passage: Ch_13/Ch_13.md, lines 43-43; manuscript p. 272-273.
