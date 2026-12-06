[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition 11.1

**Depends on:** Definition (11.9 moment equation estimator)

**Statement.**
**Definition 11.1** The moment parameter $\beta$ is **identified** in $B$ if there is a unique $\beta _ {0} \in B$ which solves the moment equations

$$
    𝔼[m(X, \beta)]=0 .
$$

**Note (addendum).** Mathematical completion: Requires $𝔼\Vert m(X, \beta)\Vert \lt \infty$ for every $\beta \in B$ so $m _ {0}(\beta) := 𝔼[m(X, \beta)]$ is well-defined on $B$, with $m _ {0}(\beta _ {0}) = 0$ and $m _ {0}(\beta) \ne 0$ for all $\beta \in B \setminus \lbrace\beta _ {0}\rbrace$ (matching Newey and McFadden (1994, Lemma 2.3) with positive-definite weight $𝑾 = 𝑰 _ {k}$ and `hansen_2022_econometrics :: Definition (13.2 identification of moment equations)`). When $B$ is compact and $m _ {0}$ is continuous on $B$ (as in Theorem 11.3), point identification automatically implies well-separability $\inf _ {\beta \in B : \Vert\beta - \beta _ {0}\Vert \ge \epsilon}\Vert m _ {0}(\beta)\Vert \gt 0$ for every ${\epsilon \gt 0}$ (when nonempty, $\lbrace\beta \in B : \Vert\beta - \beta _ {0}\Vert \ge \epsilon\rbrace$ is compact and $\Vert m _ {0}\Vert$ is continuous and nonzero on it, so it attains a positive minimum there; this well-separation is the hypothesis of van der Vaart (1998, Theorem 5.9)); if $B$ is non-compact, well-separability is strictly stronger than point identification because $\Vert m _ {0}(\beta)\Vert$ can decay to ${0}$ as $\Vert\beta\Vert \to \infty$ (e.g., $m _ {0}(\beta) = \beta/(1 + \beta^{2})$ on $B = ℝ$).

**Note.** Section 11.10 Asymptotic Distribution for Moment Equations. Source passage: Ch_11/Ch_11.md, lines 728-732; manuscript p. 238.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
