[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition (11.13 empirical quantile)

**Depends on:** Definition 11.2, Definition (11.12 empirical distribution function)

**Statement.**
The empirical analog of $q(\alpha)$ given a univariate sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ is the **empirical quantile**, which is obtained by replacing $F(x)$ with the empirical distribution function $F _ {n}(x)$. Thus

$$
    \widehat{q}(\alpha)=\inf \left\lbrace x: F _ {n}(x) \geq \alpha\right\rbrace .
$$

**Note (addendum).** Mathematical completion: For every nonempty sample $\lbrace X _ {1}, \dots, X _ {n}\rbrace \subset ℝ$ ($n \ge 1$) and every $\alpha \in (0, 1]$ (including $\alpha = 1$, since $F _ {n}(\max _ {i}X _ {i}) = 1$), the set $\lbrace x \in ℝ : F _ {n}(x) \ge \alpha\rbrace$ is nonempty and bounded below by $\min _ {i}X _ {i}$, and right-continuity of $F _ {n}$ ensures the infimum is attained with the exact sample Galois equivalence $\widehat{q}(\alpha) \le x \iff \alpha \le F _ {n}(x)$ for all $x \in ℝ$ (van der Vaart (1998, Lemma 21.1); for $\alpha \in (0, 1)$, $\widehat{q}(\alpha)$ is the smallest minimizer of the sample check loss $n^{-1}\sum _ {i=1}^{n}\rho _ {\alpha}(X _ {i} - \theta)$ in `hansen_2022_econometrics :: Definition (24.6 quantile regression estimator)` with $X _ {i} \equiv 1$).

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 924-928; manuscript p. 242.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
