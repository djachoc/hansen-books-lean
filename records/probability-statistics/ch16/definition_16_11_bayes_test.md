[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Definition (16.11 Bayes test)

**Depends on:** Definition (16.11 posterior model probability)

**Statement.**
A Bayes test selects the model with the highest posterior probability. Since the denominator of this expression is common across models, this is equivalent to selecting the model with the highest value of $\pi _ {j} m _ {j}(X)$. When all models are given equal prior probability (which is common for an agnostic Bayesian hypothesis test) this is the same as selecting the model with the highest marginal likelihood $m _ {j}(X)$.

**Note (addendum).** Mathematical completion: Assuming $0 \lt \sum _ {i=1}^{J} \pi _ {i}m _ {i}(X) \lt \infty$, multiplying $\pi _ {j}(X)$ by the strictly positive common denominator preserves maximizers: $\mathop{\mathrm{argmax}}\nolimits _ {1 \le j \le J} \pi _ {j}(X) = \mathop{\mathrm{argmax}}\nolimits _ {1 \le j \le J} \pi _ {j}m _ {j}(X)$ (and equals $\mathop{\mathrm{argmax}}\nolimits _ {1 \le j \le J} m _ {j}(X)$ under uniform prior model probabilities $\pi _ {1} = \dots = \pi _ {J} = 1/J$), supplemented by a deterministic tie-breaking rule (e.g. smallest index $j$) to ensure sample measurability when the maximum is non-unique. Decision-theoretically, selecting $\widehat{j}(X) \in \mathop{\mathrm{argmax}}\nolimits _ {1 \le j \le J} \pi _ {j}(X)$ is the exact Bayes rule (`Definition (16.4 Bayes Risk)`) under symmetric ${0}\text{-}{1}$ model-selection loss $\ell(d, j) = \mathbb{1}\lbrace d \ne j\rbrace$ ($d, j \in \lbrace1, \dots, J\rbrace$), since posterior expected loss $R(d \mid X) = \sum _ {j \ne d} \pi _ {j}(X) = 1 - \pi _ {d}(X)$ is minimized by maximizing $\pi _ {d}(X)$ (more generally, for $J = 2$ with asymmetric false-rejection losses $\ell(2, 1) = c _ {21} \gt 0$ and $\ell(1, 2) = c _ {12} \gt 0$, $R(2 \mid X) \lt R(1 \mid X) \iff \pi _ {2}(X)/\pi _ {1}(X) \gt c _ {21}/c _ {12}$); via Laplace approximation (`hansen_2022_econometrics :: Theorem 28.1`), maximizing $\pi _ {j}(X)$ is asymptotically equivalent up to $O _ {p}(1)$ to minimizing $\mathrm{BIC} _ {j}$ (`hansen_2022_econometrics :: Result (28.3 BIC as approximate Bayes model selection)`).

**Note.** Section 16.11 Bayesian Hypothesis Testing. Source passage: Ch_16/Ch_16.md, lines 555-555; manuscript p. 331.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
