[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.16 sparse dummy variables)

**Depends on:** none

**Statement.**
The heteroskedasticity-robust covariance matrix estimators can be quite imprecise in some contexts. One is in the presence of **sparse dummy variables** – when a dummy variable only takes the value 1 or 0 for very few observations. In these contexts one component of the covariance matrix is estimated on just those few observations and will be imprecise. This is effectively hidden from the user.

To see the problem, let $D$ be a dummy variable (takes on the values 1 and 0 ) and consider the dummy variable regression

$$
    Y=\beta _ {1} D+\beta _ {2}+e . \qquad (4.45)
$$

The number of observations for which $D _ {i}=1$ is $n _ {1}=\sum _ {i=1}^{n} D _ {i}$. The number of observations for which $D _ {i}=0$ is $n _ {2}=n-n _ {1}$. We say the design is **sparse** if $n _ {1}$ or $n _ {2}$ is small.

**Note (addendum).** Mathematical completion: In the two-regressor dummy model (4.45) with $X _ {i} = (D _ {i}, 1)' \in \lbrace0, 1\rbrace \times \lbrace1\rbrace$, $n _ {1} = \sum _ {i=1}^{n}D _ {i}$, and $n _ {2} = n - n _ {1}$, $𝑿'𝑿 = \bigl[\substack{n _ {1}\cr n _ {1}}\mkern4mu \substack{n _ {1}\cr n}\bigr]$ has determinant $n _ {1}n - n _ {1}^{2} = n _ {1}n _ {2}$, so $\mathop{\mathrm{rank}}\nolimits(𝑿) = 2 \iff 1 \le n _ {1} \le n - 1$ ($n _ {1} \ge 1$ and $n _ {2} \ge 1$). For $1 \le n _ {1} \le n - 1$, leverages equal $h _ {i i} = n _ {1}^{-1}$ when $D _ {i} = 1$ and $h _ {i i} = n _ {2}^{-1}$ when $D _ {i} = 0$, so $\bar{h} = \max(n _ {1}^{-1}, n _ {2}^{-1}) \lt 1 \iff \min(n _ {1}, n _ {2}) \ge 2$, and under conditional group variances $\sigma _ {1}^{2}, \sigma _ {0}^{2}$, $V _ {\widehat{\beta} _ {1}} = \frac{\sigma _ {1}^{2}}{n _ {1}} + \frac{\sigma _ {0}^{2}}{n _ {2}}$ has effective sample size $\min(n _ {1}, n _ {2})$ rather than $n$.

**Note.** Section 4.16 Estimation with Sparse Dummy Variables. Source passage: Ch_04/Ch_04.md, lines 1053-1061; manuscript p. 117-118.
