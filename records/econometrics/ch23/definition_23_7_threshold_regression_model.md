[Econometrics: records](../README.md) / [`ch23`](README.md)

### Definition (23.7 threshold regression model)

**Depends on:** Definition (23.1 nonlinear regression model), Definition (23.1 regression kink model)

**Statement.**
A threshold regression model takes the form

$$
    \begin{aligned}
    Y & =\beta _ {1}^{\prime} X _ {1}+\beta _ {2}^{\prime} X _ {2} \mathbb{1}\lbrace Q \geq \gamma\rbrace+e \cr
    𝔼[e \mid X] & =0
    \end{aligned}
$$

where $X _ {1}$ and $X _ {2}$ are $k _ {1} \times 1$ and $k _ {2} \times 1$, respectively, and $Q$ is scalar. The variable $Q$ is called the **threshold variable** and $\gamma$ is called the **threshold**.

Typically, both $X _ {1}$ and $X _ {2}$ contain an intercept, and $X _ {2}$ and $Q$ are subsets of $X _ {1}$. In the latter case $\beta _ {2}$ is the change in the slope at the threshold. The threshold variable $Q$ should be either continuously distributed or ordinal.

In a full threshold specification $X _ {1}=X _ {2}=X$. In this case all coefficients switch at the threshold. This regression can alternatively be written as

$$
    Y= \begin{cases}\theta _ {1}^{\prime} X+e, & Q\lt\gamma \cr \theta _ {2}^{\prime} X+e, & Q \geq \gamma\end{cases}
$$

where $\theta _ {1}=\beta _ {1}$ and $\theta _ {2}=\beta _ {1}+\beta _ {2}$.

A simple yet full threshold model arises when there is only a single regressor $X$. The regression can be written as

$$
    Y=\alpha _ {1}+\beta _ {1} X+\alpha _ {2} \mathbb{1}\lbrace X \geq \gamma\rbrace+\beta _ {2} X \mathbb{1}\lbrace X \geq \gamma\rbrace+e .
$$

This resembles a Regression Kink model, but is more general as it allows for a discontinuity at $X=\gamma$. The Regression Kink model imposes the restriction $\alpha+\beta \gamma=0$.

**Note (printed slip).** The final sentence prints the continuity restriction for the Regression Kink model as $\alpha+\beta \gamma=0$; in the single-regressor display $Y=\alpha _ {1}+\beta _ {1} X+\alpha _ {2} \mathbb{1}\lbrace X \geq \gamma\rbrace+\beta _ {2} X \mathbb{1}\lbrace X \geq \gamma\rbrace+e$, continuity at $X=\gamma$ imposes $\alpha _ {2}+\beta _ {2} \gamma=0$.

**Note (addendum).** Mathematical completion: Let $X$ collect $(X _ {1}, X _ {2}, Q)$ so $𝔼[e \mid X _ {1}, X _ {2}, Q] = 0$ a.s., and restrict $\gamma$ to a compact interval $\Gamma = [\underline{\gamma}, \overline{\gamma}]$. Point identification of $(\beta _ {1}, \beta _ {2}, \gamma _ {0})$ requires three conditions: (1) a non-zero regime shift $\beta _ {2,0} \ne 0$ (if $\beta _ {2,0} = 0$, $m(X, \beta _ {1}, 0, \gamma) = \beta _ {1}^{\prime}X _ {1}$ is independent of $\gamma$ and $\gamma _ {0}$ is unidentified); (2) positive local probability mass around $\gamma _ {0}$ on which $\beta _ {2,0}^{\prime}X _ {2} \ne 0$, meaning $ℙ[\min(\gamma, \gamma _ {0}) \le Q \lt \max(\gamma, \gamma _ {0}) \text{ and } \beta _ {2,0}^{\prime}X _ {2} \ne 0] \gt 0$ for every $\gamma \in \Gamma \setminus \lbrace\gamma _ {0}\rbrace$ (for continuously distributed $Q$, $f _ {Q}(\gamma _ {0}) \gt 0$ and $𝔼[(\beta _ {2,0}^{\prime}X _ {2})^{2} \mid Q = \gamma _ {0}] \gt 0$; if $Q$ is ordinal/discrete, $\gamma _ {0}$ is point identified only when $\Gamma$ is restricted to the support points of $Q$, since all $\gamma$ strictly between adjacent support points induce the identical partition); and (3) positive definiteness of the stacked regime design matrix $𝔼[Z(\gamma)Z(\gamma)^{\prime}] \gt 0$ for $Z(\gamma) := (X _ {1}^{\prime}, X _ {2}^{\prime}\mathbb{1}\lbrace Q \ge \gamma\rbrace)^{\prime}$ across $\gamma \in \Gamma$ (in the full threshold model $X _ {1} = X _ {2} = X$, both $𝔼[XX^{\prime}\mathbb{1}\lbrace Q \lt \gamma\rbrace] \gt 0$ and $𝔼[XX^{\prime}\mathbb{1}\lbrace Q \ge \gamma\rbrace] \gt 0$, requiring $\underline{\gamma} \gt \inf\mathop{\mathrm{supp}}\nolimits(Q)$ and $\overline{\gamma} \le \sup\mathop{\mathrm{supp}}\nolimits(Q)$ and motivating interior quantile trimming in finite samples). Because $\gamma \mapsto \mathbb{1}\lbrace Q \ge \gamma\rbrace$ jumps at $\gamma = Q$, `Assumption 23.1` Part 2 and `Assumption 23.2` Part 3 fail samplewise, and consistency rests on VC-class uniform laws of large numbers (Chan (1993)).

**Note.** Section 23.7 Threshold Models. Source passage: Ch_23/Ch_23.md, lines 291-318; manuscript p. 780.

**Note (references).** (1) Chan, Kung-Sik (1993): “Consistency and limiting distribution of the least squares estimator of a threshold autoregressive model,” *The Annals of Statistics*, 21, 520-533. · [DOI 10.1214/aos/1176349040](https://doi.org/10.1214/aos/1176349040)
