[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.5 spline regression model and sieve basis)

**Depends on:** Definition (20.1 linear series regression model and projection approximation), Definition (20.2 basis transformations and linear series expansion)

**Statement.**
A **spline** is a piecewise polynomial. Typically the order of the polynomial is pre-selected to be linear, quadratic, or cubic. The flexibility of the model is determined by the number of polynomial segments. The join points between the segments are called **knots**.

To impose smoothness and parsimony it is common to constrain the spline function to have continuous derivatives up to the order of the spline. Thus a linear spline is constrained to be continuous, a quadratic spline is constrained to have a continuous first derivative, and a cubic spline is constrained to have continuous first and second derivatives.

A simple way to construct a regression spline is as follows. A linear spline with one knot $\tau$ is

$$
    m _ {K}(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2}(x-\tau) \mathbb{1}\lbrace x \geq \tau\rbrace .
$$

To see that this is a linear spline, observe that for $x \leq \tau$ the function $m _ {K}(x)=\beta _ {0}+\beta _ {1} x$ is linear with slope $\beta _ {1}$; for $x \geq \tau$ the function $m _ {K}(x)$ is linear with slope $\beta _ {1}+\beta _ {2}$; and the function is continuous at $x=\tau$. Note that $\beta _ {2}$ is the change in the slope at $\tau$. A linear spline with two knots $\tau _ {1}\lt\tau _ {2}$ is

$$
    m _ {K}(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2}\left(x-\tau _ {1}\right) \mathbb{1}\left\lbrace x \geq \tau _ {2}\right\rbrace+\beta _ {3}\left(x-\tau _ {2}\right) \mathbb{1}\left\lbrace x \geq \tau _ {2}\right\rbrace .
$$

A quadratic spline with one knot is

$$
    m _ {K}(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2} x^{2}+\beta _ {3}(x-\tau)^{2} \mathbb{1}\lbrace x \geq \tau\rbrace .
$$

To see that this is a quadratic spline, observe that for $x \leq \tau$ the function is the quadratic $\beta _ {0}+\beta _ {1} x+\beta _ {2} x^{2}$ with second derivative $m _ {K}^{\prime \prime}(\tau)=2 \beta _ {2}$; for $x \geq \tau$ the second derivative is $m _ {K}^{\prime \prime}(\tau)=2\left(\beta _ {2}+\beta _ {3}\right)$; so $2 \beta _ {3}$ is the
change in the second derivative at $\tau$. The first derivative at $x=\tau$ is the continuous function $m _ {K}^{\prime}(\tau)=$ $\beta _ {1}+2 \beta _ {2} \tau$.

In general, a $p^{\text {th }}$-order spline with $N$ knots $\tau _ {1}\lt\tau _ {2}\lt\cdots\lt\tau _ {N}$ is

$$
    m _ {K}(x)=\sum _ {j=0}^{p} \beta _ {j} x^{j}+\sum _ {k=1}^{N} \beta _ {p+k}\left(x-\tau _ {k}\right)^{p} \mathbb{1}\left\lbrace x \geq \tau _ {k}\right\rbrace
$$

which has $K=N+p+1$ coefficients.

The implied **spline regression model** for the random pair $(Y, X)$ is (20.2) where

$$
    X _ {K}=X _ {K}(X)=\left(\begin{array}{c}
    1 \cr
    X \cr
    \vdots \cr
    X^{p} \cr
    \left(X-\tau _ {1}\right)^{p} \mathbb{1}\left\lbrace X \geq \tau _ {1}\right\rbrace \cr
    \vdots \cr
    \left(X-\tau _ {N}\right)^{p} \mathbb{1}\left\lbrace X \geq \tau _ {N}\right\rbrace
    \end{array}\right) .
$$

In practice a spline will depend critically on the choice of the knots $\tau _ {k}$. When $X$ is bounded with an approximately uniform distribution it is common to space the knots evenly so all segments have the same length. When the distribution of $X$ is not uniform an alternative is to set the knots at the quantiles $j /(N+1)$ so that the probability mass is equalized across segments. A third alternative is to set the knots at the points where $m(x)$ has the greatest change in curvature (see Schumaker (2007), Chapter 7). In all cases the set of knots $\tau _ {j}$ can change with $K$. Therefore a spline is a special case of an approximation of the form

$$
    m _ {K}(x)=\beta _ {1} \tau _ {1 K}(x)+\beta _ {2} \tau _ {2 K}(x)+\cdots+\beta _ {K} \tau _ {K K}(x)
$$

where the **basis transformations** $\tau _ {j K}(x)$ depend on both $j$ and $K$. Many authors call such approximations a **sieve** rather than a series because the basis transformations change with $K$. This distinction is not critical to our treatment so for simplicity we refer to splines as series regression models.

**Referenced equations:**

$$
    Y=X _ {K}^{\prime} \beta _ {K}+e _ {K} \qquad (20.2)
$$

**Note (printed slip).** The display for a linear spline with two knots $\tau _ 1 \lt \tau _ 2$ prints $\beta _ 2 (x - \tau _ 1) \mathbb{1}\lbrace x \geq \tau _ 2\rbrace$ in the first truncated linear term; read $\beta _ 2 (x - \tau _ 1) \mathbb{1}\lbrace x \geq \tau _ 1\rbrace$.

**Note (addendum).** Mathematical completion: On $[a, b]$ with strictly ordered interior knots $a \lt \tau _ {1} \lt \cdots \lt \tau _ {N} \lt b$, the space $𝒮 _ {p}(\tau _ {1}, \dots, \tau _ {N})$ of functions $g : [a, b] \to ℝ$ that are $\text{degree-}\le p$ polynomials on each subinterval $[\tau _ {m-1}, \tau _ {m}]$ ($\tau _ {0} := a$, $\tau _ {N+1} := b$) and belong to $C^{p-1}([a, b])$ (for $p \ge 1$) has vector-space dimension $K = p + 1 + N$ and is spanned by the truncated-power basis $(1, x, \dots, x^{p}, (x - \tau _ {1}) _ {+}^{p}, \dots, (x - \tau _ {N}) _ {+}^{p})^{\prime}$ where $(u) _ {+}^{p} := u^{p}\mathbb{1}\lbrace u \ge 0\rbrace$ (for $p = 0$, interpret $0^{0} := 1$ so $(u) _ {+}^{0} = \mathbb{1}\lbrace u \ge 0\rbrace$): indeed, $(x - \tau _ {m}) _ {+}^{p} \in C^{p-1}(ℝ)$ has $p$-th derivative jump $p!$ across $\tau _ {m}$, and linear independence follows inductively from $\tau _ {1} \lt \cdots \lt \tau _ {N}$. By `Definition (20.2 basis transformations and linear series expansion)`, an invertible linear change of basis maps the truncated-power basis to the normalized Curry-Schoenberg B-spline basis $(B _ {1,p+1}(x), \dots, B _ {K,p+1}(x))^{\prime}$ (Li and Racine (2007, Section 15.1); Schumaker (2007, Theorem 4.9)), which satisfies $B _ {j,p+1}(x) \ge 0$, $\sum _ {j=1}^{K} B _ {j,p+1}(x) = 1$ on $[a, b]$, and compact support on at most $p + 1$ adjacent knot intervals, yielding banded well-conditioned Gram matrices without changing $\widehat{m} _ {K}(x)$.

**Note.** Defines $p^{\text{th}}$-order regression splines with $N$ knots $\tau _ 1 \lt \cdots \lt \tau _ N$ in the truncated power basis ($K = N + p + 1$ coefficients), knot placement rules (uniform, quantile, curvature-based), and sieve expansions whose basis transformations $\tau _ {j K}(x)$ vary with $K$. Section 20.5 Splines. Source passage: Ch_20/Ch_20.md, lines 172-225; manuscript p. 711-712.

**Note (references).** (1) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (2) Schumaker, Larry L. (2007): *Spline Functions: Basic Theory*, Third Edition, Cambridge University Press. · [DOI 10.1017/cbo9780511618994](https://doi.org/10.1017/cbo9780511618994)
