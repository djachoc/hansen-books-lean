<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch08.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 3 entries (3 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (8.2 constrained SSE contours)

**Depends on:** Definition (8.2 constrained least squares)

**Statement.**
To illustrate we generated a random sample of 100 observations for the variables $\left(Y, X _ {1}, X _ {2}\right)$ and calculated the sum of squared errors function for the regression of $Y$ on $X _ {1}$ and $X _ {2}$. Figure 8.1 displays contour plots of the sum of squared errors function. The center of the contour plots is the least squares minimizer $\widehat{\beta} _ {\text {ols }}=(0.33,0.26)^{\prime}$. Suppose it is desired to estimate the coefficients subject to the constraint $\beta _ {1}+\beta _ {2}=1$. This constraint is displayed in the figure by the straight line. The constrained least squares estimator is the point on this straight line which yields the smallest sum of squared errors. This is the point which intersects with the lowest contour plot. The solution is the point where a contour plot is tangent to the constraint line and is marked as $\widetilde{\beta} _ {\text {cls }}=(0.52,0.48)^{\prime}$.

*[Figure 8.1: image not reproduced; see manuscript p. 198.]*
Figure 8.1: Constrained Least Squares Criterion

**Note (addendum).** Mathematical completion: With $\widehat{\beta} _ {\mathrm{ols}} = (0.33, 0.26)^{\prime}$, $𝑹 = (1, 1)^{\prime}$, and $c = 1$, the unconstrained sum discrepancy is $𝑹^{\prime}\widehat{\beta} _ {\mathrm{ols}} - c = 0.33 + 0.26 - 1 = -0.41$, and $\widetilde{\beta} _ {\mathrm{cls}} = (0.52, 0.48)^{\prime}$ satisfies $\widetilde{\beta} _ {\mathrm{cls},1} + \widetilde{\beta} _ {\mathrm{cls},2} = 1.00$ with update vector $\widetilde{\beta} _ {\mathrm{cls}} - \widehat{\beta} _ {\mathrm{ols}} = (0.19, 0.22)^{\prime}$. By (8.21), the level sets of $\mathop{\mathrm{SSE}}\nolimits(\beta) = \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta} _ {\mathrm{ols}}) + (\beta - \widehat{\beta} _ {\mathrm{ols}})^{\prime}(𝑿^{\prime}𝑿)(\beta - \widehat{\beta} _ {\mathrm{ols}})$ are concentric ellipses centered at $\widehat{\beta} _ {\mathrm{ols}}$ when $𝑿^{\prime}𝑿 \gt 0$, and at $\widetilde{\beta} _ {\mathrm{cls}}$ the ellipse gradient $\nabla\mathop{\mathrm{SSE}}\nolimits(\widetilde{\beta} _ {\mathrm{cls}}) = 2(𝑿^{\prime}𝑿)(\widetilde{\beta} _ {\mathrm{cls}} - \widehat{\beta} _ {\mathrm{ols}}) = -2𝑹\widetilde{\lambda} _ {\mathrm{cls}}$ is parallel to the line normal $𝑹 = (1, 1)^{\prime}$ (tangency). Notice that the CLS adjustment $(0.19, 0.22)^{\prime}$ differs from the unweighted Euclidean midpoint shift $(0.205, 0.205)^{\prime}$ because (8.9) projects obliquely along $\widehat{𝑸} _ {XX}^{-1}𝑹$, giving coordinate-shift ratio $(\widetilde{\beta} _ {\mathrm{cls},1} - \widehat{\beta} _ {\mathrm{ols},1})/(\widetilde{\beta} _ {\mathrm{cls},2} - \widehat{\beta} _ {\mathrm{ols},2}) = (\widehat{Q} _ {22} - \widehat{Q} _ {12})/(\widehat{Q} _ {11} - \widehat{Q} _ {12}) \approx 0.19/0.22$ and reflecting $\widehat{Q} _ {11} \gt \widehat{Q} _ {22}$ in the simulated sample.

**Note.** Section 8.2 Constrained Least Squares. Source passage: Ch_08/Ch_08.md, lines 121-124; manuscript p. 198.

---

### Example (8.9 heteroskedastic exclusion restriction)

**Depends on:** Result (8.9 exclusion restriction variances), Exercise 8.17

**Statement.**
To see this let's use the simple heteroskedastic example from Section 7.4. In that example, $Q _ {11}=Q _ {22}=1, Q _ {12}=\frac{1}{2}, \Omega _ {11}=\Omega _ {22}=1$, and $\Omega _ {12}=\frac{7}{8}$. We can calculate (see Exercise 8.17) that $Q _ {11 \cdot 2}=\frac{3}{4}$ and

$$
    \begin{aligned}
    & \mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {1}\right]=\frac{2}{3}  \qquad (8.32)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \mathop{\mathrm{avar}}\nolimits\left[\widetilde{\beta} _ {1}\right]=1  \qquad (8.33)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \mathop{\mathrm{avar}}\nolimits\left[\bar{\beta} _ {1}\right]=\frac{5}{8} . \qquad (8.34)
    \end{aligned}
$$

Thus the CLS estimator $\widetilde{\beta} _ {1}$ has a larger variance than the unrestricted least squares estimator $\widehat{\beta} _ {1}$! The minimum distance estimator has the smallest variance of the three, as expected.

What we have found is that when the estimation method is least squares, deleting the irrelevant variable $X _ {2}$ can actually increase estimation variance, or equivalently, adding an irrelevant variable can decrease the estimation variance.

**Note (addendum).** Mathematical completion: Checking the moment arithmetic explicitly (and noting a numerical slip in the corresponding Section 7.4 display of Chapter 7, which printed prefactor $\frac{9}{16}$ in place of $(\frac{4}{3})^{2} = \frac{16}{9}$ and $\frac{4}{3}$ in place of $\frac{16}{9}\cdot\frac{3}{8} = \frac{2}{3}$): from $Q _ {11} = Q _ {22} = 1$ and $Q _ {12} = \frac{1}{2}$, we get $Q _ {11 \cdot 2} = 1 - (\frac{1}{2})^{2} = \frac{3}{4}$ and $𝑸 _ {XX}^{-1} = \frac{4}{3}\bigl[\substack{1\cr -1/2}\mkern4mu \substack{-1/2\cr 1}\bigr]$; combining with $\Omega = \bigl[\substack{1\cr 7/8}\mkern4mu \substack{7/8\cr 1}\bigr]$ gives $𝑽 _ {\beta} = 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1} = \bigl[\substack{2/3\cr 1/6}\mkern4mu \substack{1/6\cr 2/3}\bigr]$. Hence $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {1}] = V _ {11} = \frac{2}{3}$ in (8.32), $\mathop{\mathrm{avar}}\nolimits[\widetilde{\beta} _ {1}] = Q _ {11}^{-2}\Omega _ {11} = 1$ in (8.33), and $\bar{\beta} _ {1} = \widehat{\beta} _ {1} - \widehat{V} _ {12}\widehat{V} _ {22}^{-1}\widehat{\beta} _ {2} = \widehat{\beta} _ {1} - (\frac{1}{4} + o _ {p}(1))\widehat{\beta} _ {2}$ yields $\mathop{\mathrm{avar}}\nolimits[\bar{\beta} _ {1}] = V _ {11} - V _ {12}^{2}/V _ {22} = \frac{2}{3} - \frac{1/36}{2/3} = \frac{5}{8}$ in (8.34). More generally, for standardized scalar regressors ($Q _ {11} = Q _ {22} = 1$, $Q _ {12} = \rho \in (-1, 1) \setminus \lbrace0\rbrace$) with $\Omega _ {11} = \Omega _ {22} = 1$ and $\vert\Omega _ {12}\vert \le 1$, $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {1}] = (1 - \rho^{2})^{-2}(1 - 2\rho\Omega _ {12} + \rho^{2}) \lt 1 = \mathop{\mathrm{avar}}\nolimits[\widetilde{\beta} _ {1}]$ occurs whenever $2\rho\Omega _ {12} \gt \rho^{2}(3 - \rho^{2})$ (at $\rho = \frac{1}{2}$, whenever $\Omega _ {12} \gt \frac{11}{16}$, satisfied here by $\Omega _ {12} = \frac{7}{8} = \frac{14}{16}$).

**Note.** Section 8.9 works the numerical example from Section 7.4 and refers the arithmetic to Exercise 8.17 (UNVERIFIED). This passage also supplies the argument for the variance reversal result. Section 8.9 Exclusion Restriction Revisited. Source passage: Ch_08/Ch_08.md, lines 583-605; manuscript p. 207.

---

### Example (Section 8.12 Mankiw Romer and Weil 1992)

**Depends on:** Definition (8.2 constrained least squares), Definition (8.8 efficient minimum distance estimator), Definition (8.7 CLS covariance estimator and standard errors), Definition (8.10 EMD covariance estimator and standard errors)

**Statement.**
We illustrate the methods by replicating some of the estimates reported in a well-known paper by Mankiw, Romer, and Weil (1992). The paper investigates the implications of the Solow growth model using cross-country regressions. A key equation in their paper regresses the change between 1960 and 1985 in log GDP per capita on (1) log GDP in 1960, (2) the log of the ratio of aggregate investment to GDP, (3) the log of the sum of the population growth rate $n$, the technological growth rate $g$, and the rate of depreciation $\delta$, and (4) the log of the percentage of the working-age population that is in secondary school (*School*), the latter a proxy for human-capital accumulation.

Table 8.1: Estimates of Solow Growth Model

| &nbsp; | $\widehat{\beta} _ {\text {ols }}$ | $\widehat{\beta} _ {\mathrm{cls}}$ | $\widehat{\beta} _ {\text {emd }}$ |
| :--- | :--- | :--- | :--- |
| $\log G D P _ {1960}$ | -0.29 (0.05) | -0.30 (0.05) | -0.30 (0.05) |
| $\log \frac{I}{G D P}$ | 0.52 (0.11) | 0.50 (0.09) | 0.46 (0.08) |
| $\log (n+g+\delta)$ | -0.51 (0.24) | -0.74 (0.08) | -0.71 (0.07) |
| log(School) | 0.23 (0.07) | 0.24 (0.07) | 0.25 (0.06) |
| Intercept | 3.02 (0.74) | 2.46 (0.44) | 2.48 (0.44) |


Standard errors are heteroskedasticity-consistent

The data is available on the textbook webpage in the file `MRW1992`.

The sample is 98 non-oil-producing countries and the data was reported in the published paper. As $g$ and $\delta$ were unknown the authors set $g+\delta=0.05$. We report least squares estimates in the first column of Table 8.1. The estimates are consistent with the Solow theory due to the positive coefficients on investment and human capital and negative coefficient for population growth. The estimates are also consistent with the convergence hypothesis (that income levels tend towards a common mean over time) as the coefficient on intial GDP is negative.

The authors show that in the Solow model the $2^{\mathit{nd}}, 3^{\mathit{rd}}$ and $4^{\mathit{th}}$ coefficients sum to zero. They reestimated the equation imposing this constraint. We present constrained least squares estimates in the second column of Table 8.1 and efficient minimum distance estimates in the third column. Most of the coefficients and standard errors only exhibit small changes by imposing the constraint. The one exception is the coefficient on log population growth which increases in magnitude and its standard error decreases substantially. The differences between the CLS and EMD estimates are modest.

We now present Stata, R and MATLAB code which implements these estimates.

You may notice that the Stata code has a section which uses the Mata matrix programming language. This is used because Stata does not implement the efficient minimum distance estimator, so needs to be separately programmed. As illustrated here, the Mata language allows a Stata user to implement methods using commands which are quite similar to MATLAB.

**Stata do File**

```
use "MRW1992.dta", clear
gen lndY = log(Y85)-log(Y60)
gen lnY60 = log(Y60)
gen lnI = log(invest/100)
gen lnG = log(pop_growth/100+0.05)
gen lnS = log(school/100)
* Unrestricted regression
reg lndY lnY60 lnI lnG lnS if N==1, r
* Store result for efficient minimum distance
mat b = e(b)’
scalar k = e(rank)
mat V = e(V)
* Constrained regression
constraint define 1 lnI+lnG+lnS=0
cnsreg lndY lnY60 lnI lnG lnS if N==1, constraints(1) r
* Efficient minimum distance
mata{
    data = st_data(.,("lnY60","lnI","lnG","lnS","lndY","N"))
    data_select = select(data,data[.,6]:==1)
    y = data_select[.,5]
    n = rows(y)
    x = (data_select[.,1..4],J(n,1,1))
    k = cols(x)
    invx = invsym(x’*x)
    b_ols = st_matrix("b")
    V_ols = st_matrix("V")
    R = (0 \ 1 \ 1 \ 1 \ 0)
    b_emd = b_ols-V_ols*R*invsym(R’*V_ols*R)*R’*b_ols
    e_emd = J(1,k,y-x*b_emd)
    xe_emd = x:*e_emd
    xe_emd’*xe_emd
    V2 = (n/(n-k+1))*invx*(xe_emd’*xe_emd)*invx
    V_emd = V2 - V2*R*invsym(R’*V2*R)*R’*V2
    se_emd = diagonal(sqrt(V_emd))
    st_matrix("b_emd",b_emd)
    st_matrix("se_emd",se_emd)}
mat list b_emd
mat list se_emd
```

**R Program File**

```
data <- read.table("MRW1992.txt",header=TRUE)
N <- matrix(data$N,ncol=1)
lndY <- matrix(log(data$Y85)-log(data$Y60),ncol=1)
lnY60 <- matrix(log(data$Y60),ncol=1)
lnI <- matrix(log(data$invest/100),ncol=1)
lnG <- matrix(log(data$pop_growth/100+0.05),ncol=1)
lnS <- matrix(log(data$school/100),ncol=1)
xx <- as.matrix(cbind(lnY60,lnI,lnG,lnS,matrix(1,nrow(lndY),1)))
x <- xx[N==1,]
y <- lndY[N==1]
n <- nrow(x)
k <- ncol(x)
# Unrestricted regression
invx <-solve(t(x)%*%x)
b_ols <- solve((t(x)%*%x),(t(x)%*%y))
e_ols <- rep((y-x%*%beta_ols),times=k)
xe_ols <- x*e_ols
V_ols <- (n/(n-k))*invx%*%(t(xe_ols)%*%xe_ols)%*%invx
se_ols <- sqrt(diag(V_ols))
print(beta_ols)
print(se_ols)
# Constrained regression
R <- c(0,1,1,1,0)
iR <- invx%*%R%*%solve(t(R)%*%invx%*%R)%*%t(R)
b_cls <- b_ols - iR%*%b_ols
e_cls <- rep((y-x%*%b_cls),times=k)
xe_cls <- x*e_cls
V_tilde <- (n/(n-k+1))*invx%*%(t(xe_cls)%*%xe_cls)%*%invx
V_cls <- V_tilde - iR%*%V_tilde - V_tilde%*%t(iR) +iR%*%V_tilde%*%t(iR)
print(b_cls)print(se_cls)
# Efficient minimum distance
Vr <- V_ols%*%R%*%solve(t(R)%*%V_ols%*%R)%*%t(R)
b_emd <- b_ols - Vr%*%b_ols
e_emd <- rep((y-x%*%b_emd),times=k)
xe_emd <- x*e_emd
V2 <- (n/(n-k+1))*invx%*%(t(xe_emd)%*%xe_emd)%*%invx
V_emd <- V2 - V2%*%R%*%solve(t(R)%*%V2%*%R)%*%t(R)%*%V2
se_emd <- sqrt(diag(V_emd))
```

**MATLAB Program File**

```
data = xlsread(’MRW1992.xlsx’);
N = data(:,1);
Y60 = data(:,4);
Y85 = data(:,5);
pop_growth = data(:,7);
invest = data(:,8);
school = data(:,9);
lndY = log(Y85)-log(Y60);
lnY60 = log(Y60);
lnI = log(invest/100);
lnG = log(pop_growth/100+0.05);
lnS = log(school/100);
xx = [lnY60,lnI,lnG,lnS,ones(size(lndY,1),1)];
x = xx(N==1,:);
y = lndY(N==1);
[n,k] = size(x);
% Unrestricted regression
invx = inv(x’*x);
beta_ols = (x’*x)\(x’*y);
xe_ols = x.*(y-x*beta_ols);
V_ols = (n/(n-k))*invx*(xe_ols’*xe_ols)*invx;
se_ols = sqrt(diag(V_ols));
display(beta_ols);
display(se_ols);
% Constrained regression
R = [0;1;1;1;0];
iR = invx*R*inv(R’*invx*R)*R’;
beta_cls = beta_ols - iR*beta_ols;
xe_cls = x.*(y-x*beta_cls);
V_tilde = (n/(n-k+1))*invx*(xe_cls’*xe_cls)*invx;
V_cls = V_tilde - iR*V_tilde - V_tilde*(iR’) + iR*V_tilde*(iR’);
se_cls = sqrt(diag(V_cls));
display(beta_cls);display(se_cls);
% Efficient minimum distance
beta_emd = beta_ols-V_ols*R*inv(R’*V_ols*R)*R’*beta_ols;
xe_emd = x.*(y-x*beta_emd);
V2 = (n/(n-k+1))*invx*(xe_emd’*xe_emd)*invx;
V_emd = V2 - V2*R*inv(R’*V2*R)*R’*V2;
se_emd = sqrt(diag(V_emd));
display(beta_emd);display(se_emd);
```

**Note (printed slip).** Table 8.1 heads the CLS and EMD columns with hatted coefficients; the text writes these two restricted estimators with a tilde.

**Note (printed slip).** R Program File: the line `e_ols <- rep((y-x%*%beta_ols),times=k)` uses `beta_ols`, which is never assigned; the coefficient vector assigned on the line above is `b_ols`. The listing does not run as printed.

**Note (printed slip).** R Program File: `print(beta_ols)` should print `b_ols`, for the same reason.

**Note (printed slip).** R Program File: the line `print(b_cls)print(se_cls)` runs two calls together, and `se_cls` is never computed (the listing stops at `V_cls`).

**Note (addendum).** Mathematical completion: With $n = 98$, $k = 5$ (four slopes plus intercept), and $q = 1$ constraint $\beta _ {2} + \beta _ {3} + \beta _ {4} = 0$ ($𝑹 = (0, 1, 1, 1, 0)^{\prime}$, $c = 0$), the degrees of freedom are $n - k = 93$ for OLS and $n - k + q = 94$ for CLS and EMD, and the reported point estimates in Table 8.1 satisfy $0.52 - 0.51 + 0.23 = 0.24 \ne 0$ (OLS), ${0.50} - 0.74 + 0.24 = 0.00$ (CLS), and ${0.46} - 0.71 + 0.25 = 0.00$ (EMD). Notice a subtle scaling equivalence in the Stata, R, and MATLAB implementations: whereas (8.25) in the text is written in terms of the $O(1)$ asymptotic covariance estimator $\widehat{𝑽} _ {\beta} = \widehat{𝑸} _ {XX}^{-1}\widehat{\Omega}\widehat{𝑸} _ {XX}^{-1}$, the programs pass the $O(n^{-1})$ finite-sample HC1 covariance matrix `V_ols = (n/(n-k))*(X'X)^{-1}(sum X_i X_i' e_hat_i^2)(X'X)^{-1} = n^{-1} V_hat_beta`; because $𝑴 \mapsto 𝑴𝑹(𝑹^{\prime}𝑴𝑹)^{-1}$ is homogeneous of degree ${0}$ under positive scalar multiplication $𝑴 \mapsto \alpha 𝑴$ (${\alpha \gt 0}$), both $n^{-1}$ and $n/(n - k)$ cancel identically in `b_emd`, while `V2 = (n/(n-k+1))*invx*(xe_emd'*xe_emd)*invx` equals $n^{-1}\widetilde{𝑽} _ {\beta}$ so `sqrt(diag(V_emd))` matches the standard error $\sqrt{n^{-1}[\widetilde{𝑽} _ {\beta,\mathrm{emd}}] _ {jj}}$ in (8.36) (in the Mata listing, `diagonal(sqrt(V_emd))` applies elementwise `sqrt` before extracting the diagonal, yielding missing values on negative off-diagonal entries of `V_emd` though leaving the nonnegative diagonal intact).

**Note.** Section 8.12 Example: Mankiw, Romer and Weil (1992). Source passage: Ch_08/Ch_08.md, lines 654-808; manuscript p. 208-212.

**Note (references).** (1) Mankiw, N. Gregory, David Romer, and David N. Weil (1992): “A contribution to the empirics of economic growth,” *The Quarterly Journal of Economics*, 107, 407-437. · [DOI 10.2307/2118477](https://doi.org/10.2307/2118477)
