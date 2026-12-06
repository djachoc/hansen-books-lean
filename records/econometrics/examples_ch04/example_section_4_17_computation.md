[Econometrics: records](../README.md) / [`examples_ch04`](README.md)

### Example (Section 4.17 Computation)

**Depends on:** Definition 4.2, Definition (4.13 homoskedastic covariance matrix estimator), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators), Example (Section 3.25 Programming)

**Statement.**
We illustrate methods to compute standard errors for equation (3.13) extending the code of Section 3.25.

**Stata do File (continued)**

```stata
*       Homoskedastic formula (4.35):
reg wage education experience exp2 if (mnwf == 1)
*       HC1 formula (4.37):
reg wage education experience exp2 if (mnwf == 1), r
*       HC2 formula (4.38):
reg wage education experience exp2 if (mnwf == 1), vce(hc2)
*       HC3 formula (4.39):
reg wage education experience exp2 if (mnwf == 1), vce(hc3)
```

**R Program File (continued)**

```r
n <- nrow(y)
k <- ncol(x)
a <- n/(n-k)
sig2 <- (t(e) %*% e)/(n-k)
u1 <- x*(e%*%matrix(1,1,k))
u2 <- x*((e/sqrt(1-leverage))%*%matrix(1,1,k))
u3 <- x*((e/(1-leverage))%*%matrix(1,1,k))
xx <- solve(t(x)%*%x)
v0 <- xx*sig2
v1 <- xx %*% (t(u1)%*%u1) %*% xx
v1a <- a * xx %*% (t(u1)%*%u1) %*% xx
v2 <- xx %*% (t(u2)%*%u2) %*% xx
v3 <- xx %*% (t(u3)%*%u3) %*% xx
s0 <- sqrt(diag(v0))         # Homoskedastic formula
s1 <- sqrt(diag(v1))         # HC0
s1a <- sqrt(diag(v1a))       # HC1
s2 <- sqrt(diag(v2))         # HC2
s3 <- sqrt(diag(v3))         # HC3
```

**MATLAB Program File (continued)**

```matlab
[n,k]=size(x);
a=n/(n-k);
sig2=(e’*e)/(n-k);
u1=x.*e;u2=x.*(e./sqrt(1-leverage));
u3=x.*(e./(1-leverage));
xx=inv(x’*x);
v0=xx*sig2;
v1=xx*(u1’*u1)*xx;
v1a=a*xx*(u1’*u1)*xx;
v2=xx*(u2’*u2)*xx;
v3=xx*(u3’*u3)*xx;
s0=sqrt(diag(v0));           # Homoskedastic formula
s1=sqrt(diag(v1));           # HC0 formula
s1a=sqrt(diag(v1a));         # HC1 formula
s2=sqrt(diag(v2));           # HC2 formula
s3=sqrt(diag(v3));           # HC3 formula
```

**Referenced equations:**

$$
    \widehat{\log (\textit{wage})}=0.143 \textit{education}+0.036 \textit{experience}-0.071 \textit{experience}^{2} / 100+0.575 \text {. } \qquad (3.13)
$$

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{0}=\left(𝑿^{\prime} 𝑿\right)^{-1} s^{2} . \qquad (4.35)
$$

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 1}=\left(\frac{n}{n-k}\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.37)
$$

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \bar{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-1} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.38)
    \end{aligned}
$$

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.39)
    \end{aligned}
$$

**Note (printed slip).** In the MATLAB listing the five end-of-line comments (Homoskedastic formula, HC0 formula, HC1 formula, HC2 formula, HC3 formula) are introduced by #, as printed. MATLAB's comment character is %, as in the MATLAB listing of Section 4.21; # is not a comment marker in MATLAB, so those five lines do not run in MATLAB as printed.

**Note (printed slip).** In the Stata listing each of the four regressions carries the qualifier if (mnwf == 1). The Section 3.25 do-file that this listing continues creates no variable named mnwf; the subsample indicator it creates for the regression of equation (3.13) is sam. As printed the four commands stop because mnwf does not exist; read sam for mnwf.

**Note (printed slip).** In the R listing sig2 <- (t(e) %\*% e)/(n-k) is a 1 × 1 matrix, so the line v0 <- xx\*sig2 stops with the error “non-conformable arrays” and s0 cannot then be computed. The line runs as v0 <- xx*as.numeric(sig2); the other lines of the listing run as printed.

**Note (printed slip).** In the MATLAB listing the transpose operator is printed as a typographic apostrophe (’) and is transcribed as printed. MATLAB requires the plain apostrophe ('), so the lines containing it must be retyped before they will run.

**Note.** The three listings continue the wage-equation programs in Section 3.25. Section 4.17 Computation. Source passage: Ch_04/Ch_04.md, lines 1155-1212; manuscript p. 119-120.
