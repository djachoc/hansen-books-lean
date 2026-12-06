[Econometrics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.21 clustered regression programs)

**Depends on:** Example (4.21 clustered school standard errors), Definition (4.21 cluster-robust covariance estimator)

**Statement.**
For illustration, we list here the commands needed to produce the regression results with clustered standard errors in Stata, R, and MATLAB.

**Stata do File**

```stata
*       Load data:
use "DDK2011.dta"
*       Standard the test score variable to have mean zero and unit variance:
egen testscore = std(totalscore)
*       Regression with standard errors clustered at the school level:
reg testscore tracking, cluster(schoolid)
```

You can see that clustered standard errors are simple to calculate in Stata.

**R Program File**

```r
# Load the data and create variables
data <- read.table("DDK2011.txt",header=TRUE,sep="\ t")
y <- scale(as.matrix(data$totalscore))
n <- nrow(y)
x <- cbind(as.matrix(data$tracking),matrix(1,n,1))
schoolid <- as.matrix(data$schoolid)
k <- ncol(x)
xx <- t(x)%*%x
invx <- solve(xx)
beta <- solve(xx,t(x)%*%y)
xe <- x*rep(y-x%*%beta,times=k)
# Clustered robust standard error
xe_sum <- rowsum(xe,schoolid)
G <- nrow(xe_sum)
omega <- t(xe_sum)%*%xe_sum
scale <- G/(G-1)*(n-1)/(n-k)
V_clustered <- scale*invx%*%omega%*%invx
se_clustered <- sqrt(diag(V_clustered))
print(beta)
print(se_clustered)
```

Programming clustered standard errors in R is also relatively easy due to the convenient `rowsum` command which sums variables within clusters.

**MATLAB Program File**

```matlab
% Load the data and create variables
data = xlsread(’DDK2011.xlsx’);
schoolid = data(:,2);
tracking = data(:,7);
totalscore = data(:,62);
y = (totalscore - mean(totalscore))./std(totalscore);
x = [tracking,ones(size(y,1),1)];
[n,k] = size(x);
xx = x’*x;
invx = inv(xx);
beta = xx\(x’*y)
e = y - x*beta;
% Clustered robust standard error
[schools,~,schoolidx] = unique(schoolid);
G = size(schools,1);
cluster_sums = zeros(G,k);
for j = 1:k
cluster_sums(:,j) = accumarray(schoolidx,x(:,j).*e);
end
omega = cluster_sums’*cluster_sums;
scale = G/(G-1)*(n-1)/(n-k);
V_clustered = scale*invx*omega*invx;
se_clustered = sqrt(diag(V_clustered));
display(beta);
display(se_clustered);
```

Here we see that programming clustered standard errors in MATLAB is less convenient than the other packages but still can be executed with just a few lines of code. This example uses the `accumarray` command which is similar to the `rowsum` command in R but only can be applied to vectors (hence the loop across the regressors) and works best if the *clusterid* variable are indices (which is why the original *schoolid* variable is transformed into indices in *schoolidx*. Application of these commands requires care and attention.

**Note (printed slip).** The R listing prints sep="\ t" with a space between the backslash and the t. The tab separator in R is "\t" with no space; as printed, R reads the string as a space followed by t and read.table stops with an error because the separator must be a single character.

**Note (printed slip).** In the MATLAB listing the transpose operator and the quotation marks around the file name are printed as typographic apostrophes (’) and are transcribed as printed. MATLAB requires the plain apostrophe ('), so those lines must be retyped before they will run.

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1523-1595; manuscript p. 128-130.
