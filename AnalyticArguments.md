# The analytic parts of the Sidon decomposition theorem

Let $H$ be a compact abelian group with normalized Haar measure and let $\Lambda\subseteq\widehat H\setminus\{0\}$. We write the dual group additively. A set is quasi-independent if its distinct finite subsets have distinct sums. Equivalently, no nonzero finite linear combination with coefficients in $\{-1,0,1\}$ vanishes.

The arithmetic theorem proved in [Partition.lean](Sidon/Partition.lean) states that $\Lambda$ can be partitioned into a bounded number of quasi-independent sets provided that each finite $A\subseteq\Lambda$ has a quasi-independent subset of size at least $\delta |A|$ for some fixed $\delta>0$. We give the two analytic arguments used in the formalization.

## 1. From the Sidon inequality to proportional subsets

Suppose that the Sidon inequality holds with constant $S>0$. Fix a nonempty finite $A\subseteq\Lambda$. Write $n=|A|$ and let $r$ be the largest cardinality of a quasi-independent subset of $A$. Put

$$
\Sigma(A)=\left\{\sum_{x\in E} x : E\subseteq A\right\}.
$$

We will bound the size of $\Sigma(A)$ from below using the Sidon inequality and from above in terms of $r$.

### The lower bound

Set $t=1/(4(S+1))$. For any choice of signs $\epsilon_x\in\{-1,1\}$ we can choose $y\in H$ and a complex number $u$ of modulus one such that

$$
\operatorname{Re}\sum_{x\in A} \epsilon_x u x(y)\ge 4tn.
$$

Indeed the Sidon inequality gives a point where the modulus of the signed sum is at least $n/S$, and $u$ rotates the sum to the positive real axis. For $|z|=1$ we have

$$
\log|1+tz|\ge \log(1+t\operatorname{Re} z)\ge t\operatorname{Re}z-2t^2.
$$

The last inequality follows from $\log(1+s)\ge s/(1+s)$ and $|s|\le 1/2$. Consequently

$$
\left|\prod_{x\in A}(1+t\epsilon_x u x(y))\right|^2
\ge \exp(4t^2n).
$$

Expand the product and group the terms according to $j=|E|$ and $g=\sum_{x\in E}x$. The coefficient of $u^j g(y)$ is

$$
b_{j,g}(\epsilon)=\sum_{\substack{E\subseteq A,\ |E|=j\\\sum_{x\in E}x=g}}
 t^j\prod_{x\in E}\epsilon_x.
$$

By Cauchy–Schwarz the squared modulus is at most
$(n+1)|\Sigma(A)|\sum_{j,g}|b_{j,g}(\epsilon)|^2$. This upper bound no longer involves the choices of $y$ and $u$. Average over independent uniform signs. Products indexed by different subsets are orthogonal, so the average of the sum of squares is $(1+t^2)^n$. Thus

$$
\exp(3t^2n)\le (n+1)|\Sigma(A)|.
$$

See [Signs](Sidon/Signs.lean), [Expansion](Sidon/Expansion.lean) and [Growth](Sidon/Growth.lean).

### The upper bound

Each element of $\Sigma(A)$ has a representation as a sum of at most $n$ elements of $A$, with repetition allowed, whose distinct summands are quasi-independent.

Start with a representation of length at most $n$ minimizing the number of distinct summands. If the distinct summands have a signed relation, take disjoint subsets $P,N$ of them with the same sum and $|P|\ge |N|$, where $P$ is nonempty. Replace one copy of each element of $P$ by one copy of each element of $N$. Repeat until an element of $P$ disappears. The length has not increased, and we have reduced the number of distinct summands.

Write the chosen representation as $\sum_{x\in A}c_x x$, where $0\le c_x\le n$. Fix $a>0$ and put $b=a^{-2}$. Set $w(0)=1$ and $w(k)=\exp(-ak-b)$ for $k\ge1$. Then

$$
\sum_{k=0}^{n} w(k)\le 1+\frac{\exp(-b)}{\exp(a)-1}
\le 1+a\le \exp(a),
$$

since $\exp(-b)\le a^2$. Each chosen representation has weight $\prod_x w(c_x)\ge\exp(-an-br)$. Distinct sums have different multiplicity vectors. Summing the weights over all vectors gives

$$
|\Sigma(A)|\le\exp(2an+br).
$$

Take $a=t^2/2$. Since $n+1\le\exp(an+1/a)$, the two estimates give $6an\le3an+br+1/a$. A nonempty $A$ contains a quasi-independent singleton. In particular $r\ge1$, so

$$
r\ge\frac{a}{a^{-2}+a^{-1}}n.
$$

This suffices for the qualitative theorem. The argument deliberately allows a loss in the dependence on $S$.

See [Compression](Sidon/Compression.lean), [Sumset](Sidon/Sumset.lean), [Density](Sidon/Density.lean) and [Forward](Sidon/Forward.lean).

## 2. From a partition to the Sidon inequality

Suppose $\Lambda$ is partitioned into $K$ quasi-independent sets. Fix a finite $B\subseteq\Lambda$, write $f=\sum_{x\in B}c_x x$ and let $L=\sum_{x\in B}|c_x|$. Let $Q$ be the intersection of $B$ with one part. For $0\le t\le1$ and $|z_x|\le1$ form the Riesz product

$$
R_z(y)=\prod_{x\in Q}(1+t\operatorname{Re}(z_x\overline{x(y)})).
$$

It is nonnegative and has integral one. Indeed, by quasi-independence the only term in the expansion with frequency zero is the constant term. Put $F_z(a)=\int_H a(y)R_z(y)\,dy$. For $a\ne0$,

$$
\left|F_z(a)-\frac t2
\left(1_Q(a)z_a+1_Q(-a)\overline{z_{-a}}\right)\right|\le t^2.
$$

Here we may extend $z$ outside $Q$ by zero. The displayed linear terms account for all choices of one nonconstant factor. Each remaining term uses at least two such factors. Its modulus is at most $t^2$ times the corresponding coefficient in the expansion with $t=1$ and all phases equal to one. Those coefficients are nonnegative and their sum at any one frequency is at most one, by positivity and the integral of the product. Lean proves this estimate by induction on $Q$.

Apply the estimate with $z$ and $iz$. The terms at $-a$ cancel in $F_z(a)-iF_{iz}(a)$ and hence

$$
|F_z(a)-iF_{iz}(a)-t1_Q(a)z_a|\le 2t^2.
$$

This also works when $a=-a$. Choose $z_a$ so that $c_a z_a=|c_a|$. Multiply by the coefficients and sum over $B$. Testing $f$ against each product costs at most $\|f\|_\infty$, so

$$
t\sum_{a\in Q}|c_a|\le 2\|f\|_\infty+2t^2L.
$$

Sum over the $K$ parts and take $t=1/(4(K+1))$. The error is at most $tL/2$. It follows that $L\le16(K+1)^2\|f\|_\infty$.

See [Haar](Sidon/Haar.lean), [Mass](Sidon/Mass.lean), [Remainder](Sidon/Remainder.lean), [Test](Sidon/Test.lean) and [Union](Sidon/Union.lean).
