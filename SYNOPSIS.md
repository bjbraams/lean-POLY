# Core knowledge on the algebra of polynomials

This synopsis collects definitions and principal theorems on polynomials as algebraic objects:
polynomials as elements of rings, as objects of commutative algebra, field theory and Galois
theory, as data of computer algebra, and as tools of combinatorics and other parts of discrete
mathematics. It covers polynomial rings, division and greatest common divisors, unique
factorization, resultants and discriminants, irreducibility, symmetric polynomials, the counting
of real roots, cyclotomic polynomials, polynomials over finite fields, factorization algorithms,
the Galois theory of equations, Gröbner bases, the Nullstellensatz and the polynomial method,
invariants of finite groups, positive polynomials and sums of squares, the arithmetic of integer
polynomials, and the composition of polynomials.

The synopsis deliberately leaves out the analytic theory of polynomials: the location of complex
zeros and of critical points, polynomial inequalities, approximation, and orthogonal polynomials
as special functions. Some references of the [bibliography](POLY-bib.md) are devoted to that
theory and are cited here only where they treat algebraic material. The counting of real roots
and the theory of positive polynomials are included because their statements are algebraic: they
hold over every real closed field.

The [bibliography](POLY-bib.md) and the reference guide give the mathematical sources. Proofs are
outside the scope of the synopsis. The synopsis has 17 numbered sections. Statement $x.y$ is the
$y$-th statement of section $x$, and the reference guide follows the same sections.

Throughout, $R$ is a commutative ring with identity, $D$ an integral domain, $F$ a field and
$\overline F$ an algebraic closure of $F$. Polynomial rings are written $R[x]$ and
$R[x_1,\ldots,x_n]$, and $\mathbb N=\{0,1,2,\ldots\}$. For $f=\sum_ia_ix^i$ the coefficient
$a_i$ is $[x^i]f$. The degree of the zero polynomial is $-\infty$. The leading coefficient of
$f\ne0$ is $\mathop{\mathrm{lc}}(f)$, and $f$ is monic if $\mathop{\mathrm{lc}}(f)=1$. The formal
derivative of $f$ is $f'$. A polynomial $f\in D[x]$ is irreducible if it is not a unit and is not
a product of two non-units. Roots are counted with multiplicity unless stated otherwise.
$\mathbb F_q$ is the field with $q$ elements.

## 1. Polynomial rings, evaluation and interpolation

The ring $R[x_1,\ldots,x_n]$ is the free commutative $R$-algebra on $n$ generators. This section
collects its universal property, degrees, homogeneous components, formal and Hasse derivatives,
the count of roots over a domain, the relation between polynomials and polynomial functions,
and interpolation. For $f\in R[x]$ and $a\in R$, the **multiplicity** of $a$ as a root of
$f\ne0$ is the largest $h\in\mathbb N$ with $(x-a)^h\mid f$, and $a$ is a **root** if $h\ge1$.
The **Hasse derivatives** $D^{(k)}f$, $k\in\mathbb N$, are defined by the identity
$f(x+y)=\sum_{k\ge0}(D^{(k)}f)(x)\,y^k$ in $R[x,y]$.

* **1.1. Universal property.** Let $\varphi\colon R\to S$ be a homomorphism of commutative
  rings and $s_1,\ldots,s_n\in S$. There is a unique ring homomorphism
  $\Phi\colon R[x_1,\ldots,x_n]\to S$ that restricts to $\varphi$ on $R$ and maps $x_i$ to
  $s_i$. For an $R$-algebra $S$ and its structure map this is the evaluation
  $f\mapsto f(s_1,\ldots,s_n)$, and for $S=R'[x_1,\ldots,x_n]$ it is the coefficientwise
  reduction $f\mapsto\varphi f$ followed by the identity on the variables. The ring
  $R[x_1,\ldots,x_n]$ is isomorphic to $R[x_1,\ldots,x_{n-1}][x_n]$, and for
  $a\in R^n$ the kernel of evaluation at $a$ is the ideal $(x_1-a_1,\ldots,x_n-a_n)$.

* **1.2. Degree, units and nilpotents.** For $f,g\in R[x]$,
  $\deg(f+g)\le\max(\deg f,\deg g)$ and $\deg(fg)\le\deg f+\deg g$, with equality and
  $\mathop{\mathrm{lc}}(fg)=\mathop{\mathrm{lc}}(f)\mathop{\mathrm{lc}}(g)$ when
  $\mathop{\mathrm{lc}}(f)$ is not a zero divisor (for instance when $f$ is monic). The ring
  $D[x_1,\ldots,x_n]$ is an integral domain, the total degree is additive,
  $\deg(fg)=\deg f+\deg g$, and the units of $D[x_1,\ldots,x_n]$ are the units of $D$. Over an
  arbitrary $R$, a polynomial is nilpotent if and only if all its coefficients are nilpotent,
  and $f=\sum_ia_ix^i$ is a unit of $R[x]$ if and only if $a_0$ is a unit of $R$ and
  $a_1,a_2,\ldots$ are nilpotent; for example $(1+2x)^2=1$ in $(\mathbb Z/4\mathbb Z)[x]$.

* **1.3. Homogeneous components and Euler's identity.** Every
  $f\in R[x_1,\ldots,x_n]$ is uniquely a finite sum $f=\sum_df_d$ of homogeneous polynomials
  $f_d$ of degree $d$. A polynomial $f$ is homogeneous of degree $d$ if and only if
  $f(tx_1,\ldots,tx_n)=t^df(x_1,\ldots,x_n)$ in $R[x_1,\ldots,x_n,t]$. A product of
  homogeneous polynomials of degrees $d$ and $e$ is $0$ or homogeneous of degree $d+e$, and
  over an integral domain every divisor of a nonzero homogeneous polynomial is homogeneous.
  **Euler's identity:** if $f$ is homogeneous of degree $d$, then
  $$\sum_{i=1}^nx_i\frac{\partial f}{\partial x_i}=d\,f.$$

* **1.4. Formal derivatives.** The derivative $f'=\sum_iia_ix^{i-1}$ of
  $f=\sum_ia_ix^i\in R[x]$ is $R$-linear and satisfies $(fg)'=f'g+fg'$,
  $(f^k)'=kf^{k-1}f'$ for $k\ge1$, and the chain rule $(f(g))'=f'(g)\,g'$. The partial
  derivatives on $R[x_1,\ldots,x_n]$ commute with one another, and for
  $f\in R[x_1,\ldots,x_p]$ and $g_1,\ldots,g_p\in R[y_1,\ldots,y_q]$,
  $$\frac{\partial}{\partial y_j}f(g_1,\ldots,g_p)
  =\sum_{i=1}^p\frac{\partial f}{\partial x_i}(g_1,\ldots,g_p)\,\frac{\partial g_i}{\partial y_j}.$$

* **1.5. Hasse derivatives and Taylor expansion.** Over every $R$,
  $D^{(k)}x^n=\binom nkx^{n-k}$, each $D^{(k)}$ is $R$-linear, $k!\,D^{(k)}f=f^{(k)}$ (the
  $k$-th iterated derivative), $D^{(i)}D^{(j)}=\binom{i+j}iD^{(i+j)}$, and
  $D^{(k)}(fg)=\sum_{i+j=k}D^{(i)}f\cdot D^{(j)}g$. For every $a\in R$ the **Taylor expansion**
  $$f=\sum_{k\ge0}(D^{(k)}f)(a)\,(x-a)^k$$
  holds, and the coefficients of $f$ in powers of $x-a$ are unique. When $R$ is a
  $\mathbb Q$-algebra, $D^{(k)}f=f^{(k)}/k!$. In characteristic $p$ the iterated derivative
  $f^{(p)}$ vanishes identically while $D^{(p)}x^p=1$.

* **1.6. Roots over an integral domain.** A nonzero $f\in D[x]$ of degree $n$ has at most
  $n$ roots in $D$, counted with multiplicity. Consequently two polynomials in $D[x]$ of degree
  at most $n$ that agree at $n+1$ distinct points of $D$ are equal. Over a field $F$, a
  polynomial $f$ of degree $n\ge1$ factors in $\overline F[x]$ as
  $f=\mathop{\mathrm{lc}}(f)\prod_{i=1}^n(x-\alpha_i)$, so it has exactly $n$ roots in
  $\overline F$. The hypothesis that $D$ is a domain is needed: $x^2-1$ has the four roots
  $1,3,5,7$ in $\mathbb Z/8\mathbb Z$.

* **1.7. Polynomials and polynomial functions.** Let $f\in D[x_1,\ldots,x_n]$ and let
  $S_1,\ldots,S_n\subseteq D$ be infinite. If $f$ vanishes on $S_1\times\cdots\times S_n$,
  then $f=0$; in particular, over an infinite integral domain the map from polynomials to
  polynomial functions on $D^n$ is injective. Over $\mathbb F_q$ it is not: $x^q-x$ induces the
  zero function on $\mathbb F_q$; the polynomial functions on $\mathbb F_q^n$ are described in
  item 9.6.

* **1.8. Lagrange and Newton interpolation.** Let $a_0,\ldots,a_n\in F$ be distinct and
  $b_0,\ldots,b_n\in F$. There is exactly one $f\in F[x]$ with $\deg f\le n$ and
  $f(a_i)=b_i$ for all $i$, namely
  $$f=\sum_{i=0}^nb_i\prod_{j\ne i}\frac{x-a_j}{a_i-a_j}
  =\sum_{i=0}^nb_i\,\frac{\omega(x)}{(x-a_i)\,\omega'(a_i)},\qquad
  \omega=\prod_{j=0}^n(x-a_j).$$
  Equivalently, the Vandermonde determinant $\det(a_i^j)_{0\le i,j\le n}$ equals
  $\prod_{0\le i<j\le n}(a_j-a_i)\ne0$. In **Newton's form**,
  $f=\sum_{k=0}^nc_k\prod_{j<k}(x-a_j)$, where $c_k=[a_0,\ldots,a_k]$ are the divided
  differences, defined by $[a_i]=b_i$ and
  $[a_i,\ldots,a_{i+k}]=([a_{i+1},\ldots,a_{i+k}]-[a_i,\ldots,a_{i+k-1}])/(a_{i+k}-a_i)$.

* **1.9. Chinese remainder theorem, Hermite interpolation and partial fractions.** Let
  $m_1,\ldots,m_r\in F[x]$ be nonconstant and pairwise coprime, and $m=m_1\cdots m_r$. Then
  $F[x]/(m)\cong F[x]/(m_1)\times\cdots\times F[x]/(m_r)$, and for all $v_1,\ldots,v_r\in F[x]$
  there is exactly one $f$ with $\deg f<\deg m$ and $f\equiv v_i\pmod{m_i}$ for all $i$. With
  $m_i=(x-u_i)^{e_i}$ for distinct $u_i\in F$ and $e_i\ge1$, this is **Hermite
  interpolation**: for any prescribed $c_{i,k}\in F$ there is exactly one $f$ of degree less
  than $e_1+\cdots+e_r$ with $(D^{(k)}f)(u_i)=c_{i,k}$ for $0\le k<e_i$. If
  $f=f_1^{e_1}\cdots f_r^{e_r}$ with $f_i$ monic, nonconstant and pairwise coprime, and
  $\deg g<\deg f$, then there are unique $g_{i,j}\in F[x]$ with $\deg g_{i,j}<\deg f_i$ and
  $$\frac gf=\sum_{i=1}^r\sum_{j=1}^{e_i}\frac{g_{i,j}}{f_i^{\,j}}
  \qquad\text{(partial fraction decomposition)}.$$

## 2. Division, greatest common divisors and the Euclidean algorithm

Division with remainder makes $F[x]$ a Euclidean domain, with the degree as Euclidean
function. This section treats division over arbitrary rings, pseudo-division, ideals of
$F[x]$, greatest common divisors and least common multiples, Bézout's identity with its degree
bounds, and the extended Euclidean algorithm. Over a field, $\gcd(f,g)$ denotes the monic greatest
common divisor of $f$ and $g$ (with $\gcd(0,0)=0$), and $f,g$ are **coprime** if
$\gcd(f,g)=1$.

* **2.1. Division with remainder.** Let $g\in R[x]$ be nonzero with
  $\mathop{\mathrm{lc}}(g)$ a unit of $R$. For every $f\in R[x]$ there are unique
  $q,r\in R[x]$ with $f=qg+r$ and $\deg r<\deg g$. Consequently $R[x]/(g)$ is a free
  $R$-module with basis the classes of $1,x,\ldots,x^{d-1}$, $d=\deg g$. For $a\in R$, the
  remainder of $f$ on division by $x-a$ is $f(a)$ (**remainder theorem**); hence $f(a)=0$ if
  and only if $x-a$ divides $f$ (**factor theorem**). Over a field, division with remainder is
  possible by every nonzero $g$.

* **2.2. Pseudo-division.** Let $f,g\in R[x]$ with $g\ne0$, $m=\deg g$, $n=\deg f$,
  $b=\mathop{\mathrm{lc}}(g)$ and $\delta=\max(n-m+1,0)$. There are $q,r\in R[x]$ with
  $$b^\delta f=qg+r,\qquad\deg r<m,$$
  and $q,r$ (the pseudo-quotient and pseudo-remainder) are unique when $b$ is not a zero
  divisor. Over an integral domain every common divisor of $f$ and $g$ divides $r$.

* **2.3. Ideals of $F[x]$.** Every ideal of $F[x]$ is principal, and a nonzero ideal has
  exactly one monic generator; $(f)=(g)$ if and only if $g=cf$ with $c\in F^\times$. For
  $f\ne0$ the following are equivalent: $f$ is irreducible; $(f)$ is a maximal ideal;
  $(f)$ is a nonzero prime ideal; $F[x]/(f)$ is a field. In $F[x]/(f)$ the class of $g$ is
  invertible if and only if $\gcd(f,g)=1$. For $n\ge2$ the ring $F[x_1,\ldots,x_n]$ is not a
  principal ideal domain; the ideal $(x_1,\ldots,x_n)$ is not principal.

* **2.4. Greatest common divisors and least common multiples.** For $f,g,d\in F[x]$ the
  following are equivalent: (i) $d$ divides $f$ and $g$, and every common divisor of $f$ and
  $g$ divides $d$; (ii) $d$ divides $f$ and $g$, and $d=sf+tg$ for some $s,t\in F[x]$
  (**Bézout's identity**); (iii) $(d)=(f)+(g)$. Such a $d$ is unique up to a factor in
  $F^\times$. Likewise $(f)\cap(g)=(\mathop{\mathrm{lcm}}(f,g))$, and for nonzero $f,g$,
  $fg=c\gcd(f,g)\mathop{\mathrm{lcm}}(f,g)$ with $c\in F^\times$, so
  $\deg\mathop{\mathrm{lcm}}(f,g)=\deg f+\deg g-\deg\gcd(f,g)$. If $f\mid gh$ and
  $\gcd(f,g)=1$, then $f\mid h$. For a field extension $K\supseteq F$, the gcd of $f$ and $g$
  in $K[x]$ is their gcd in $F[x]$; in particular $f$ and $g$ are coprime if and only if they
  have no common root in $\overline F$.

* **2.5. Bézout coefficients with degree bounds.** Let $f,g\in F[x]$ be nonzero with
  $g\notin F^\times f$, and $d=\gcd(f,g)$. There are unique $s,t\in F[x]$ with
  $$sf+tg=d,\qquad\deg s<\deg g-\deg d,\qquad\deg t<\deg f-\deg d.$$
  In particular, if $f$ and $g$ are coprime and $\deg f+\deg g\ge1$, the linear map
  $(s,t)\mapsto sf+tg$ from pairs with $\deg s<\deg g$, $\deg t<\deg f$ to the polynomials of
  degree less than $\deg f+\deg g$ is bijective; and $f,g$ have a nonconstant common factor if
  and only if $sf+tg=0$ for some such pair $(s,t)\ne(0,0)$.

* **2.6. The extended Euclidean algorithm.** Let $f,g\in F[x]$ be nonzero with
  $n=\deg f\ge m=\deg g$. Put $r_0=f$, $r_1=g$, $(s_0,t_0)=(1,0)$, $(s_1,t_1)=(0,1)$, and
  for $i\ge1$ while $r_i\ne0$ let $q_i$ and $r_{i+1}$ be the quotient and remainder of
  $r_{i-1}$ on division by $r_i$, and $s_{i+1}=s_{i-1}-q_is_i$, $t_{i+1}=t_{i-1}-q_it_i$.
  Let $\ell$ be the index with $r_\ell\ne0=r_{\ell+1}$ and $n_i=\deg r_i$. Then
  $n_1>n_2>\cdots>n_\ell$, so $\ell\le m+1$; $r_\ell$ is a nonzero scalar multiple of
  $\gcd(f,g)$, and $\gcd(r_i,r_{i+1})=\gcd(f,g)$ for $0\le i\le\ell$. For all $i$,
  $$s_if+t_ig=r_i,\qquad s_it_{i+1}-t_is_{i+1}=(-1)^i,$$
  $\deg s_i=m-n_{i-1}$ for $2\le i\le\ell+1$, and $\deg t_i=n-n_{i-1}$ for
  $1\le i\le\ell+1$. The algorithm uses $O(nm)$ arithmetic operations in $F$.

## 3. Unique factorization, content and multiple roots

This section treats unique factorization in $F[x]$ and, through Gauss's lemma, in polynomial
rings over a unique factorization domain, then multiple roots, separability, squarefree
decomposition and the Mason–Stothers theorem. Let $D$ be a unique factorization domain with
field of fractions $K$. The **content** $\mathop{\mathrm{cont}}(f)$ of $f\in D[x]$ is a gcd of
its coefficients, defined up to a unit; $f$ is **primitive** if $\mathop{\mathrm{cont}}(f)$ is a
unit, and $f=\mathop{\mathrm{cont}}(f)\mathop{\mathrm{pp}}(f)$ with $\mathop{\mathrm{pp}}(f)$
primitive. A nonzero $f\in F[x]$ is **separable** if it has no multiple root in $\overline F$,
**squarefree** if no square of a nonconstant polynomial divides it, and $n_0(f)$ denotes the
number of distinct roots of $f$ in $\overline F$.

* **3.1. Unique factorization in $F[x]$.** Every nonzero $f\in F[x]$ can be written as
  $f=\mathop{\mathrm{lc}}(f)\,p_1^{e_1}\cdots p_r^{e_r}$ with distinct monic irreducible
  $p_i$ and $e_i\ge1$, uniquely up to order. Irreducible polynomials are prime: if $p$ is
  irreducible and $p\mid gh$, then $p\mid g$ or $p\mid h$. If $F$ is algebraically closed, the
  irreducible polynomials are those of degree $1$. Over any $F$, a polynomial of degree $2$ or
  $3$ is irreducible if and only if it has no root in $F$.

* **3.2. Gauss's lemma.** The product of two primitive polynomials in $D[x]$ is primitive;
  hence $\mathop{\mathrm{cont}}(fg)=\mathop{\mathrm{cont}}(f)\mathop{\mathrm{cont}}(g)$ and
  $\mathop{\mathrm{pp}}(fg)=\mathop{\mathrm{pp}}(f)\mathop{\mathrm{pp}}(g)$ up to units. If
  $f\in D[x]$ factors as $f=gh$ with $g,h\in K[x]$, then there is $c\in K^\times$ with
  $cg,\,c^{-1}h\in D[x]$. If $g\in D[x]$ is primitive and divides $f\in D[x]$ in $K[x]$, then
  $f/g\in D[x]$.

* **3.3. Polynomial rings over a unique factorization domain.** $D[x]$ is a unique
  factorization domain. Its prime elements are the primes of $D$ and the primitive
  polynomials that are irreducible in $K[x]$; its units are the units of $D$. By induction,
  $D[x_1,\ldots,x_n]$ is a unique factorization domain, in particular $\mathbb Z[x_1,\ldots,x_n]$
  and $F[x_1,\ldots,x_n]$. A primitive polynomial of positive degree is irreducible in $D[x]$
  if and only if it is irreducible in $K[x]$; thus $2x+2=2(x+1)$ is reducible in
  $\mathbb Z[x]$ but irreducible in $\mathbb Q[x]$. For $f,g\in D[x]$,
  $\gcd(f,g)=\gcd(\mathop{\mathrm{cont}}f,\mathop{\mathrm{cont}}g)\cdot
  \gcd(\mathop{\mathrm{pp}}f,\mathop{\mathrm{pp}}g)$ up to a unit, and dividing it by its
  leading coefficient gives the monic gcd of $f$ and $g$ in $K[x]$.

* **3.4. Multiplicity and derivatives.** Let $f\in R[x]$ be nonzero and $a\in R$. The
  multiplicity of $a$ as a root of $f$ is the least $k$ with $(D^{(k)}f)(a)\ne0$. In
  particular a root $a$ is multiple if and only if $f'(a)=0$. If $a$ has multiplicity
  $k\ge1$, then $a$ has multiplicity at least $k-1$ as a root of $f'$, and exactly $k-1$ when
  $k\cdot1$ is not a zero divisor in $R$; if $k!\cdot1$ is not a zero divisor, then $a$ has
  multiplicity exactly $k$ if and only if $f(a)=f'(a)=\cdots=f^{(k-1)}(a)=0\ne f^{(k)}(a)$.
  Over a field $F$, the multiple roots of $f$ in $\overline F$ are the roots of
  $\gcd(f,f')$. The condition on $k$ is needed: in characteristic $p$, $0$ is a root of
  multiplicity $p$ of $x^p$, while $(x^p)'=0$.

* **3.5. Vanishing derivative and the Frobenius map.** Let $f\in F[x]$. If
  $\mathop{\mathrm{char}}F=0$, then $f'=0$ if and only if $f$ is constant. If
  $\mathop{\mathrm{char}}F=p>0$, then $f'=0$ if and only if $f\in F[x^p]$. In characteristic
  $p$, $(a+b)^p=a^p+b^p$, so $a\mapsto a^p$ is an injective ring endomorphism of $F$ and of
  $F[x]$, and $\bigl(\sum_ia_ix^i\bigr)^p=\sum_ia_i^px^{pi}$. If $c=a^{p^r}$ with $a\in F$,
  then $x^{p^r}-c=(x-a)^{p^r}$, a polynomial with a single root of multiplicity $p^r$.

* **3.6. Separable polynomials and perfect fields.** For nonzero $f\in F[x]$ the following
  are equivalent: $\gcd(f,f')=1$; $\deg f=0$, or $\deg f\ge1$ and $\mathrm{Disc}(f)\ne0$
  (section 4); $f$ is separable. Separability does not change under extension of $F$, and $f$
  is separable if and only if its irreducible factors are separable and pairwise
  non-associate. An irreducible $f$ is separable if and only if $f'\ne0$, that is, unless
  $\mathop{\mathrm{char}}F=p>0$ and $f\in F[x^p]$. A field is **perfect** if it has
  characteristic $0$, or characteristic $p$ and $F^p=F$; finite fields are perfect. The field
  $F$ is perfect if and only if every irreducible polynomial over $F$ is separable. Over a
  perfect field a polynomial is squarefree if and only if it is separable. Over the imperfect
  field $\mathbb F_p(t)$, the polynomial $x^p-t$ is irreducible, hence squarefree, but
  $(x^p-t)'=0$ and $x^p-t=(x-t^{1/p})^p$ in $\overline{\mathbb F_p(t)}[x]$.

* **3.7. Squarefree decomposition.** Every monic $f\in F[x]$ of degree $\ge1$ can be written
  uniquely as $f=g_1g_2^2\cdots g_m^m$ with $g_1,\ldots,g_m$ monic, squarefree and pairwise
  coprime and $g_m\ne1$; $g_i$ is the product of the monic irreducible factors of $f$ of
  multiplicity exactly $i$. If $\mathop{\mathrm{char}}F=0$ or $\mathop{\mathrm{char}}F>\deg f$,
  then $\gcd(f,f')=g_2g_3^2\cdots g_m^{m-1}$, the squarefree part of $f$ is
  $f/\gcd(f,f')=g_1\cdots g_m$, and **Yun's algorithm** computes the $g_i$ by gcds alone: with
  $u=\gcd(f,f')$, $v_1=f/u$, $w_1=f'/u$ and, for $i\ge1$,
  $$g_i=\gcd(v_i,\,w_i-v_i'),\qquad v_{i+1}=v_i/g_i,\qquad w_{i+1}=(w_i-v_i')/g_i,$$
  until $v_{m+1}=1$. In characteristic $p$ these formulas fail when some multiplicity is
  divisible by $p$; for example $\gcd(x^p,(x^p)')=x^p$.

* **3.8. Mason–Stothers theorem.** Let $a,b,c\in F[x]$ be coprime with $a+b+c=0$, and assume
  that $a',b',c'$ are not all $0$ (in characteristic $0$: that $a,b,c$ are not all constant).
  Then
  $$\max(\deg a,\deg b,\deg c)\le n_0(abc)-1.$$
  The hypothesis on the derivatives is needed: in characteristic $p$,
  $x^p+1-(x+1)^p=0$. Consequences: (**Fermat's equation for polynomials**) if $n\ne0$ in $F$
  and $u,v,w\in F[x]$ are coprime and not all constant, then $u^n+v^n=w^n$ forces $n\le2$;
  (**Davenport's inequality**) if $2,3\ne0$ in $F$ and $f,g\in F[x]$ are coprime and
  nonconstant, then $\deg(f^3-g^2)\ge\frac12\deg f+1$, with equality for $f=x^2+2$,
  $g=x^3+3x$ when $3\ne0$ in $F$. The hypotheses on $F$ are needed: $x^n+1=(x+1)^n$ for $n=p$
  odd or $n=4$, $p=2$; $(x^2)^3-(x^3+1)^2=1$ for $p=2$; $(x^2+1)^3-(x^3)^2=1$ for $p=3$.

## 4. Resultants, discriminants and subresultants

The resultant of two polynomials is a polynomial in their coefficients that vanishes exactly
when they have a common root (or both leading coefficients vanish); the discriminant detects
multiple roots. Throughout, $f=\sum_{i=0}^ma_ix^i$ and $g=\sum_{j=0}^nb_jx^j$ lie in $R[x]$
with $m=\deg f$, $n=\deg g$, $m+n\ge1$, and $f$ always comes first. Over a field, $\alpha_1,
\ldots,\alpha_m$ and $\beta_1,\ldots,\beta_n$ are the roots of $f$ and $g$ in $\overline F$.

* **4.1. Sylvester matrix and resultant.** The **Sylvester matrix** of $f$ and $g$ is the
  $(m+n)\times(m+n)$ matrix whose first $n$ rows hold the coefficients
  $a_m,\ldots,a_0$ of $f$, shifted one column to the right in each successive row, and whose
  last $m$ rows hold $b_n,\ldots,b_0$ in the same way. The **resultant** $\mathrm{Res}(f,g)$
  is its determinant; it is a polynomial with integer coefficients in the $a_i$ and $b_j$,
  homogeneous of degree $n$ in the $a_i$ and of degree $m$ in the $b_j$. If $n=0$ then
  $\mathrm{Res}(f,b_0)=b_0^m$. The same determinant can be formed with formal degrees
  $m'\ge\deg f$, $n'\ge\deg g$; if $m'>m$ and $n'=n$, it equals
  $(-1)^{(m'-m)n}b_n^{m'-m}\mathrm{Res}(f,g)$, and if both formal degrees exceed the actual
  degrees it is $0$. When $m=n$, the **Bézoutian** matrix $(c_{ij})_{0\le i,j<n}$ defined by
  $(f(x)g(y)-g(x)f(y))/(x-y)=\sum_{i,j}c_{ij}x^iy^j$ has determinant
  $(-1)^{n(n-1)/2}\mathrm{Res}(f,g)$.

* **4.2. Product formulas.** Over a field,
  $$\mathrm{Res}(f,g)=a_m^nb_n^m\prod_{i=1}^m\prod_{j=1}^n(\alpha_i-\beta_j)
  =a_m^n\prod_{i=1}^mg(\alpha_i)=(-1)^{mn}b_n^m\prod_{j=1}^nf(\beta_j).$$
  As identities in $\mathbb Z[a_m,b_n,\alpha_1,\ldots,\alpha_m,\beta_1,\ldots,\beta_n]$ for
  $f=a_m\prod(x-\alpha_i)$, $g=b_n\prod(x-\beta_j)$, these characterize the resultant. If
  $f$ is monic, $\mathrm{Res}(f,g)$ is the determinant (the norm) of multiplication by $g$ on
  the free $R$-module $R[x]/(f)$.

* **4.3. Algebraic rules.** $\mathrm{Res}(g,f)=(-1)^{mn}\mathrm{Res}(f,g)$; over an integral domain
  $\mathrm{Res}(f,gh)=\mathrm{Res}(f,g)\,\mathrm{Res}(f,h)$ and
  $\mathrm{Res}(fh,g)=\mathrm{Res}(f,g)\,\mathrm{Res}(h,g)$;
  $\mathrm{Res}(x-c,g)=g(c)$ and $\mathrm{Res}(f,x-c)=(-1)^mf(c)$;
  $\mathrm{Res}(cf,g)=c^n\mathrm{Res}(f,g)$ for $c\ne0$. If $m\ge1$ and $g=qf+r$ with
  $r\ne0$, then $\mathrm{Res}(f,g)=a_m^{\,n-\deg r}\,\mathrm{Res}(f,r)$; together with symmetry
  this computes $\mathrm{Res}(f,g)$ along the Euclidean remainder sequence over a field.

* **4.4. Vanishing criteria.** Let $f,g\in F[x]$ with $m+n\ge1$. The following are
  equivalent: $\mathrm{Res}(f,g)=0$; $f$ and $g$ have a nonconstant common factor in $F[x]$;
  $f$ and $g$ have a common root in $\overline F$; there are $s,t\in F[x]$, not both $0$,
  with $\deg s<n$, $\deg t<m$ and $sf+tg=0$. If $D$ is a unique factorization domain and
  $f,g\in D[x]$, then $\mathrm{Res}(f,g)=0$ if and only if $f$ and $g$ have a common factor
  of positive degree in $D[x]$.

* **4.5. The resultant lies in the ideal.** Over every $R$ there are $s,t\in R[x]$ with
  $$sf+tg=\mathrm{Res}(f,g),\qquad\deg s<n,\qquad\deg t<m,$$
  whose coefficients are, up to sign, maximal minors of the Sylvester matrix. In particular
  $\mathrm{Res}(f,g)\in(f,g)\cap R$, and if $f$ and $g$ have a common root in a ring
  $S\supseteq R$, then $\mathrm{Res}(f,g)=0$.

* **4.6. Specialization.** Let $\varphi\colon R\to S$ be a ring homomorphism. If
  $\varphi(a_m)\ne0$ and $\deg\varphi g=k$, then
  $$\varphi(\mathrm{Res}(f,g))=\varphi(a_m)^{\,n-k}\,\mathrm{Res}(\varphi f,\varphi g).$$
  If $\varphi(a_m)=0$, $\varphi(b_n)\ne0$ and $\deg\varphi f=k$, then
  $\varphi(\mathrm{Res}(f,g))=(-1)^{n(m-k)}\varphi(b_n)^{\,m-k}\mathrm{Res}(\varphi f,\varphi g)$,
  and if both leading coefficients map to $0$, then $\varphi(\mathrm{Res}(f,g))=0$. Thus
  $\varphi(\mathrm{Res}(f,g))=\mathrm{Res}(\varphi f,\varphi g)$ when the degrees are
  preserved, and in general the two can differ: for $f=4x^3-x$, $g=2x+1$ over $\mathbb Z$,
  $\mathrm{Res}(f,g)=0$ while the reductions modulo $2$ have resultant $1$.

* **4.7. Discriminant.** For $\deg f=m\ge1$ over a field, the **discriminant** is
  $$\mathrm{Disc}(f)=a_m^{2m-2}\prod_{1\le i<j\le m}(\alpha_i-\alpha_j)^2,$$
  a polynomial with integer coefficients in $a_0,\ldots,a_m$, homogeneous of degree $2m-2$;
  $\mathrm{Disc}(f)=1$ for $m=1$. With the resultant of $f$ and $f'$ formed with the formal
  degrees $m$ and $m-1$ (which matters only when the characteristic divides $m$),
  $$\mathrm{Res}(f,f')=(-1)^{m(m-1)/2}\,a_m\,\mathrm{Disc}(f),\qquad
  \mathrm{Disc}(f)=(-1)^{m(m-1)/2}a_m^{m-2}\prod_{i=1}^mf'(\alpha_i).$$
  $\mathrm{Disc}(f)=0$ if and only if $f$ has a multiple root in $\overline F$. For
  $\deg f,\deg g\ge1$,
  $\mathrm{Disc}(fg)=\mathrm{Disc}(f)\,\mathrm{Disc}(g)\,\mathrm{Res}(f,g)^2$, and
  $\mathrm{Disc}(cf)=c^{2m-2}\mathrm{Disc}(f)$ for $c\ne0$.

* **4.8. Explicit discriminants.**
  $\mathrm{Disc}(ax^2+bx+c)=b^2-4ac$;
  $\mathrm{Disc}(ax^3+bx^2+cx+d)=b^2c^2-4ac^3-4b^3d-27a^2d^2+18abcd$, in particular
  $\mathrm{Disc}(x^3+px+q)=-4p^3-27q^2$;
  $\mathrm{Disc}(x^n+a)=(-1)^{n(n-1)/2}n^na^{n-1}$. For the trinomial $x^n+ax^k+b$ with
  $0<k<n$, $d=\gcd(n,k)$, $n=n_1d$, $k=k_1d$,
  $$\mathrm{Disc}(x^n+ax^k+b)=(-1)^{n(n-1)/2}\,b^{k-1}\bigl[n^{n_1}b^{n_1-k_1}
  +(-1)^{n_1+1}(n-k)^{n_1-k_1}k^{k_1}a^{n_1}\bigr]^d;$$
  for instance $\mathrm{Disc}(x^n+ax+b)=(-1)^{n(n-1)/2}\bigl[n^nb^{n-1}
  +(-1)^{n+1}(n-1)^{n-1}a^n\bigr]$, which gives $256a^5+3125b^4$ for $n=5$.

* **4.9. Subresultants.** Let $f,g\in F[x]$ with $m>n\ge1$. For $0\le k<n$ let $M_k$ be the
  matrix with $n-k$ shifted rows of coefficients of $f$ and $m-k$ shifted rows of
  coefficients of $g$ (the rows of $x^{n-k-1}f,\ldots,f,x^{m-k-1}g,\ldots,g$ in the basis
  $x^{m+n-k-1},\ldots,1$). The **$k$-th subresultant** $\mathrm{Sres}_k(f,g)$ is the polynomial
  $\sum_{j=0}^k\det(M_k^{(j)})\,x^j$, where $M_k^{(j)}$ consists of the first $m+n-2k-1$
  columns of $M_k$ and the column of $x^j$; its coefficient $\sigma_k$ of $x^k$ is the
  **principal subresultant**. Then $\mathrm{Sres}_k\in(f,g)$, $\deg\mathrm{Sres}_k\le k$,
  $\mathrm{Sres}_0=\sigma_0=\mathrm{Res}(f,g)$, and, with $r_0=f$, $r_1=g$, $r_2,\ldots,r_\ell$
  the nonzero remainders of the Euclidean algorithm (item 2.6):
  (i) for $0\le k<n$, $\sigma_k\ne0$ if and only if $k=\deg r_i$ for some $i\ge2$;
  (ii) if $i\ge2$, $\deg r_i=k$ and $\deg r_{i-1}=d$, then $\mathrm{Sres}_k$ and
  $\mathrm{Sres}_{d-1}$ are nonzero scalar multiples of $r_i$, and $\mathrm{Sres}_j=0$ for
  $k<j<d-1$, as well as for $0\le j<\deg r_\ell$;
  (iii) for $1\le j\le n$, $\deg\gcd(f,g)\ge j$ if and only if
  $\sigma_0=\cdots=\sigma_{j-1}=0$.
  Over an integral domain the subresultants lie in $D[x]$ and so give the remainder sequence
  up to scalar factors without leaving $D$.

* **4.10. Elimination and extension.** Let $f,g\in F[x_1,\ldots,x_n]$ have positive degree in
  $x_1$, with leading coefficients $c_f,c_g\in F[x_2,\ldots,x_n]$ as polynomials in $x_1$, and
  let $h=\mathrm{Res}_{x_1}(f,g)$ be their resultant as polynomials in $x_1$. Then
  $h\in(f,g)\cap F[x_2,\ldots,x_n]$. If $F$ is algebraically closed and
  $c\in F^{n-1}$, then $h(c)=0$ if and only if $c_f(c)=c_g(c)=0$ or there is $a\in F$ with
  $f(a,c)=g(a,c)=0$. The **Extension Theorem** for an ideal with any number of generators is
  item 12.7.

## 5. Irreducibility criteria

This section collects tests that prove a given polynomial irreducible: reduction to a
quotient ring, divisibility conditions on the coefficients (Eisenstein, Schönemann, Newton
polygons), size conditions on coefficients or values, and complete answers for binomials and
trinomials. Throughout, $K$ is the field of fractions of $D$. For a prime $p$ and a nonzero
rational number $a$, $v_p(a)$ is the exponent of $p$ in $a$. By Gauss's lemma (section 3), a
polynomial of positive degree over a unique factorization domain that is not a product of two
polynomials of positive degree is irreducible in $K[x]$; a statement "irreducible over $\mathbb Q$"
for $f\in\mathbb Z[x]$ therefore says the same as "irreducible in $\mathbb Z[x]$" when $f$ is
primitive.

* **5.1. Reduction criterion.** Let $\varphi:D\to D'$ be a homomorphism of integral domains,
  extended to $D[x]\to D'[x]$ coefficientwise, and let $K'$ be the field of fractions of $D'$.
  If $f\in D[x]$ satisfies $\deg\varphi(f)=\deg f$ and $\varphi(f)$ is irreducible in
  $K'[x]$, then $f$ is not a product of two polynomials of positive degree in $D[x]$; if $D$
  is a unique factorization domain, $f$ is irreducible in $K[x]$. In particular, if
  $f\in\mathbb Z[x]$, $p$ is a prime with $p\nmid\mathop{\mathrm{lc}}(f)$, and the reduction
  of $f$ modulo $p$ is irreducible in $\mathbb F_p[x]$, then $f$ is irreducible over
  $\mathbb Q$. The converse fails: for all $a,b\in\mathbb Z$ the polynomial $x^4+ax^2+b^2$ is
  reducible modulo every prime, and $x^4+1$ is irreducible over $\mathbb Q$.

* **5.2. Eisenstein's criterion.** Let $P$ be a prime ideal of $D$ and
  $f=\sum_{i=0}^na_ix^i\in D[x]$ with $n\ge1$, $a_n\notin P$, $a_i\in P$ for $0\le i<n$, and
  $a_0\notin P^2$. Then $f$ is not a product of two polynomials of positive degree in $D[x]$.
  Hence, if $D$ is a unique factorization domain, $f$ is irreducible in $K[x]$, and it is
  irreducible in $D[x]$ when it is primitive. For example, $x^n-a$ is irreducible over
  $\mathbb Q$ for every $n\ge1$ and every square-free integer $a\ne\pm1$, and for a prime $p$
  the polynomial $1+x+\cdots+x^{p-1}$ is irreducible over $\mathbb Q$, because its
  translate by $x\mapsto x+1$ is an Eisenstein polynomial for $p$.

* **5.3. Schönemann's criterion.** Let $p$ be a prime, $e\ge1$, and $\varphi\in\mathbb Z[x]$
  monic with reduction $\bar\varphi$ irreducible in $\mathbb F_p[x]$. Let
  $F=\varphi^e+pg$ with $g\in\mathbb Z[x]$, $\deg g<e\deg\varphi$, and $\bar\varphi$ not
  dividing the reduction $\bar g$ in $\mathbb F_p[x]$. Then $F$ is irreducible in
  $\mathbb Z[x]$ and in $\mathbb Q[x]$. Eisenstein's criterion for monic polynomials over
  $\mathbb Z$ is the case $\varphi=x$.

* **5.4. Newton polygons (Dumas).** Let $p$ be a prime and $f=\sum_{i=0}^na_ix^i\in\mathbb
  Q[x]$ with $n\ge1$ and $a_0a_n\ne0$. The **Newton polygon** $N_p(f)$ is the lower boundary
  of the convex hull of the points $(i,v_p(a_i))$ with $a_i\ne0$; it is a polygonal path from
  $(0,v_p(a_0))$ to $(n,v_p(a_n))$ whose sides have increasing slopes. If $f=gh$ in
  $\mathbb Q[x]$, then for every rational $s$ the horizontal length of the side of slope $s$
  of $N_p(f)$ is the sum of the corresponding lengths for $N_p(g)$ and $N_p(h)$ (zero when
  there is no such side); thus $N_p(f)$ is obtained by joining the sides of $N_p(g)$ and
  $N_p(h)$ in order of slope. Consequently, if $N_p(f)$ is the single segment from
  $(0,v_p(a_0))$ to $(n,v_p(a_n))$ and $\gcd(n,v_p(a_0)-v_p(a_n))=1$, then $f$ is irreducible
  over $\mathbb Q$; for instance $x^n+cp^m$ with $p\nmid c$ and $\gcd(m,n)=1$. In several
  variables, the Newton polytope $C(F)$ of a nonzero (Laurent) polynomial $F$ over any field,
  the convex hull of its exponent vectors, satisfies $C(FG)=C(F)+C(G)$ (Minkowski sum).

* **5.5. A dominant coefficient.** Let $f=x^n+a_{n-1}x^{n-1}+\cdots+a_1x+a_0\in\mathbb Z[x]$
  with $n\ge1$ and $a_0\ne0$.
  (a) (Perron) If $|a_{n-1}|>1+|a_{n-2}|+\cdots+|a_0|$, then $f$ is irreducible over
  $\mathbb Q$; the same holds if $|a_{n-1}|\ge1+|a_{n-2}|+\cdots+|a_0|$ and
  $f(1)f(-1)\ne0$.
  (b) (Osada) If $a_0=\pm p$ with $p$ prime and $p>1+|a_{n-1}|+\cdots+|a_1|$, then $f$ is
  irreducible over $\mathbb Q$.
  (c) (Brauer) If $n\ge2$ and $c_1\ge c_2\ge\cdots\ge c_n\ge1$ are integers, then
  $x^n-c_1x^{n-1}-c_2x^{n-2}-\cdots-c_n$ is irreducible over $\mathbb Q$.

* **5.6. Polynomials with small values.** (a) (Pólya) Let $f\in\mathbb Z[x]$ have degree
  $n\ge1$ and put $m=\lceil n/2\rceil$. If there are $n$ distinct integers $b_1,\ldots,b_n$
  with $0<|f(b_i)|<m!/2^m$, then $f$ is irreducible over $\mathbb Q$.
  (b) (Schur) Let $a_1,\ldots,a_n$ be distinct integers, $n\ge1$. Then
  $(x-a_1)\cdots(x-a_n)-1$ is irreducible over $\mathbb Q$, and
  $(x-a_1)\cdots(x-a_n)+1$ is irreducible over $\mathbb Q$ except when $n=2$ and
  $|a_1-a_2|=2$, or $n=4$ and the $a_i$ are four consecutive integers; in these two cases it
  is the square of a polynomial in $\mathbb Z[x]$.
  (c) (Schur) For every $n\ge1$ the truncated exponential series
  $\sum_{k=0}^nx^k/k!$ is irreducible over $\mathbb Q$.

* **5.7. Cohn's criterion.** Let $b\ge2$ and let $p\ge b$ be a prime with base-$b$ expansion
  $p=\sum_{i=0}^ma_ib^i$, $0\le a_i\le b-1$, $a_m\ne0$. Then $\sum_{i=0}^ma_ix^i$ is
  irreducible in $\mathbb Z[x]$. The case $b=10$ is Cohn's theorem; the general base is due to
  Brillhart, Filaseta and Odlyzko.

* **5.8. Binomials (Capelli).** Let $F$ be a field, $n\ge2$ and $a\in F$. Then $x^n-a$ is
  reducible in $F[x]$ if and only if $a=b^p$ for some prime $p\mid n$ and some $b\in F$, or
  $4\mid n$ and $a=-4b^4$ for some $b\in F$. For example
  $x^4+4=(x^2-2x+2)(x^2+2x+2)$.

* **5.9. Trinomials with coefficients $\pm1$ (Ljunggren, Selmer).** Let $n>2m\ge2$,
  $\varepsilon,\varepsilon'\in\{1,-1\}$, $d=\gcd(n,m)$, $n=dn_1$ and $m=dm_1$. Then
  $x^n+\varepsilon x^m+\varepsilon'$ is irreducible over $\mathbb Q$ unless
  $n_1+m_1\equiv0\pmod3$ and one of the following holds: $n_1,m_1$ are both odd and
  $\varepsilon=1$; $n_1$ is even and $\varepsilon'=1$; $m_1$ is even and
  $\varepsilon=\varepsilon'$. In these exceptional cases
  $x^n+\varepsilon x^m+\varepsilon'=(x^{2d}+\varepsilon^{m_1}\varepsilon'^{n_1}x^d+1)\,g$
  with $g$ irreducible over $\mathbb Q$. Since $x^nf(1/x)$ replaces $m$ by $n-m$, this covers
  every trinomial $x^n\pm x^m\pm1$ with $n\ne2m$. In particular (Selmer) $x^n-x-1$ is
  irreducible over $\mathbb Q$ for every $n\ge2$, and $x^n+x+1$ is irreducible over
  $\mathbb Q$ if and only if $n=2$ or $n\not\equiv2\pmod3$.

* **5.10. Hilbert's irreducibility theorem.** Let
  $F_1,\ldots,F_h\in\mathbb Q[t_1,\ldots,t_r,x_1,\ldots,x_s]$ be irreducible over
  $\mathbb Q$, none of them lying in $\mathbb Q[t_1,\ldots,t_r]$, and let
  $F_0\in\mathbb Q[t_1,\ldots,t_r]$ be nonzero. Then there are $a\in\mathbb N$, $a\ge1$, and
  $b\in\mathbb Z^r$ such that for every $t^*\in\mathbb Z^r$ with $t^*\equiv b\pmod a$ one has
  $F_0(t^*)\ne0$ and every $F_j(t^*,x_1,\ldots,x_s)$ is irreducible over $\mathbb Q$. In
  particular, if $F\in\mathbb Q[t,x]$ is irreducible and has positive degree in $x$, then
  $F(t_0,x)$ is irreducible in $\mathbb Q[x]$ for infinitely many integers $t_0$. The same
  holds with $\mathbb Q$ replaced by any number field, still with integer points
  $t^*\in\mathbb Z^r$.

## 6. Symmetric polynomials and the relations between roots and coefficients

The symmetric group $S_n$ acts on $R[x_1,\ldots,x_n]$ by permuting the variables, and a
polynomial is **symmetric** if it is fixed by every permutation; the symmetric polynomials
form a subring $R[x_1,\ldots,x_n]^{S_n}$. For $k\ge0$ the **elementary**, **complete** and
**power-sum** symmetric polynomials are
$$e_k=\sum_{i_1<\cdots<i_k}x_{i_1}\cdots x_{i_k},\qquad
h_k=\sum_{i_1\le\cdots\le i_k}x_{i_1}\cdots x_{i_k},\qquad p_k=\sum_{i=1}^nx_i^k\ (k\ge1),$$
with $e_0=h_0=1$, $e_k=0$ for $k>n$, and $e_k=h_k=0$ for $k<0$. For a partition
$\lambda=(\lambda_1\ge\cdots\ge\lambda_n\ge0)$, the **monomial symmetric polynomial**
$m_\lambda$ is the sum of the distinct monomials $x_1^{\alpha_1}\cdots x_n^{\alpha_n}$ with
$(\alpha_1,\ldots,\alpha_n)$ a rearrangement of $\lambda$. The discriminant and the resultant,
which are also symmetric functions of roots, are treated in section 4.

* **6.1. Generating functions.** In $R[x_1,\ldots,x_n][[t]]$ put
  $E(t)=\sum_{k\ge0}e_kt^k$, $H(t)=\sum_{k\ge0}h_kt^k$ and $P(t)=\sum_{k\ge1}p_kt^{k-1}$.
  Then
  $$E(t)=\prod_{i=1}^n(1+x_it),\qquad H(t)=\prod_{i=1}^n(1-x_it)^{-1},\qquad
  P(t)=\sum_{i=1}^n\frac{x_i}{1-x_it},$$
  $E(-t)H(t)=1$, $P(t)H(t)=H'(t)$ and $P(-t)E(t)=E'(t)$. Equivalently,
  $\sum_{r=0}^k(-1)^re_rh_{k-r}=0$ for every $k\ge1$.

* **6.2. Fundamental theorem on symmetric polynomials.** For every commutative ring $R$:
  (a) $R[x_1,\ldots,x_n]^{S_n}=R[e_1,\ldots,e_n]$, and $e_1,\ldots,e_n$ are algebraically
  independent over $R$; equivalently, every symmetric $f$ is $g(e_1,\ldots,e_n)$ for a
  unique $g\in R[y_1,\ldots,y_n]$. If $f$ has total degree $d$, then $g$ has weight at most
  $d$, where $y_1^{k_1}\cdots y_n^{k_n}$ has weight $k_1+2k_2+\cdots+nk_n$, and $g$ is
  isobaric of weight $d$ when $f$ is homogeneous of degree $d$.
  (b) The $m_\lambda$, for partitions $\lambda$ with at most $n$ nonzero parts, form a basis
  of the $R$-module $R[x_1,\ldots,x_n]^{S_n}$.
  (c) $R[x_1,\ldots,x_n]^{S_n}=R[h_1,\ldots,h_n]$, with $h_1,\ldots,h_n$ algebraically
  independent over $R$.
  (d) $R[x_1,\ldots,x_n]$ is a free module of rank $n!$ over $R[x_1,\ldots,x_n]^{S_n}$, with
  basis the monomials $x_1^{v_1}\cdots x_n^{v_n}$ with $0\le v_i\le i-1$.

* **6.3. Newton's identities.** For every $k\ge1$,
  $$p_k-e_1p_{k-1}+e_2p_{k-2}-\cdots+(-1)^{k-1}e_{k-1}p_1+(-1)^kk\,e_k=0,$$
  where $e_j=0$ for $j>n$. Thus for $1\le k\le n$ the identity involves $k\,e_k$, while for
  $k>n$ it reads $p_k-e_1p_{k-1}+\cdots+(-1)^ne_np_{k-n}=0$. Likewise
  $kh_k=\sum_{r=1}^kp_rh_{k-r}$ for $k\ge1$.

* **6.4. Power sums.** (a) If $n!$ is invertible in $R$ (for instance, if $R$ is a
  $\mathbb Q$-algebra), then $R[x_1,\ldots,x_n]^{S_n}=R[p_1,\ldots,p_n]$, with
  $p_1,\ldots,p_n$ algebraically independent over $R$. Over $\mathbb Z$ this fails: for
  $n=2$, $e_2=\tfrac12(p_1^2-p_2)$ does not lie in $\mathbb Z[p_1,p_2]$.
  (b) Over a $\mathbb Q$-algebra, for $k\ge1$,
  $$e_k=\sum_{|\lambda|=k}\varepsilon_\lambda z_\lambda^{-1}p_\lambda,\qquad
  h_k=\sum_{|\lambda|=k}z_\lambda^{-1}p_\lambda,$$
  summed over the partitions $\lambda$ of $k$, where
  $p_\lambda=p_{\lambda_1}p_{\lambda_2}\cdots$, $z_\lambda=\prod_{i\ge1}i^{m_i}m_i!$ with
  $m_i$ the number of parts equal to $i$, and $\varepsilon_\lambda=(-1)^{k-\ell(\lambda)}$
  with $\ell(\lambda)$ the number of parts.
  (c) (Waring's formula) Over any $R$, for $k\ge1$,
  $$p_k=\sum(-1)^{k-(r_1+\cdots+r_n)}\,
  \frac{k\,(r_1+\cdots+r_n-1)!}{r_1!\cdots r_n!}\,e_1^{r_1}\cdots e_n^{r_n},$$
  summed over $(r_1,\ldots,r_n)\in\mathbb N^n$ with $r_1+2r_2+\cdots+nr_n=k$; the
  coefficients are integers.
  (d) If $D$ is an integral domain and $n!\ne0$ in $D$, two $n$-tuples in $D$ with the same
  values of $p_1,\ldots,p_n$ are permutations of each other.

* **6.5. Vieta's formulas.** If $f=a_nx^n+\cdots+a_1x+a_0\in R[x]$ and
  $f=a_n(x-\alpha_1)\cdots(x-\alpha_n)$ in $B[x]$ for some commutative ring $B\supseteq R$,
  then
  $$a_{n-k}=(-1)^ka_n\,e_k(\alpha_1,\ldots,\alpha_n)\qquad(0\le k\le n).$$
  In particular, if $F$ is a field and $f\in F[x]$ has degree $n\ge1$ and roots
  $\alpha_1,\ldots,\alpha_n$ in a splitting field, then
  $e_k(\alpha_1,\ldots,\alpha_n)=(-1)^ka_{n-k}/a_n$.

* **6.6. Symmetric functions of the roots.** Let
  $f=x^n+c_1x^{n-1}+\cdots+c_n\in R[x]$ be monic and let $g\in R[x_1,\ldots,x_n]$ be
  symmetric, $g=G(e_1,\ldots,e_n)$ as in item 6.2. Put
  $a=G(-c_1,c_2,\ldots,(-1)^nc_n)\in R$. Then for every ring homomorphism
  $\rho:R\to B$ and every factorization $\rho(f)=\prod_{i=1}^n(x-\beta_i)$ in $B[x]$ one has
  $g(\beta_1,\ldots,\beta_n)=\rho(a)$, and $a$ is the only element of $R$ with this
  property. In particular, if $f\in\mathbb Z[x]$ is monic and $g\in\mathbb Z[x_1,\ldots,x_n]$
  is symmetric, then $g(\alpha_1,\ldots,\alpha_n)\in\mathbb Z$ for the complex roots
  $\alpha_i$ of $f$; and over a field $F$, symmetric polynomial expressions with coefficients
  in $F$ in the roots of $f\in F[x]$ lie in $F$.

* **6.7. Alternating polynomials.** Let
  $\Delta=\prod_{1\le i<j\le n}(x_i-x_j)=\det(x_i^{\,n-j})_{1\le i,j\le n}$ (Vandermonde).
  A polynomial $f$ is **alternating** if $\sigma f=\mathop{\mathrm{sgn}}(\sigma)f$ for all
  $\sigma\in S_n$. If $D$ is an integral domain of characteristic $\ne2$, every alternating
  $f\in D[x_1,\ldots,x_n]$ is $\Delta g$ for a unique symmetric $g$. If moreover $2$ is
  invertible in $D$, every polynomial invariant under the alternating group $A_n$ is
  $g+h\Delta$ with $g,h$ symmetric, uniquely if $n\ge2$. The square $\Delta^2$ is symmetric, hence a
  polynomial in $e_1,\ldots,e_n$ with integer coefficients; for instance
  $\Delta^2=e_1^2-4e_2$ for $n=2$ and
  $\Delta^2=e_1^2e_2^2-4e_2^3-4e_1^3e_3+18e_1e_2e_3-27e_3^2$ for $n=3$.

* **6.8. Schur polynomials.** For $\alpha\in\mathbb N^n$ put
  $a_\alpha=\det(x_i^{\alpha_j})_{1\le i,j\le n}$ and $\delta=(n-1,n-2,\ldots,0)$, so that
  $a_\delta=\Delta$. For a partition $\lambda$ with at most $n$ parts, $a_{\lambda+\delta}$ is
  divisible by $a_\delta$ in $\mathbb Z[x_1,\ldots,x_n]$, and the **Schur polynomial**
  $s_\lambda=a_{\lambda+\delta}/a_\delta$ is symmetric and homogeneous of degree $|\lambda|$.
  The $s_\lambda$ with at most $n$ parts form a $\mathbb Z$-basis of
  $\mathbb Z[x_1,\ldots,x_n]^{S_n}$, with $s_{(k)}=h_k$ and $s_{(1^k)}=e_k$ for $k\le n$.
  (Jacobi–Trudi) $s_\lambda=\det(h_{\lambda_i-i+j})_{1\le i,j\le n}$, and
  $s_\lambda=\det(e_{\lambda'_i-i+j})_{1\le i,j\le m}$ for every $m\ge\lambda_1$, where
  $\lambda'$ is the conjugate partition.

## 7. Real roots: counting and isolation

Throughout this section $R$ is a real closed field (item 7.1), for example $\mathbb R$ or the
field of real algebraic numbers, and $C=R[i]$ is its algebraic closure; for $z=a+bi\in C$ put
$|z|=\sqrt{a^2+b^2}\in R$. Statements 7.1 to 7.8 hold over every real closed field, except the last
sentence of 7.8, which is stated for $R=\mathbb R$; statement 7.9 uses continued fractions and is
stated over $\mathbb R$. The number of **sign variations** $\mathrm{Var}(c_0,\ldots,c_m)$ of a
finite sequence in $R$ is the number of indices at which consecutive terms of the sequence obtained
by deleting the zeros have opposite signs; for $f\in R[x]$, $\mathrm{Var}(f)$ is the number of sign
variations of its coefficient sequence. For $f\ne0$ the sign of $f$ at $+\infty$ is the sign of
$\mathop{\mathrm{lc}}(f)$ and at $-\infty$ that of $(-1)^{\deg f}\mathop{\mathrm{lc}}(f)$. For a
sequence $\mathcal P=(P_0,\ldots,P_k)$ of polynomials and $a,b\in R\cup\{\pm\infty\}$,
$\mathrm{Var}(\mathcal P;a)=\mathrm{Var}(P_0(a),\ldots,P_k(a))$ and $\mathrm{Var}(\mathcal
P;a,b)=\mathrm{Var}(\mathcal P;a)-\mathrm{Var}(\mathcal P;b)$. The **signed remainder sequence**
$\mathrm{SRemS}(P,Q)$ of $P,Q\in R[x]$, not both $0$, is $P_0=P$, $P_1=Q$, $P_{j+1}=-(P_{j-1}\bmod
P_j)$, stopped at the last nonzero term, which is a greatest common divisor of $P$ and $Q$. The
**Sturm sequence** of $f\ne0$ is $\mathrm{SRemS}(f,f')$.

* **7.1. Real closed fields.** A field $R$ is **real closed** if it is ordered, every positive
  element is a square, and every polynomial of odd degree in $R[x]$ has a root in $R$. For a
  field $R$ the following are equivalent: (i) $R$ is real closed; (ii) $-1$ is not a square in
  $R$ and $R[i]=R[t]/(t^2+1)$ is algebraically closed; (iii) $R$ is ordered and has the
  **intermediate value property**: if $f\in R[x]$, $a<b$ and $f(a)f(b)<0$, then $f(c)=0$ for
  some $c\in(a,b)$; (iv) $-1$ is not a sum of squares in $R$ and no proper algebraic extension
  of $R$ has this property. A real closed field has exactly one ordering, whose nonnegative
  elements are the squares. The monic irreducible polynomials in $R[x]$ are $x-c$ and
  $(x-c)^2+d^2$ with $c,d\in R$, $d\ne0$. Rolle's theorem holds: if $a<b$ and
  $f(a)=f(b)=0$, then $f'$ has a root in $(a,b)$; hence the mean value theorem holds for
  polynomials. Every ordered field $K$ has a **real closure**, an algebraic extension that is
  real closed and whose ordering extends that of $K$, and two real closures of $K$ are
  isomorphic over $K$ by a unique isomorphism.

* **7.2. Cauchy's root bound.** Let $f=a_nx^n+\cdots+a_0\in R[x]$ with $n\ge1$ and
  $a_n\ne0$, and put $B=1+\max_{0\le i<n}|a_i/a_n|$. Every root $z\in C$ of $f$ satisfies
  $|z|<B$. In particular all real roots of $f$ lie in $(-B,B)$, $f$ has the sign of $a_n$ on
  $[B,\infty)$ and the sign of $(-1)^na_n$ on $(-\infty,-B]$.

* **7.3. Descartes' rule of signs.** Let $f\in R[x]$ be nonzero and let $\mathrm{pos}(f)$ be
  the number of its positive roots, counted with multiplicity. Then
  $\mathrm{Var}(f)\ge\mathrm{pos}(f)$ and $\mathrm{Var}(f)-\mathrm{pos}(f)$ is even. In
  particular $f$ has no positive root if $\mathrm{Var}(f)=0$ and exactly one, which is simple,
  if $\mathrm{Var}(f)=1$. If all roots of $f$ in $C$ lie in $R$, then
  $\mathrm{Var}(f)=\mathrm{pos}(f)$.

* **7.4. Budan–Fourier theorem.** Let $f\in R[x]$ have degree $n\ge0$ and let
  $\mathrm{Der}(f)=(f,f',\ldots,f^{(n)})$. For $a<b$ in $R\cup\{\pm\infty\}$, let
  $\mathrm{num}(f;(a,b])$ be the number of roots of $f$ in $(a,b]$ counted with multiplicity.
  Then $\mathrm{Var}(\mathrm{Der}(f);a,b)\ge\mathrm{num}(f;(a,b])$ and the difference is even.
  If all roots of $f$ in $C$ lie in $R$, equality holds. Descartes' rule (item 7.3) is the case
  $a=0$, $b=+\infty$, since $\mathrm{Var}(\mathrm{Der}(f);0)=\mathrm{Var}(f)$ and
  $\mathrm{Var}(\mathrm{Der}(f);+\infty)=0$. The inequality holds for $f$ over any ordered
  field, counting the roots in that field; the parity statement needs a real closed field: for
  $f=x^2-2$ over $\mathbb Q$, $a=0$, $b=2$, the difference is $1$ and there is no root.

* **7.5. Sturm's theorem.** Let $f\in R[x]$ be nonzero and let $a<b$ be elements of
  $R\cup\{\pm\infty\}$ that are not roots of $f$. Then $\mathrm{Var}(\mathrm{SRemS}(f,f');a,b)$
  is the number of distinct roots of $f$ in $(a,b)$. In particular
  $\mathrm{Var}(\mathrm{SRemS}(f,f');-\infty,+\infty)$, which depends only on the degrees and
  leading coefficients of the Sturm sequence, is the number of distinct real roots of $f$.

* **7.6. Cauchy index and Tarski queries.** For $P\ne0$ and $Q$ in $R[x]$ and $a<b$ in
  $R\cup\{\pm\infty\}$, the **Cauchy index** $\mathrm{Ind}(Q/P;a,b)$ is the number of points of
  $(a,b)$ at which $Q/P$ jumps from $-\infty$ to $+\infty$ minus the number at which it jumps
  from $+\infty$ to $-\infty$ (a jump occurs at a root of $P$ whose multiplicity exceeds its
  multiplicity as a root of $Q$ by an odd number). The **Tarski query** of $g$ for $f\ne0$ is
  $\mathrm{TaQ}(g,f;a,b)=\sum\mathrm{sign}\,g(x)$, the sum over the distinct roots $x$ of $f$ in
  $(a,b)$. If $a$ and $b$ are not roots of $P$, then
  $\mathrm{Var}(\mathrm{SRemS}(P,Q);a,b)=\mathrm{Ind}(Q/P;a,b)$, and
  $\mathrm{TaQ}(g,f;a,b)=\mathrm{Ind}(f'g/f;a,b)$; hence, if $a,b$ are not roots of $f$
  (**Sturm–Tarski theorem**, also called Sylvester's theorem),
  $$\mathrm{Var}(\mathrm{SRemS}(f,f'g);a,b)=\#\{x\in(a,b):f(x)=0,\ g(x)>0\}
  -\#\{x\in(a,b):f(x)=0,\ g(x)<0\}.$$
  Writing $c_{>0},c_{=0},c_{<0}$ for the numbers of distinct roots of $f$ in $(a,b)$ at which
  $g$ is positive, zero or negative, one has $\mathrm{TaQ}(1,f;a,b)=c_{>0}+c_{=0}+c_{<0}$,
  $\mathrm{TaQ}(g,f;a,b)=c_{>0}-c_{<0}$ and $\mathrm{TaQ}(g^2,f;a,b)=c_{>0}+c_{<0}$, so these
  three Tarski queries determine $c_{>0}$, $c_{=0}$ and $c_{<0}$. Sturm's theorem (item 7.5) is
  the case $g=1$.

* **7.7. Hermite's quadratic form.** Let $f\in R[x]$ have degree $n\ge1$, and for $g\in R[x]$
  let $\mathrm{Her}(f,g)$ be the symmetric $n\times n$ matrix with entries
  $h_{jk}=\sum_{\alpha}\mu(\alpha)g(\alpha)\alpha^{j+k}$ ($0\le j,k\le n-1$), the sum over the
  distinct roots $\alpha\in C$ of $f$ with multiplicities $\mu(\alpha)$. Its entries lie in
  $R$: $h_{jk}$ is the trace of multiplication by $gx^{j+k}$ on $R[x]/(f)$. Then (**Hermite's
  theorem**) the rank of $\mathrm{Her}(f,g)$ is the number of distinct roots $\alpha\in C$ of
  $f$ with $g(\alpha)\ne0$, and its signature is $\mathrm{TaQ}(g,f;-\infty,+\infty)$. For $g=1$
  the matrix is the Hankel matrix $(N_{j+k})$ of the Newton sums
  $N_m=\sum_\alpha\mu(\alpha)\alpha^m$ (**Sylvester–Hermite theorem**): its rank is the number of
  distinct roots of $f$ in $C$ and its signature is the number of distinct roots of $f$ in
  $R$. Consequently all roots of $f$ lie in $R$ if and only if $(N_{j+k})$ is positive
  semidefinite, and $f$ has $n$ distinct real roots if and only if it is positive definite.

* **7.8. Descartes' bound on an interval; the theorem of three circles.** Let $f\in R[x]$ have
  degree $n\ge1$, let $a<b$ in $R$, and let $V_{a,b}(f)$ be the number of sign variations of the
  coefficients of $(1+x)^nf\bigl((a+bx)/(1+x)\bigr)$, which is also the number of sign variations of
  the coefficients of $f$ in the Bernstein basis $\binom ni(x-a)^i(b-x)^{n-i}/(b-a)^n$ of $[a,b]$.
  Then $V_{a,b}(f)$ is at least the number of roots of $f$ in $(a,b)$, counted with multiplicity,
  and the difference is even. Let $f$ be squarefree. (**Theorem of three circles.**) If $f$ has no
  root in the closed disc with diameter $[a,b]$, then $V_{a,b}(f)=0$; if $f(a)f(b)\ne0$ and $f$ has
  exactly one root in the union of the two closed discs of radius $(b-a)/\sqrt3$ centred at
  $\frac{a+b}2\pm\frac{b-a}{2\sqrt3}\,i$ (the discs whose boundary circles circumscribe the two
  equilateral triangles on $[a,b]$), then $V_{a,b}(f)=1$. Consequently, if $f(a)f(b)\ne0$ and
  $2(b-a)$ is smaller than the minimal distance between two roots of $f$ in $C$, then
  $V_{a,b}(f)\in\{0,1\}$ and $V_{a,b}(f)$ is the number of roots of $f$ in $(a,b)$. Hence, if
  $R$ is archimedean and $f$ is squarefree, starting from the interval $(-B,B)$ of item 7.2,
  discarding intervals with $V_{a,b}=0$, keeping those with $V_{a,b}=1$ and bisecting those with
  $V_{a,b}\ge2$ (testing the midpoints separately) isolates the real roots of
  $f$ in finitely many steps (**Descartes' method** of real root isolation).

* **7.9. Vincent's theorem.** Let $K$ be an archimedean ordered field (for example $\mathbb R$
  or $\mathbb Q$), and let $f\in K[x]$ be squarefree of degree $n\ge1$, let
  $a_0\in K$ and let $a_1,a_2,\ldots$ be a finite or infinite sequence of elements $\ge1$ of
  $K$ (classically $a_0\ge0$ and $a_1,a_2,\ldots\ge1$ are integers), and let $p_m/q_m$ be the
  convergents of the continued fraction $[a_0;a_1,a_2,\ldots]$ (with $p_{-1}=1$, $q_{-1}=0$; if
  the sequence ends, the convergents are continued constantly from the last one). Then for all
  sufficiently large $m$ the polynomial
  $$(q_my+q_{m-1})^nf\Bigl(\frac{p_my+p_{m-1}}{q_my+q_{m-1}}\Bigr)$$
  has at most one sign variation. Since $y\mapsto(p_my+p_{m-1})/(q_my+q_{m-1})$ maps
  $(0,\infty)$ onto the open interval between $p_{m-1}/q_{m-1}$ and $p_m/q_m$ when these two
  convergents differ, by item 7.3 that interval then contains no root or exactly one root of
  $f$. The number of steps $m$ needed can
  be bounded in terms of $n$ and the minimal distance between the roots of $f$ in $\mathbb C$
  (Uspensky, Akritas); on this rests the continued-fraction method of real root isolation.

## 8. Cyclotomic polynomials

The cyclotomic polynomials are the irreducible factors over $\mathbb Q$ of $x^n-1$. Throughout,
$\zeta_n=e^{2\pi i/n}$, $\varphi$ is Euler's function, $\mu$ is the Möbius function, and for
an integer $a$ prime to $n$, $\mathop{\mathrm{ord}}_n(a)$ is the multiplicative order of $a$
modulo $n$. The Galois group of $\mathbb Q(\zeta_n)$ over $\mathbb Q$ is treated in
section 11, and general polynomials over finite fields in section 9.

* **8.1. Definition and product formula.** For $n\ge1$ the $n$-th **cyclotomic polynomial**
  is
  $$\Phi_n(x)=\prod_{\substack{1\le k\le n\\ \gcd(k,n)=1}}(x-\zeta_n^k),$$
  the monic polynomial whose roots are the primitive $n$-th roots of unity. Then
  $$x^n-1=\prod_{d\mid n}\Phi_d(x),\qquad \Phi_n(x)=\prod_{d\mid n}(x^d-1)^{\mu(n/d)},$$
  $\Phi_n\in\mathbb Z[x]$, and $\deg\Phi_n=\varphi(n)$. For example $\Phi_1=x-1$,
  $\Phi_2=x+1$, and for a prime $p$ and $k\ge1$,
  $\Phi_p=1+x+\cdots+x^{p-1}$ and $\Phi_{p^k}(x)=\Phi_p(x^{p^{k-1}})$. If $F$ is a field whose
  characteristic does not divide $n$, the image of $\Phi_n$ in $F[x]$ has as its roots in
  $\overline F$ exactly the $\varphi(n)$ primitive $n$-th roots of unity, each simple.

* **8.2. Irreducibility over $\mathbb Q$.** For every $n\ge1$, $\Phi_n$ is irreducible in
  $\mathbb Q[x]$ and in $\mathbb Z[x]$ (Gauss for $n$ prime; Kronecker and Dedekind in
  general). Hence $\Phi_n$ is the minimal polynomial over $\mathbb Q$ of every primitive
  $n$-th root of unity, $[\mathbb Q(\zeta_n):\mathbb Q]=\varphi(n)$, and
  $x^n-1=\prod_{d\mid n}\Phi_d$ is the factorization of $x^n-1$ into irreducibles in
  $\mathbb Z[x]$.

* **8.3. Change of index.** Let $p$ be a prime and $n\ge1$.
  (a) If $p\mid n$ then $\Phi_{pn}(x)=\Phi_n(x^p)$; if $p\nmid n$ then
  $\Phi_{pn}(x)\Phi_n(x)=\Phi_n(x^p)$.
  (b) If $r$ is the product of the distinct primes dividing $n$, then
  $\Phi_n(x)=\Phi_r(x^{n/r})$.
  (c) If $n>1$ is odd, then $\Phi_{2n}(x)=\Phi_n(-x)$.

* **8.4. Symmetry and special values.** For $n\ge2$, $\Phi_n(0)=1$ and $\Phi_n$ is
  palindromic: $x^{\varphi(n)}\Phi_n(1/x)=\Phi_n(x)$; for $n\ge3$, $\varphi(n)$ is even and
  $\Phi_n$ has no real root. Moreover
  $\Phi_n(1)=0$ for $n=1$, $\Phi_n(1)=p$ if $n=p^k$ with $p$ prime and $k\ge1$, and
  $\Phi_n(1)=1$ if $n$ has at least two distinct prime factors; and $\Phi_1(-1)=-2$,
  $\Phi_2(-1)=0$, $\Phi_n(-1)=p$ if $n=2p^k$ with $p$ prime and $k\ge1$ (including $p=2$),
  and $\Phi_n(-1)=1$ otherwise.

* **8.5. Discriminant and resultants.** With the conventions of section 4 (for monic $f$ with
  roots $\alpha_1,\ldots,\alpha_n$, $\mathrm{Res}(f,g)=\prod_{i}g(\alpha_i)$ and
  $\mathrm{Disc}(f)=\prod_{i<j}(\alpha_i-\alpha_j)^2$):
  (a) for $n\ge3$,
  $$\mathrm{Disc}(\Phi_n)=(-1)^{\varphi(n)/2}\,
  \frac{n^{\varphi(n)}}{\prod_{p\mid n}p^{\varphi(n)/(p-1)}},$$
  the product over the primes dividing $n$;
  (b) for $1\le n<m$, $\mathrm{Res}(\Phi_n,\Phi_m)=p^{\varphi(n)}$ if $m/n$ is a
  power of a prime $p$, and $\mathrm{Res}(\Phi_n,\Phi_m)=1$ otherwise.

* **8.6. Coefficients.** (a) (Migotti) If $p\ne q$ are primes, every coefficient of
  $\Phi_{pq}$ lies in $\{-1,0,1\}$; by item 8.3 the same holds for $\Phi_n$ whenever $n$ has at
  most two odd prime factors.
  (b) For $n<105$ all coefficients of $\Phi_n$ lie in $\{-1,0,1\}$. The polynomial
  $\Phi_{105}$, of degree $48$, has the coefficient $-2$ at $x^7$ and at $x^{41}$, and all its
  other coefficients lie in $\{-1,0,1\}$.
  (c) (Schur) If $t\ge3$ is odd and $p_1<\cdots<p_t$ are primes with $p_1+p_2>p_t$, then the
  coefficient of $x^{p_t}$ in $\Phi_{p_1\cdots p_t}$ is $1-t$. Such primes exist for every
  $t$, so the coefficients of the cyclotomic polynomials are unbounded; in fact every
  integer is a coefficient of some $\Phi_n$ (Suzuki).

* **8.7. Prime divisors of $\Phi_n(a)$.** Let $n\ge1$, $a\in\mathbb Z$ and $p$ a prime with
  $p\nmid n$. Then $p\mid\Phi_n(a)$ if and only if $p\nmid a$ and $a$ has multiplicative order
  exactly $n$ modulo $p$; in that case $p\equiv1\pmod n$. Conversely every prime
  $p\equiv1\pmod n$ divides $\Phi_n(a)$ for some $a\in\mathbb Z$. Consequently there are
  infinitely many primes $p\equiv1\pmod n$.

* **8.8. Reduction modulo a prime.** By item 9.4, for a prime $p$ not dividing $n$ the image
  of $\Phi_n$ in $\mathbb F_p[x]$ is a product of distinct irreducible factors of degree
  $\mathop{\mathrm{ord}}_n(p)$. In particular $\Phi_n$ is reducible modulo every prime when
  $(\mathbb Z/n\mathbb Z)^\times$ is not cyclic (for example $\Phi_8=x^4+1$). If $n=mp^k$ with $p$
  prime, $k\ge1$ and $p\nmid m$, then $\Phi_n\equiv\Phi_m^{\varphi(p^k)}\pmod p$.

## 9. Polynomials over finite fields

Throughout this section $p$ is a prime, $q$ is a power of $p$, and $\mathbb F_q$ is the field
with $q$ elements. Over a finite field every irreducible polynomial is separable, the
irreducible polynomials of each degree can be counted exactly, and every function is a
polynomial function. For $e\ge1$ with $\gcd(e,q)=1$, $\mathop{\mathrm{ord}}_e(q)$ is the least
$k\ge1$ with $q^k\equiv1\pmod e$, and $\varphi$ and $\mu$ are Euler's and Möbius' functions.

* **9.1. Finite fields.** For every prime $p$ and every $n\ge1$ there is a field with $p^n$
  elements. It is a splitting field of $x^{p^n}-x$ over $\mathbb F_p$, its elements are exactly
  the roots of this polynomial, and any two fields with $p^n$ elements are isomorphic. Every
  finite field has $p^n$ elements for some prime $p$ and some $n\ge1$. Inside an algebraic
  closure of $\mathbb F_p$, the field $\mathbb F_{p^d}$ is contained in $\mathbb F_{p^n}$ if and
  only if $d\mid n$. The multiplicative group $\mathbb F_q^\times$ is cyclic; a generator is a
  **primitive element** of $\mathbb F_q$. The automorphism group of $\mathbb F_{q^n}$ over
  $\mathbb F_q$ is cyclic of order $n$, generated by the Frobenius map $a\mapsto a^q$.

* **9.2. Irreducible polynomials and $x^{q^n}-x$.** Let $f\in\mathbb F_q[x]$ be irreducible of
  degree $m\ge1$. Then $f$ has a root $\alpha\in\mathbb F_{q^m}$, its roots are the $m$ distinct
  elements $\alpha,\alpha^q,\ldots,\alpha^{q^{m-1}}$, and $\mathbb F_{q^m}$ is a splitting field
  of $f$; in particular $f$ has no multiple roots. For $n\ge1$, $f$ divides $x^{q^n}-x$ if and
  only if $m\mid n$, and
  $$x^{q^n}-x=\prod_{\substack{g\ \text{monic irreducible}\\ \deg g\,\mid\,n}}g .$$
  Over $\mathbb F_{q^k}$, $k\ge1$, the polynomial $f$ factors into $\gcd(k,m)$ irreducible
  polynomials, each of degree $m/\gcd(k,m)$; so $f$ stays irreducible over $\mathbb F_{q^k}$ if
  and only if $\gcd(k,m)=1$.

* **9.3. Number of irreducible polynomials (Gauss's formula).** Let $N_q(n)$ be the number of
  monic irreducible polynomials of degree $n\ge1$ in $\mathbb F_q[x]$. Then
  $\sum_{d\mid n}d\,N_q(d)=q^n$, and by Möbius inversion
  $$N_q(n)=\frac1n\sum_{d\mid n}\mu(d)\,q^{n/d}.$$
  Moreover $N_q(n)\ge1$ for every $n\ge1$, so $\mathbb F_q$ has an extension of every degree, and
  $$\frac{q^n-2q^{n/2}}{n}\le N_q(n)\le\frac{q^n}{n},$$
  so that $N_q(n)\sim q^n/n$ as $q^n\to\infty$.

* **9.4. Cyclotomic polynomials over $\mathbb F_q$.** Let $n\ge1$ with $\gcd(n,q)=1$, let
  $\Phi_n\in\mathbb Z[x]$ be the $n$-th cyclotomic polynomial, and put
  $d=\mathop{\mathrm{ord}}_n(q)$. Then the image of $\Phi_n$ in $\mathbb F_q[x]$ is the product of
  $\varphi(n)/d$ distinct monic irreducible polynomials, each of degree $d$. The field
  $\mathbb F_{q^d}$ is generated over $\mathbb F_q$ by a primitive $n$-th root of unity and is a
  splitting field of each of these factors. In particular $\Phi_n$ is irreducible over
  $\mathbb F_q$ if and only if $q$ generates the group $(\mathbb Z/n\mathbb Z)^\times$.

* **9.5. Order of a polynomial; primitive polynomials.** Let $f\in\mathbb F_q[x]$ have degree
  $m\ge1$ and $f(0)\ne0$. There is a positive integer $e\le q^m-1$ with $f\mid x^e-1$; the least
  such $e$ is the **order** $\mathop{\mathrm{ord}}(f)$, and $f\mid x^c-1$ if and only if
  $\mathop{\mathrm{ord}}(f)\mid c$. If $f$ is irreducible, $\mathop{\mathrm{ord}}(f)$ equals the
  multiplicative order of any root of $f$ in $\mathbb F_{q^m}^\times$; hence it divides
  $q^m-1$, and $m=\mathop{\mathrm{ord}}_e(q)$ where $e=\mathop{\mathrm{ord}}(f)$. For $e\ge1$ with
  $\gcd(e,q)=1$ the number of monic irreducible $f$ with $f(0)\ne0$, degree $m$ and order $e$ is
  $\varphi(e)/m$ if $m=\mathop{\mathrm{ord}}_e(q)$ and $0$ otherwise. A **primitive polynomial** of
  degree $m$ is the minimal polynomial over $\mathbb F_q$ of a primitive element of
  $\mathbb F_{q^m}$. A polynomial $f$ of degree $m\ge1$ is primitive if and only if it is monic,
  $f(0)\ne0$ and $\mathop{\mathrm{ord}}(f)=q^m-1$, and the number of primitive polynomials of
  degree $m$ over $\mathbb F_q$ is $\varphi(q^m-1)/m$.

* **9.6. Polynomial functions.** A polynomial in $\mathbb F_q[x_1,\ldots,x_n]$ is **reduced** if
  its degree in each variable is less than $q$. Every function $\mathbb F_q^n\to\mathbb F_q$ is
  the function $c\mapsto f(c)$ of exactly one reduced polynomial $f$. Two polynomials define the
  same function on $\mathbb F_q^n$ if and only if their difference lies in the ideal
  $(x_1^q-x_1,\ldots,x_n^q-x_n)$, and a reduced polynomial that vanishes on all of
  $\mathbb F_q^n$ is $0$.

* **9.7. Permutation polynomials.** A polynomial $f\in\mathbb F_q[x]$ is a **permutation
  polynomial** of $\mathbb F_q$ if $c\mapsto f(c)$ is a bijection of $\mathbb F_q$; compositions
  of permutation polynomials are permutation polynomials.
  (a) *Hermite's criterion.* $f$ is a permutation polynomial of $\mathbb F_q$ if and only if $f$
  has exactly one root in $\mathbb F_q$ and, for each integer $t$ with $1\le t\le q-2$ and
  $p\nmid t$, the remainder of $f^t$ on division by $x^q-x$ has degree at most $q-2$. In
  particular, if $d>1$ divides $q-1$ there is no permutation polynomial of $\mathbb F_q$ of
  degree $d$.
  (b) Every polynomial of degree $1$ is a permutation polynomial, and for $k\ge1$ the monomial
  $x^k$ is a permutation polynomial of $\mathbb F_q$ if and only if $\gcd(k,q-1)=1$.
  (c) For $k\ge1$ and $a\in\mathbb F_q^\times$, the Dickson polynomial $D_k(x,a)$ (item 17.6) is
  a permutation polynomial of $\mathbb F_q$ if and only if $\gcd(k,q^2-1)=1$.

* **9.8. Linearized polynomials.** Let $m\ge1$. A **$q$-polynomial** (linearized polynomial)
  over $\mathbb F_{q^m}$ is a polynomial $L(x)=\sum_{i=0}^na_ix^{q^i}$ with
  $a_i\in\mathbb F_{q^m}$. On every extension field $F$ of $\mathbb F_{q^m}$ the map
  $\beta\mapsto L(\beta)$ is $\mathbb F_q$-linear. If $L\ne0$, then in a splitting field the
  roots of $L$ form an $\mathbb F_q$-linear subspace, and all roots have the same multiplicity,
  which is $1$ if $a_0\ne0$ and otherwise a power of $q$. Conversely, for every
  $\mathbb F_q$-linear subspace $U$ of $\mathbb F_{q^m}$ the polynomial
  $\prod_{\beta\in U}(x-\beta)$ is a $q$-polynomial over $\mathbb F_{q^m}$. A $q$-polynomial
  $L$ over $\mathbb F_{q^m}$ is a permutation polynomial of $\mathbb F_{q^m}$ if and only if $0$
  is its only root in $\mathbb F_{q^m}$.

* **9.9. Trace and norm.** For $F=\mathbb F_{q^m}$ and $K=\mathbb F_q$ put
  $\mathop{\mathrm{Tr}}(\alpha)=\sum_{i=0}^{m-1}\alpha^{q^i}$ and
  $\mathop{\mathrm{N}}(\alpha)=\prod_{i=0}^{m-1}\alpha^{q^i}$; both take values in $K$. The trace
  is a $K$-linear map of $F$ onto $K$, with
  $\mathop{\mathrm{Tr}}(\alpha^q)=\mathop{\mathrm{Tr}}(\alpha)$ and $\mathop{\mathrm{Tr}}(a)=ma$
  for $a\in K$; its kernel consists exactly of the elements $\beta^q-\beta$ with $\beta\in F$
  and has $q^{m-1}$ elements. Every $K$-linear map
  $F\to K$ is $\alpha\mapsto\mathop{\mathrm{Tr}}(\beta\alpha)$ for exactly one $\beta\in F$. The
  norm is multiplicative, maps $F^\times$ onto $K^\times$, and satisfies
  $\mathop{\mathrm{N}}(a)=a^m$ for $a\in K$.

* **9.10. Chevalley–Warning theorem.** Let $f_1,\ldots,f_r\in\mathbb F_q[x_1,\ldots,x_n]$ be
  nonzero polynomials with $d=\deg f_1+\cdots+\deg f_r<n$, where $\deg$ is the total degree, and
  let $N$ be the number of common zeros of $f_1,\ldots,f_r$ in $\mathbb F_q^n$. Then $p\mid N$
  (Warning). If $f_1,\ldots,f_r$ all vanish at $0$, they have a common zero other than $0$
  (Chevalley). If $N\ge1$, then $N\ge q^{n-d}$ (Warning's second theorem). The bound $d<n$
  cannot be weakened to $d\le n$.

## 10. Factorization algorithms

This section collects the theorems behind the standard algorithms for factoring univariate
polynomials over finite fields, over $\mathbb Z$ and $\mathbb Q$, and over algebraic number
fields. Over $\mathbb F_q$ one first removes repeated factors, then separates the irreducible
factors by degree, and then splits products of factors of equal degree; over $\mathbb Z$ one
factors modulo a prime, lifts the factorization $p$-adically, and recovers the true factors
from the lifted ones. For $f=\sum a_ix^i\in\mathbb C[x]$ write
$\|f\|_2=(\sum|a_i|^2)^{1/2}$, $L(f)=\sum|a_i|$ and $H(f)=\max|a_i|$ (as in section 16); the Mahler
measure $M(f)$ is defined in item 16.3. Costs are counted in arithmetic operations in the
coefficient field, or, for integers, in operations on integers whose size is also bounded;
$O^\sim$ means $O$ up to factors that are powers of logarithms of the arguments.

* **10.1. Distinct-degree factorization.** Let $f\in\mathbb F_q[x]$ be monic and squarefree of
  degree $n\ge1$. Put $f_0=f$ and, for $i\ge1$,
  $$g_i=\gcd\bigl(x^{q^i}-x,\,f_{i-1}\bigr),\qquad f_i=f_{i-1}/g_i .$$
  Then $g_i$ is the product of all monic irreducible factors of $f$ of degree $i$, and $f_i=1$
  as soon as $i$ is at least the largest degree of an irreducible factor of $f$. In particular
  the number of distinct roots of $f$ in $\mathbb F_q$ is $\deg\gcd(x^q-x,f)$. Computing the
  powers $x^{q^i}$ modulo $f$ by repeated squaring, the sequence $(g_i)$ is obtained with
  $O(n^3\log(nq))$ operations in $\mathbb F_q$, and with fast arithmetic with
  $O^\sim(n^2\log q)$ operations.

* **10.2. Rabin's irreducibility test.** A polynomial $f\in\mathbb F_q[x]$ of degree $n\ge1$ is
  irreducible if and only if $f$ divides $x^{q^n}-x$ and $\gcd\bigl(x^{q^{n/r}}-x,f\bigr)=1$ for
  every prime divisor $r$ of $n$.

* **10.3. Berlekamp's algorithm.** Let $f\in\mathbb F_q[x]$ be monic of degree $n\ge1$, and let
  $R=\mathbb F_q[x]/(f)$.
  (a) If $h\in\mathbb F_q[x]$ satisfies $h^q\equiv h\pmod f$, then
  $f=\prod_{c\in\mathbb F_q}\gcd(f,h-c)$; this factorization is nontrivial when
  $1\le\deg h<n$.
  (b) Suppose $f=f_1\cdots f_r$ with distinct monic irreducible $f_i$. The **Berlekamp
  subalgebra** $B=\{h\in R:\ h^q=h\}$, the kernel of the $\mathbb F_q$-linear map
  $h\mapsto h^q-h$ on $R$, corresponds under the Chinese remainder isomorphism
  $R\cong\prod_i\mathbb F_q[x]/(f_i)$ to $\mathbb F_q\times\cdots\times\mathbb F_q$. Hence
  $\dim_{\mathbb F_q}B=r=n-\mathop{\mathrm{rank}}(Q-I)$, where $Q$ is the matrix of the Frobenius
  map $h\mapsto h^q$ of $R$ in the basis $1,x,\ldots,x^{n-1}$. In particular $f$ is irreducible
  if and only if $\mathop{\mathrm{rank}}(Q-I)=n-1$, and for any two distinct factors $f_i,f_j$ some
  element of a basis of $B$ is congruent to different constants modulo $f_i$ and $f_j$. Using
  (a) on a basis of $B$, $f$ is factored completely by a deterministic algorithm whose running
  time is polynomial in $n$ and $q$.

* **10.4. Equal-degree splitting (Cantor–Zassenhaus).** Let $q$ be odd, and let
  $f=f_1\cdots f_r\in\mathbb F_q[x]$ be a product of $r\ge2$ distinct monic irreducible
  polynomials, all of the same degree $d$. For $a\in\mathbb F_q[x]$ coprime to $f$ put
  $\varepsilon_i\equiv a^{(q^d-1)/2}\pmod{f_i}$; then $\varepsilon_i\in\{1,-1\}$ and
  $$\gcd\bigl(a^{(q^d-1)/2}-1,\ f\bigr)=\prod_{\varepsilon_i=1}f_i .$$
  As $a$ runs over the residue classes modulo $f$ coprime to $f$, the vector
  $(\varepsilon_1,\ldots,\varepsilon_r)$ takes each value in $\{\pm1\}^r$ equally often, so this
  gcd is a proper factor of $f$ for exactly a proportion $1-2^{1-r}\ge\frac12$ of them.
  Combining squarefree factorization, item 10.1 and this splitting step, a polynomial of degree
  $n$ over $\mathbb F_q$, $q$ odd, is factored completely by a probabilistic algorithm using an
  expected number of $O^\sim(n^2\log q)$ operations in $\mathbb F_q$, which is polynomial in
  $n$ and $\log q$; with the iterated Frobenius algorithm of von zur Gathen and Shoup for both
  stages the expected number is $O^\sim(n^2+n\log q)$.

* **10.5. Hensel lifting.** Let $R$ be a commutative ring, $m\in R$, and let
  $f,g,h,s,t\in R[x]$ satisfy
  $$f\equiv gh\pmod m,\qquad sg+th\equiv1\pmod m,$$
  with $h$ monic, $\deg f=\deg g+\deg h$, $\mathop{\mathrm{lc}}(f)$ not a zero divisor modulo $m$,
  $\deg s<\deg h$ and $\deg t<\deg g$. Then there are $g^*,h^*,s^*,t^*\in R[x]$ with
  $$f\equiv g^*h^*\pmod{m^2},\qquad s^*g^*+t^*h^*\equiv1\pmod{m^2},$$
  $g^*\equiv g$, $h^*\equiv h$, $s^*\equiv s$, $t^*\equiv t\pmod m$, $h^*$ monic,
  $\deg g^*=\deg g$ and $\deg h^*=\deg h$; they are given by explicit formulas (quadratic
  lifting). Over $\mathbb Z$, let $f,g,h\in\mathbb Z[x]$ and let $p$ be a prime with
  $f\equiv gh\pmod p$, $h$ monic, and $g,h$ coprime in $\mathbb F_p[x]$; neither $f$ nor $g$
  need be monic, and $p$ may divide $\mathop{\mathrm{lc}}(f)$. Then for every $k\ge1$ there
  are $g_k,h_k\in\mathbb Z[x]$ with $f\equiv g_kh_k\pmod{p^k}$, $g_k\equiv g$ and
  $h_k\equiv h\pmod p$, $h_k$ monic and $\deg h_k=\deg h$, and $g_k,h_k$ are unique modulo
  $p^k$ (Hensel's lemma).

* **10.6. Landau–Mignotte factor bound.** Let $f\in\mathbb Z[x]$ be nonzero, and let
  $g=\sum_{j=0}^mb_jx^j\in\mathbb Z[x]$ of degree $m$ divide $f$ in $\mathbb Z[x]$. Then for
  $0\le j\le m$
  $$|b_j|\le\binom mj M(g)
  \le\binom mj\left|\frac{\mathop{\mathrm{lc}}(g)}{\mathop{\mathrm{lc}}(f)}\right|\|f\|_2,$$
  so that $H(g)\le\binom m{\lfloor m/2\rfloor}\|f\|_2$ and
  $L(g)\le2^m\|f\|_2$. More generally, if $g_1\cdots g_k$ divides $f$ in $\mathbb Z[x]$ then
  $L(g_1)\cdots L(g_k)\le2^{\deg g_1+\cdots+\deg g_k}\|f\|_2$. A factor can have larger
  coefficients than $f$: the factor $\Phi_{105}$ of $x^{105}-1$ has the coefficient $-2$.

* **10.7. The Zassenhaus method and Swinnerton-Dyer polynomials.** Let $f\in\mathbb Z[x]$ be
  primitive and squarefree, and let $p$ be a prime not dividing
  $\mathop{\mathrm{lc}}(f)\,\mathrm{Disc}(f)$. The irreducible factors of $f$ in
  $\mathbb Z[x]$ are found by factoring $f$ modulo $p$ (items 10.1–10.4), lifting the factors to
  a modulus $p^l$ larger than twice $|\mathop{\mathrm{lc}}(f)|$ times the coefficient bound of
  item 10.6 (item 10.5), and testing, for subsets of the lifted factors, whether
  $\mathop{\mathrm{lc}}(f)$ times their product, reduced to coefficients of absolute value less
  than $p^l/2$, gives a factor of $f$ after removal of its content. The number of subsets
  tested can be exponential in $\deg f$: if $p_1,\ldots,p_k$ are the first $k$ primes, the
  **Swinnerton-Dyer polynomial**
  $$S_k=\prod_{\epsilon\in\{\pm1\}^k}
  \bigl(x+\epsilon_1\sqrt{p_1}+\cdots+\epsilon_k\sqrt{p_k}\bigr)$$
  lies in $\mathbb Z[x]$, is monic of degree $2^k$ and irreducible over $\mathbb Q$, and for
  every prime $p$ its image in $\mathbb F_p[x]$ is a product of irreducible factors of degree
  at most $2$, hence of at least $2^{k-1}$ factors.

* **10.8. Lattice reduction and the LLL algorithm.** Let $b_1,\ldots,b_n$ be a basis of a
  lattice $L\subset\mathbb R^n$, let $b_1^*,\ldots,b_n^*$ be its Gram–Schmidt orthogonalization
  and $\mu_{ij}=\langle b_i,b_j^*\rangle/\langle b_j^*,b_j^*\rangle$. The basis is
  **LLL-reduced** if $|\mu_{ij}|\le\frac12$ for $1\le j<i\le n$ and
  $\|b_i^*+\mu_{i,i-1}b_{i-1}^*\|^2\ge\frac34\|b_{i-1}^*\|^2$ for $1<i\le n$. Then
  $\|b_j\|^2\le2^{i-1}\|b_i^*\|^2$ for $j\le i$, and
  $$\|b_1\|\le2^{(n-1)/2}\|x\|\qquad\text{for every }x\in L\setminus\{0\}.$$
  From any basis of a lattice $L\subset\mathbb Z^n$ with $\|b_i\|\le A$ an LLL-reduced basis is
  computed with $O(n^4\log A)$ arithmetic operations on integers of binary length
  $O(n\log A)$ (Lenstra–Lenstra–Lovász).
  *Factoring over $\mathbb Q$ in polynomial time.* Every primitive $f\in\mathbb Z[x]$ of degree
  $n$ can be factored into irreducible polynomials in $\mathbb Z[x]$ by a deterministic
  algorithm using $O(n^6+n^5\log\|f\|_2)$ arithmetic operations on integers of binary length
  $O(n^3+n^2\log\|f\|_2)$; in particular the running time is polynomial in $n$ and
  $\log\|f\|_2$.

* **10.9. Kronecker's method.** Let $f\in\mathbb Z[x]$ have degree $n\ge1$, let
  $s=\lfloor n/2\rfloor$, and let $a_0,\ldots,a_s$ be distinct integers with $f(a_i)\ne0$. If $f$
  is reducible in $\mathbb Z[x]$ it has a divisor $g\in\mathbb Z[x]$ with $1\le\deg g\le s$, or a
  constant divisor other than $\pm1$, and every divisor $g$ of degree at most $s$ is the
  interpolation polynomial of values $g(a_i)$ that divide $f(a_i)$. These are finitely many
  candidates, so the complete factorization of $f$ in $\mathbb Z[x]$ is found in finitely many
  steps. The same reduction, applied one variable at a time, finds all divisors of a nonzero
  polynomial with integer coefficients in any number of variables.

* **10.10. Factoring over algebraic number fields (norm method).** Let $K$ be a field of
  characteristic $0$, let $\alpha$ be algebraic over $K$ with minimal polynomial $P$ of degree
  $n$ and conjugates $\alpha_1,\ldots,\alpha_n$, and write $f\in K(\alpha)[x]$ as
  $f=F(x,\alpha)$ with $F\in K[x,y]$ of degree less than $n$ in $y$. The **norm** of $f$ is
  $N(f)=\prod_{i=1}^nF(x,\alpha_i)\in K[x]$; it equals $\mathrm{Res}_y(P,F)$ (item 4.2).
  The norm is multiplicative. If $f$ is irreducible over $K(\alpha)$, then $N(f)$ is a power of
  an irreducible polynomial of $K[x]$. If $f$ is squarefree, then $N\bigl(f(x-s\alpha)\bigr)$ is
  squarefree for all but finitely many $s\in K$. If $N(f)$ is squarefree and
  $N(f)=G_1\cdots G_k$ is its factorization into irreducible polynomials in $K[x]$, then
  $f=\prod_{i=1}^k\gcd(f,G_i)$, the gcds taken in $K(\alpha)[x]$, is the factorization of $f$
  into irreducible polynomials over $K(\alpha)$, up to a constant factor. Thus factoring over
  $K(\alpha)$ reduces to factoring over $K$.

## 11. Galois theory of polynomial equations

For a field extension $E\supseteq F$, $\mathop{\mathrm{Gal}}(E/F)$ is the group of field
automorphisms of $E$ that fix $F$ pointwise. Separable polynomials are as in section 3. For
$f$ of degree $n\ge1$ with splitting field $E$ (item 11.1), the **Galois group** of $f$ over $F$
is $\mathop{\mathrm{Gal}}(f/F)=\mathop{\mathrm{Gal}}(E/F)$; when $f$ is separable it acts faithfully
on the set of roots of $f$ in $E$, and a numbering $\alpha_1,\ldots,\alpha_n$ of the roots
identifies it with a subgroup of the symmetric group $S_n$, determined up to conjugacy. $A_n$ is the
alternating group, $V_4$ the Klein four-group $\{\mathrm{id},(12)(34),(13)(24),(14)(23)\}$, $D_4$
the dihedral group of order $8$ and $C_m$ the cyclic group of order $m$.

* **11.1. Splitting fields.** Let $f\in F[x]$ have degree $n\ge1$. A **splitting field** of $f$
  over $F$ is an extension $E\supseteq F$ such that
  $f=\mathop{\mathrm{lc}}(f)(x-\alpha_1)\cdots(x-\alpha_n)$ in $E[x]$ and
  $E=F(\alpha_1,\ldots,\alpha_n)$. A splitting field exists. If $\sigma\colon F\to F'$ is a field
  isomorphism and $E$, $E'$ are splitting fields of $f$ over $F$ and of $\sigma(f)$ over $F'$,
  then $\sigma$ extends to an isomorphism $E\to E'$; in particular any two splitting fields of $f$
  over $F$ are isomorphic over $F$. The degree $[E:F]$ divides $n!$.

* **11.2. The Galois group of a polynomial.** Let $f\in F[x]$ be separable of degree $n$, with
  splitting field $E$ and $G=\mathop{\mathrm{Gal}}(E/F)$. Then $E/F$ is a Galois extension,
  $|G|=[E:F]$, and restriction to the roots is an injective homomorphism of $G$ into the
  symmetric group on the roots, so $|G|$ divides $n!$. Two roots lie in the same $G$-orbit if and
  only if they are roots of the same irreducible factor of $f$ in $F[x]$; in particular $f$ is
  irreducible over $F$ if and only if $G$ acts transitively on its roots, and then $n$ divides
  $|G|$. (**Fundamental theorem of Galois theory.**) The maps $H\mapsto E^H$ (the fixed field)
  and $K\mapsto\mathop{\mathrm{Gal}}(E/K)$ are mutually inverse, inclusion-reversing bijections
  between subgroups $H\le G$ and intermediate fields $F\subseteq K\subseteq E$, with
  $[E:E^H]=|H|$; an intermediate field $K$ is Galois over $F$ if and only if
  $\mathop{\mathrm{Gal}}(E/K)$ is normal in $G$, and then
  $\mathop{\mathrm{Gal}}(K/F)\cong G/\mathop{\mathrm{Gal}}(E/K)$.

* **11.3. The discriminant and the alternating group.** Let $\mathop{\mathrm{char}}F\ne2$ and let
  $f\in F[x]$ be separable of degree $n\ge2$ with roots $\alpha_1,\ldots,\alpha_n$ in a splitting
  field. Put $\delta=\prod_{i<j}(\alpha_i-\alpha_j)$. Every $\sigma\in\mathop{\mathrm{Gal}}(f/F)$
  satisfies $\sigma(\delta)=\mathop{\mathrm{sgn}}(\sigma)\,\delta$, and
  $\delta^2\in F$; the discriminant of $f$ (section 4) is
  $\mathop{\mathrm{lc}}(f)^{2n-2}\delta^2$. Hence $\mathop{\mathrm{Gal}}(f/F)\subseteq A_n$ if and
  only if $\delta\in F$, if and only if the discriminant of $f$ is a square in $F$, and the fixed
  field of $\mathop{\mathrm{Gal}}(f/F)\cap A_n$ is $F(\delta)$. The hypothesis on the
  characteristic cannot be dropped: over $\mathbb F_2$ the polynomial $x^2+x+1$ has discriminant
  $1$ and Galois group $S_2$.

* **11.4. Cubic equations.** Let $\mathop{\mathrm{char}}F\ne2,3$. The substitution
  $x\mapsto x-a/3$ turns $x^3+ax^2+bx+c$ into a polynomial $f=x^3+px+q$ with the same splitting
  field, and the discriminant of $f$ is $-4p^3-27q^2$. (**Cardano's formula.**) In an extension
  containing a primitive cube root of unity $\omega$, choose $u,v$ with $u^3+v^3=-q$ and
  $uv=-p/3$, that is, $u^3$ and $v^3$ are the roots of $t^2+qt-p^3/27$; then the roots of $f$ are
  $u+v$, $\omega u+\omega^2v$ and $\omega^2u+\omega v$. If $f$ is irreducible (equivalently, by
  item 3.1, if it has no root in $F$), then $\mathop{\mathrm{Gal}}(f/F)$ is
  $A_3\cong C_3$ when $-4p^3-27q^2$ is a square in $F$ and $S_3$ otherwise. For example, over
  $\mathbb Q$ the group of $x^3-3x+1$ (discriminant $81$) is $A_3$ and that of $x^3-x+1$
  (discriminant $-23$) is $S_3$.

* **11.5. Quartic equations and the resolvent cubic.** Let $\mathop{\mathrm{char}}F\ne2$ and let
  $f=x^4+ax^3+bx^2+cx+d\in F[x]$ have roots $\alpha_1,\ldots,\alpha_4$ in a splitting field. Its
  **resolvent cubic** is $R=(x-\theta_1)(x-\theta_2)(x-\theta_3)$ with
  $\theta_1=\alpha_1\alpha_2+\alpha_3\alpha_4$, $\theta_2=\alpha_1\alpha_3+\alpha_2\alpha_4$,
  $\theta_3=\alpha_1\alpha_4+\alpha_2\alpha_3$; explicitly
  $$R=x^3-bx^2+(ac-4d)x-(a^2d-4bd+c^2)\in F[x],$$
  and $R$ has the same discriminant as $f$.
  (a) (**Ferrari.**) If $a=0$, so $f=x^4+bx^2+cx+d$, then the numbers $\beta_j^2$ with
  $\beta_j=\alpha_1+\alpha_j$ ($j=2,3,4$) are the roots of $x^3+2bx^2+(b^2-4d)x-c^2$,
  $\beta_2\beta_3\beta_4=-c$, and $\alpha_1=\tfrac12(\beta_2+\beta_3+\beta_4)$, and similarly for
  the other roots; thus the roots of a quartic are obtained from those of a cubic by extracting
  square roots.
  (b) Let $\mathop{\mathrm{char}}F\ne2,3$, let $f$ be separable and irreducible over $F$, and
  let $\delta$ be as in item 11.3. Then
  $\mathop{\mathrm{Gal}}(f/F)$ is $S_4$ if $R$ is irreducible over $F$ and $\delta\notin F$;
  $A_4$ if $R$ is irreducible and $\delta\in F$; $V_4$ if $R$ splits into linear factors over
  $F$; $D_4$ if $R$ has exactly one root in $F$ and $f$ is irreducible over $F(\delta)$; and $C_4$
  if $R$ has exactly one root in $F$ and $f$ is reducible over $F(\delta)$. Over $\mathbb Q$, for
  example, $x^4+x+1$, $x^4+8x+12$, $x^4-10x^2+1$, $x^4-2$ and $x^4+x^3+x^2+x+1$ have Galois
  groups $S_4$, $A_4$, $V_4$, $D_4$ and $C_4$.

* **11.6. Cyclic extensions, Lagrange resolvents and Kummer theory.** Let $n\ge1$ and suppose
  that $F$ contains a primitive $n$-th root of unity $\zeta$ (so $\mathop{\mathrm{char}}F\nmid n$);
  let $\mu_n=\langle\zeta\rangle$.
  (a) For $a\in F^\times$ and a root $\alpha$ of $x^n-a$, the field $F(\alpha)$ is a splitting
  field of $x^n-a$, it is Galois over $F$ with cyclic Galois group of order $d$ dividing $n$, and
  $\alpha^d\in F$.
  (b) Conversely, if $E/F$ is Galois with cyclic group of order $n$, then $E=F(\alpha)$ for some
  $\alpha$ with $\alpha^n\in F$.
  (c) (**Lagrange resolvents.**) If $\sigma$ generates $\mathop{\mathrm{Gal}}(E/F)$, cyclic of
  order $n$, then for $y\in E$ and $\eta\in\mu_n$ the resolvent
  $(\eta,y)=\sum_{k=0}^{n-1}\eta^k\sigma^k(y)$ satisfies $\sigma((\eta,y))=\eta^{-1}(\eta,y)$, so
  $(\eta,y)^n\in F$, and $y=\frac1n\sum_{\eta\in\mu_n}(\eta,y)$.
  (d) (**Kummer correspondence.**) In a fixed algebraic closure, $B\mapsto F(B^{1/n})$ is an
  inclusion-preserving bijection from the subgroups $B$ with $F^{\times n}\subseteq B\subseteq
  F^\times$ onto the abelian extensions of $F$ whose Galois group has exponent dividing $n$; when
  $B/F^{\times n}$ is finite,
  $\mathop{\mathrm{Gal}}(F(B^{1/n})/F)\cong\mathop{\mathrm{Hom}}(B/F^{\times n},\mu_n)$, so
  $[F(B^{1/n}):F]=|B/F^{\times n}|$.

* **11.7. Solvability by radicals.** Let $\mathop{\mathrm{char}}F=0$. An extension $E\supseteq F$
  is **radical** if there is a tower $F=F_0\subseteq F_1\subseteq\cdots\subseteq F_r=E$ with
  $F_i=F_{i-1}(\beta_i)$ and $\beta_i^{n_i}\in F_{i-1}$ for some integers $n_i\ge1$. A nonzero
  $f\in F[x]$ is **solvable by radicals** over $F$ if a splitting field of $f$ is contained in a
  radical extension of $F$. A finite group $G$ is **solvable** if it has a chain of subgroups
  $G=G_0\supseteq G_1\supseteq\cdots\supseteq G_m=\{1\}$ with $G_i$ normal in $G_{i-1}$ and
  $G_{i-1}/G_i$ abelian. (**Galois.**) $f$ is solvable by radicals over $F$ if and only if
  $\mathop{\mathrm{Gal}}(f/F)$ is solvable. The groups $S_n$ with $n\le4$ are solvable, so every
  polynomial of degree at most $4$ is solvable by radicals over $F$; for $n\ge5$ the group $A_n$
  is simple and $S_n$ is not solvable.

* **11.8. The general polynomial and the theorem of Abel and Ruffini.** Let $t_1,\ldots,t_n$ be
  independent indeterminates over $F$ and $s_1,\ldots,s_n$ their elementary symmetric
  polynomials. Then $s_1,\ldots,s_n$ are algebraically independent over $F$, the extension
  $F(t_1,\ldots,t_n)/F(s_1,\ldots,s_n)$ is Galois with group $S_n$ acting by permuting the
  $t_i$, and the **general polynomial**
  $x^n-s_1x^{n-1}+\cdots+(-1)^ns_n=\prod_i(x-t_i)$ is irreducible over $F(s_1,\ldots,s_n)$ with
  Galois group $S_n$. Equivalently, if $a_1,\ldots,a_n$ are independent indeterminates, then
  $x^n+a_1x^{n-1}+\cdots+a_n$ has Galois group $S_n$ over $F(a_1,\ldots,a_n)$.
  (**Abel–Ruffini.**) If $\mathop{\mathrm{char}}F=0$ and $n\ge5$, the general polynomial of
  degree $n$ is not solvable by radicals over $F(a_1,\ldots,a_n)$. For specific polynomials: if
  $f\in\mathbb Q[x]$ is irreducible of prime degree $p$ and has exactly two nonreal roots in
  $\mathbb C$, then $\mathop{\mathrm{Gal}}(f/\mathbb Q)\cong S_p$. Thus $x^5-4x+2$, $x^5-6x+3$
  and $x^5-10x+5$ have Galois group $S_5$ over $\mathbb Q$ and are not solvable by radicals.

* **11.9. Finite fields and reduction modulo a prime.** (a) Let
  $\mathrm{Fr}(y)=y^q$ be the Frobenius automorphism, which generates the cyclic group
  $\mathop{\mathrm{Gal}}(\mathbb F_{q^m}/\mathbb F_q)$ of order $m$ (item 9.1). If
  $f\in\mathbb F_q[x]$ is separable with irreducible factors of degrees $d_1,\ldots,d_r$, then
  $\mathop{\mathrm{Gal}}(f/\mathbb F_q)$ is cyclic of order $\mathop{\mathrm{lcm}}(d_1,\ldots,d_r)$,
  generated by $\mathrm{Fr}$, and $\mathrm{Fr}$ permutes
  the roots of $f$ with cycle type $(d_1,\ldots,d_r)$.
  (b) (**Dedekind.**) Let $f\in\mathbb Z[x]$ be monic of degree $n$ and $p$ a prime such that the
  reduction $\bar f\in\mathbb F_p[x]$ is separable (equivalently, $p$ does not divide the
  discriminant of $f$). If $\bar f$ is a product of distinct irreducible factors of degrees
  $d_1,\ldots,d_r$, then $\mathop{\mathrm{Gal}}(f/\mathbb Q)$, as a group of permutations of the
  roots of $f$, contains an element of cycle type $(d_1,\ldots,d_r)$; more precisely, under a
  suitable bijection between the roots of $f$ and those of $\bar f$,
  $\mathop{\mathrm{Gal}}(\bar f/\mathbb F_p)$ is a subgroup of $\mathop{\mathrm{Gal}}(f/\mathbb Q)$.
  For example, $x^5-x-1$ is irreducible modulo $5$ and factors as
  $(x^2+x+1)(x^3+x^2+1)$ modulo $2$, so its Galois group over $\mathbb Q$ contains a $5$-cycle and
  a transposition and equals $S_5$.
  (c) (**Frobenius density theorem.**) Conversely, if $f$ is separable over $\mathbb Q$, then for
  each cycle type $\lambda$ the proportion of primes $p\le X$ for which $\bar f$ is separable with
  factorization pattern $\lambda$ tends, as $X\to\infty$, to the proportion of elements of
  $\mathop{\mathrm{Gal}}(f/\mathbb Q)$ of cycle type $\lambda$.

* **11.10. Cyclotomic extensions and regular polygons.** (a) Let $\mathop{\mathrm{char}}F\nmid n$
  and let $\zeta$ be a primitive $n$-th root of unity in $\overline F$. Then $F(\zeta)$ is the
  splitting field of $x^n-1$ over $F$, and $\sigma\mapsto k\bmod n$, where
  $\sigma(\zeta)=\zeta^k$, is an injective homomorphism
  $\mathop{\mathrm{Gal}}(F(\zeta)/F)\to(\mathbb Z/n\mathbb Z)^\times$. For $F=\mathbb Q$ it is an
  isomorphism and $[\mathbb Q(\zeta):\mathbb Q]=\varphi(n)$, which amounts to the irreducibility
  of the cyclotomic polynomial $\Phi_n$ over $\mathbb Q$ (section 8).
  (b) (**Gauss–Wantzel.**) For $n\ge3$ the regular $n$-gon can be constructed with ruler and
  compass if and only if $\varphi(n)$ is a power of $2$, if and only if
  $n=2^kp_1\cdots p_r$ with $k\ge0$ and distinct primes $p_i$ of the form $2^{2^m}+1$ (Fermat
  primes).

## 12. Polynomials in several variables: monomial orders and Gröbner bases

In this section $F$ is a field and $F[x]=F[x_1,\ldots,x_n]$. For $\alpha\in\mathbb N^n$ write
$x^\alpha=x_1^{\alpha_1}\cdots x_n^{\alpha_n}$ and $|\alpha|=\alpha_1+\cdots+\alpha_n$; a
**term** is $cx^\alpha$ with $c\in F\setminus\{0\}$. Once a monomial order is fixed, a nonzero
$f$ has a **leading monomial** $\mathop{\mathrm{lm}}(f)$ (the largest monomial occurring in
$f$), a leading coefficient $\mathop{\mathrm{lc}}(f)$ and a **leading term**
$\mathop{\mathrm{lt}}(f)=\mathop{\mathrm{lc}}(f)\mathop{\mathrm{lm}}(f)$. For an ideal $I$,
$\langle\mathop{\mathrm{lt}}(I)\rangle$ is the ideal generated by the leading terms of the
nonzero elements of $I$. A **monomial ideal** is an ideal generated by monomials.

* **12.1. Hilbert's basis theorem.** A commutative ring $R$ is **Noetherian** if every ideal of
  $R$ is finitely generated, equivalently if every ascending chain of ideals
  $I_1\subseteq I_2\subseteq\cdots$ is eventually constant. If $R$ is Noetherian, then so is
  $R[x]$. Consequently $R[x_1,\ldots,x_n]$ is Noetherian for Noetherian $R$; in particular
  every ideal of $F[x_1,\ldots,x_n]$ and of $\mathbb Z[x_1,\ldots,x_n]$ is finitely generated.

* **12.2. Monomial orders and Dickson's lemma.** A **monomial order** is a total order $<$ on
  $\mathbb N^n$ (equivalently, on the monomials $x^\alpha$) such that $\alpha<\beta$ implies
  $\alpha+\gamma<\beta+\gamma$ for all $\gamma$, and which is a well-order. A total order
  compatible with addition in this sense is a well-order if and only if $0\le\alpha$ for all
  $\alpha\in\mathbb N^n$. The standard examples, all with $x_1>x_2>\cdots>x_n$, are:
  **lex**, $\alpha>\beta$ if the leftmost nonzero entry of $\alpha-\beta$ is positive;
  **grlex**, $|\alpha|>|\beta|$, or $|\alpha|=|\beta|$ and $\alpha>_{\mathrm{lex}}\beta$;
  **grevlex**, $|\alpha|>|\beta|$, or $|\alpha|=|\beta|$ and the rightmost nonzero entry of
  $\alpha-\beta$ is negative. For $n=1$ all three order monomials by degree. For any monomial
  order, $\mathop{\mathrm{lm}}(fg)=\mathop{\mathrm{lm}}(f)\mathop{\mathrm{lm}}(g)$ for nonzero
  $f,g$. **Dickson's lemma:** every subset $A\subseteq\mathbb N^n$ has a finite subset $B$ such
  that every $\alpha\in A$ satisfies $\alpha\ge\beta$ componentwise for some $\beta\in B$.
  Equivalently, every monomial ideal $\langle x^\alpha:\alpha\in A\rangle$ is generated by the
  finitely many $x^\beta$, $\beta\in B$. A monomial lies in a monomial ideal if and only if it is
  divisible by one of the monomial generators, and a polynomial lies in a monomial ideal if and
  only if each of its terms does.

* **12.3. Division with remainder.** Fix a monomial order and nonzero
  $f_1,\ldots,f_s\in F[x]$, listed in this order. Every $f\in F[x]$ can be written
  $$f=q_1f_1+\cdots+q_sf_s+r,\qquad q_i,r\in F[x],$$
  where no term of $r$ is divisible by any $\mathop{\mathrm{lt}}(f_i)$, and
  $\mathop{\mathrm{lm}}(q_if_i)\le\mathop{\mathrm{lm}}(f)$ whenever $q_if_i\ne0$. The division
  algorithm computes such $q_i$ and $r$, but for $s\ge2$ the remainder $r$ depends on the order
  of the divisors. For lex with $x>y$ and $f=x^2y+xy^2+y^2$, division by $(xy-1,\,y^2-1)$ leaves
  $r=x+y+1$, and division by $(y^2-1,\,xy-1)$ leaves $r=2x+1$. Moreover $r=0$ implies
  $f\in\langle f_1,\ldots,f_s\rangle$ but not conversely: $f=xy^2-x$ leaves $r=y-x$ on division
  by $(xy-1,\,y^2-1)$, although $f=x(y^2-1)$.

* **12.4. Gröbner bases.** Fix a monomial order and an ideal $I\subseteq F[x]$. A finite set
  $G\subseteq I$ is a **Gröbner basis** of $I$ if
  $\langle\mathop{\mathrm{lt}}(g):g\in G\rangle=\langle\mathop{\mathrm{lt}}(I)\rangle$. Every
  ideal has a Gröbner basis, and every Gröbner basis of $I$ generates $I$. If $G$ is a Gröbner
  basis of $I$, then for every $f\in F[x]$ there is a unique $r$, the **normal form** of $f$,
  such that $f-r\in I$ and no term of $r$ is divisible by any $\mathop{\mathrm{lt}}(g)$,
  $g\in G$; it is the remainder of division by $G$ for every ordering of $G$. Consequently
  $f\in I$ if and only if the remainder of $f$ on division by $G$ is $0$ (ideal membership), and
  $I=F[x]$ if and only if $G$ contains a nonzero constant. The residue classes of the
  **standard monomials**, the monomials not in $\langle\mathop{\mathrm{lt}}(I)\rangle$, form a
  basis of the $F$-vector space $F[x]/I$ (Macaulay).

* **12.5. Buchberger's criterion and algorithm.** For nonzero $g,h$ let
  $x^\gamma=\mathop{\mathrm{lcm}}(\mathop{\mathrm{lm}}(g),\mathop{\mathrm{lm}}(h))$, and
  define the **S-polynomial**
  $$S(g,h)=\frac{x^\gamma}{\mathop{\mathrm{lt}}(g)}\,g
  -\frac{x^\gamma}{\mathop{\mathrm{lt}}(h)}\,h.$$
  A finite set $G=\{g_1,\ldots,g_t\}$ of nonzero polynomials is a Gröbner basis of the ideal
  $\langle G\rangle$ if and only if, for all $i<j$, the remainder of $S(g_i,g_j)$ on division by
  $G$ (listed in some fixed order) is $0$ (Buchberger's criterion). **Buchberger's algorithm**
  starts from a finite generating set $F_0$ of $I$ and repeatedly adjoins the nonzero remainders
  of S-polynomials of pairs; it terminates, because the ideals generated by the leading terms
  form an ascending chain, and it returns a Gröbner basis of $I$ containing $F_0$. Pairs with
  coprime leading monomials may be skipped: then $S(g,h)$ always reduces to $0$ modulo
  $\{g,h\}$ (Buchberger's first criterion). Example: for grlex with $x>y$, the ideal
  $\langle x^3-2xy,\;x^2y-2y^2+x\rangle$ has the Gröbner basis
  $\{x^2,\;xy,\;y^2-\tfrac12x\}$, although the two given generators are not one.

* **12.6. Reduced Gröbner bases.** A Gröbner basis $G$ of $I$ is **reduced** if
  $\mathop{\mathrm{lc}}(g)=1$ for every $g\in G$ and no monomial of $g$ lies in
  $\langle\mathop{\mathrm{lt}}(G\setminus\{g\})\rangle$. For a fixed monomial order every ideal
  $I\ne\{0\}$ has exactly one reduced Gröbner basis (the zero ideal has the empty basis). Hence
  two ideals are equal if and only if they have the same reduced Gröbner basis, and the reduced
  Gröbner basis of $F[x]$ is $\{1\}$. All minimal Gröbner bases of $I$ (those with monic
  elements whose leading monomials do not divide one another) have the same set of leading
  monomials, the minimal generators of $\langle\mathop{\mathrm{lt}}(I)\rangle$.

* **12.7. Elimination and extension.** For an ideal $I\subseteq F[x_1,\ldots,x_n]$ and
  $0\le l\le n$, the $l$-th **elimination ideal** is $I_l=I\cap F[x_{l+1},\ldots,x_n]$. If $G$ is
  a Gröbner basis of $I$ for lex with $x_1>\cdots>x_n$, then $G\cap F[x_{l+1},\ldots,x_n]$ is a
  Gröbner basis of $I_l$ for every $l$ (**elimination theorem**). **Extension theorem:** let
  $F$ be algebraically closed and $I=\langle f_1,\ldots,f_s\rangle$, and write
  $f_i=c_i(x_2,\ldots,x_n)\,x_1^{N_i}+(\text{terms of lower degree in }x_1)$ with $c_i\ne0$. If
  $(a_2,\ldots,a_n)\in F^{n-1}$ is a common zero of $I_1$ and not a common zero of
  $c_1,\ldots,c_s$, then there is $a_1\in F$ with $(a_1,a_2,\ldots,a_n)$ a common zero of $I$.
  The hypothesis on the $c_i$ cannot be omitted: for $I=\langle xy-1,\,xz-1\rangle\subseteq
  F[x,y,z]$ one has $I_1=\langle y-z\rangle$, and the partial solution $(y,z)=(0,0)$ does not
  extend.

* **12.8. Hilbert function and Hilbert polynomial.** Let $S=F[x_0,\ldots,x_n]$ and let
  $I\subseteq S$ be a homogeneous ideal. The **Hilbert function** of $I$ is
  $\mathrm{HF}_I(s)=\dim_F(S/I)_s$, the dimension of the degree-$s$ part of $S/I$. For every
  monomial order, $I$ and $\langle\mathop{\mathrm{lt}}(I)\rangle$ have the same Hilbert
  function; so $\mathrm{HF}_I(s)$ is the number of standard monomials of degree $s$. There is a
  polynomial $\mathrm{HP}_I\in\mathbb Q[s]$ of degree at most $n$, the **Hilbert polynomial**,
  with $\mathrm{HF}_I(s)=\mathrm{HP}_I(s)$ for all sufficiently large $s$ (Hilbert). If $F$ is
  algebraically closed and the projective zero set $V(I)\subseteq\mathbb P^n(F)$ is nonempty,
  then $\deg\mathrm{HP}_I=\dim V(I)$; and $V(I)=\varnothing$ if and only if $\mathrm{HP}_I=0$.
  For the twisted cubic, $I=\langle x_0x_2-x_1^2,\,x_0x_3-x_1x_2,\,x_1x_3-x_2^2\rangle$ has
  $\mathrm{HF}_I(s)=3s+1$ for all $s\ge0$.

* **12.9. Degree bounds.** For an ideal $I=\langle f_1,\ldots,f_s\rangle$ of
  $F[x_1,\ldots,x_n]$ with $\deg f_i\le d$, the degrees of the polynomials in a reduced Gröbner
  basis of $I$ are bounded by a function of $n$ and $d$ alone, and every $f\in I$ can be
  written $f=\sum q_if_i$ with $\deg q_i\le\deg f+B$ for a bound $B$ depending on $n$ and $d$
  alone (Hermann); both bounds are independent of $s$ and of the coefficients and doubly
  exponential in $n$. Doubly exponential growth does occur
  (Mayr–Meyer): there are families of ideals in $O(\nu)$ variables, generated in bounded degree
  $\delta+2$, whose Gröbner bases contain polynomials of degree $\delta^{2^{\nu-1}}$.

## 13. The Nullstellensatz, Bézout's theorem and the polynomial method

In this section $F$ is a field and $F[x]=F[x_1,\ldots,x_n]$. For an ideal $I\subseteq F[x]$ and
a field $L\supseteq F$, $V_L(I)=\{a\in L^n: f(a)=0\text{ for all }f\in I\}$, and
$V(I)=V_F(I)$. The **radical** of $I$ is $\sqrt I=\{f: f^m\in I\text{ for some }m\ge1\}$, and $I$
is **radical** if $I=\sqrt I$. An ideal $I$ is **zero-dimensional** if $F[x]/I$ is a
finite-dimensional $F$-vector space. Gröbner bases and standard monomials are as in section 12;
the Chevalley–Warning theorem on the number of common zeros over $\mathbb F_q$ is in section 9.

* **13.1. Weak Nullstellensatz.** An ideal $I\subseteq F[x]$ is proper if and only if it has a
  common zero in $\overline F^{\,n}$. Equivalently, $f_1,\ldots,f_s\in F[x]$ have no common zero
  in $\overline F^{\,n}$ if and only if $g_1f_1+\cdots+g_sf_s=1$ for some $g_i\in F[x]$, which a
  Gröbner basis computation decides (the reduced Gröbner basis is $\{1\}$). If $F$ is
  algebraically closed, the maximal ideals of $F[x]$ are exactly the ideals
  $\langle x_1-a_1,\ldots,x_n-a_n\rangle$, $a\in F^n$. Over a field that is not algebraically
  closed zeros in $F^n$ do not suffice: $\langle x^2+1\rangle\subsetneq\mathbb R[x]$ has no real
  zero.

* **13.2. Hilbert's Nullstellensatz.** Let $f,f_1,\ldots,f_s\in F[x]$. Then $f$ vanishes at every
  common zero of $f_1,\ldots,f_s$ in $\overline F^{\,n}$ if and only if
  $f^m\in\langle f_1,\ldots,f_s\rangle$ for some $m\ge1$. Thus, for $F$ algebraically closed,
  the ideal of all polynomials vanishing on $V(I)$ is $\sqrt I$, and $I\mapsto V(I)$ is an
  inclusion-reversing bijection from the radical ideals of $F[x]$ onto the affine varieties in
  $F^n$, with inverse $V\mapsto\{f: f|_V=0\}$.

* **13.3. Radical membership.** For any field $F$ and $f,f_1,\ldots,f_s\in F[x]$,
  $$f\in\sqrt{\langle f_1,\ldots,f_s\rangle}\iff
  1\in\langle f_1,\ldots,f_s,\,1-yf\rangle\subseteq F[x_1,\ldots,x_n,y]$$
  (the Rabinowitsch trick, which also derives item 13.2 from item 13.1). Hence radical membership is
  decided by a Gröbner basis computation in $n+1$ variables. For example
  $x+y\in\sqrt{\langle x^2,y^3\rangle}$ while $x-1\notin\sqrt{\langle x^2,y^3\rangle}$.

* **13.4. Finiteness theorem.** Let $I\subseteq F[x]$ be an ideal and fix a monomial order.
  The following are equivalent: (i) for each $i$ some power $x_i^{m_i}$ lies in
  $\langle\mathop{\mathrm{lt}}(I)\rangle$; (ii) there are only finitely many standard monomials;
  (iii) $I$ is zero-dimensional; (iv) for each $i$, $I$ contains a nonzero polynomial in $x_i$
  alone; (v) $V_{\overline F}(I)$ is finite. If they hold, then
  $\#V_{\overline F}(I)\le\dim_FF[x]/I$; and if $F$ is algebraically closed, equality holds if
  and only if $I$ is radical. For example $\langle x^2-y,\,y^2-1\rangle\subseteq\mathbb C[x,y]$ is
  radical with $4$ zeros and $\dim=4$, while $\langle x^2,y^2\rangle$ has $1$ zero and $\dim=4$.

* **13.5. Multiplicities of zeros.** Let $F$ be algebraically closed and $I\subseteq F[x]$
  zero-dimensional with $V(I)=\{p_1,\ldots,p_m\}$. Let $\mathcal O_{p}$ be the local ring of
  rational functions $g/h$ with $h(p)\ne0$, and define the **multiplicity**
  $m(p)=\dim_F\mathcal O_p/I\mathcal O_p\ge1$. Then
  $F[x]/I\cong\prod_{i=1}^m\mathcal O_{p_i}/I\mathcal O_{p_i}$, so
  $$\dim_FF[x]/I=\sum_{i=1}^m m(p_i),$$
  the number of zeros counted with multiplicity. For $h\in F[x]$ the multiplication map $m_h$ on
  $F[x]/I$ has characteristic polynomial $\det(u\,\mathrm{id}-m_h)=\prod_i(u-h(p_i))^{m(p_i)}$
  (Stickelberger); in particular the eigenvalues of $m_h$ are the values of $h$ on $V(I)$.

* **13.6. Bézout's theorem for plane curves.** Let $F$ be algebraically closed and let
  $f,g\in F[x,y,z]$ be homogeneous of degrees $m,n\ge1$ with no common factor of positive degree.
  Then $f$ and $g$ have finitely many common zeros in $\mathbb P^2(F)$, and
  $$\sum_{p}I_p(f,g)=mn,$$
  where the sum runs over the common zeros and $I_p(f,g)\ge1$ is the intersection multiplicity,
  the multiplicity of item 13.5 of the ideal generated by $f$ and $g$ in an affine chart containing
  $p$. In particular there are at most $mn$ common zeros, with equality when all intersections
  are transversal. Affine consequence: for any field $F$, nonzero $f,g\in F[x,y]$ without
  common factor of positive degree have at most $\deg f\cdot\deg g$ common zeros in
  $\overline F^{\,2}$. For example the circle $x^2+y^2=1$ and the ellipse $x^2+4y^2=4$ meet only
  in $(0,\pm1)$, each with multiplicity $2$.

* **13.7. Bézout's theorem for $n$ equations.** Let $F$ be algebraically closed and
  $f_1,\ldots,f_n\in F[x_1,\ldots,x_n]$ of total degrees $d_1,\ldots,d_n\ge1$, and suppose the
  leading forms (the homogeneous components of top degree) of $f_1,\ldots,f_n$ have no common
  zero in $F^n$ other than $0$ ("no solutions at infinity"). Then
  $\dim_FF[x]/\langle f_1,\ldots,f_n\rangle=d_1\cdots d_n$, so the system $f_1=\cdots=f_n=0$
  has exactly $d_1\cdots d_n$ solutions in $F^n$ counted with multiplicity, and at most
  $d_1\cdots d_n$ distinct ones. Without the hypothesis the count can drop: $xy-1$ and $xy+y-2$
  have a single common zero.

* **13.8. Schwartz–Zippel lemma.** Let $R$ be an integral domain, $S\subseteq R$ a finite set with
  $s$ elements, and $f\in R[x_1,\ldots,x_n]$ a nonzero polynomial of total degree at most $d$.
  Then $f$ has at most $d\,s^{n-1}$ zeros in $S^n$; so a uniformly random point of $S^n$ is a
  zero with probability at most $d/s$. In particular, if $s>d$ and $f$ vanishes on $S^n$, then
  $f=0$. The bound is attained by $f=\prod_{j=1}^d(x_1-a_j)$ with distinct $a_j\in S$, $d\le s$.
  It fails over rings with zero divisors: $3x\in(\mathbb Z/6)[x]$ has three zeros.

* **13.9. Combinatorial Nullstellensatz (Alon).** Let $f\in F[x_1,\ldots,x_n]$ and let
  $S_1,\ldots,S_n\subseteq F$ be finite and nonempty, with $g_i=\prod_{s\in S_i}(x_i-s)$.
  (i) If $f$ vanishes on $S_1\times\cdots\times S_n$, then $f=\sum_ih_ig_i$ with $h_i\in F[x]$
  and $\deg h_i\le\deg f-|S_i|$ (or $h_i=0$). (ii) If $\deg f=t_1+\cdots+t_n$ with
  $t_i\in\mathbb N$, the coefficient of $x_1^{t_1}\cdots x_n^{t_n}$ in $f$ is nonzero, and
  $|S_i|>t_i$ for all $i$, then $f(s)\ne0$ for some $s\in S_1\times\cdots\times S_n$.

## 14. Invariants of finite groups

In this section $K$ is a field, $G\subseteq GL_n(K)$ is a finite group, and
$K[x]=K[x_1,\ldots,x_n]$, where $x$ is the column of variables. A polynomial $f$ is **invariant**
if $f(Ax)=f(x)$ for all $A\in G$, and the invariants form the **ring of invariants** $K[x]^G$, a
graded subring containing $K$: the homogeneous components of an invariant are invariant. Its
**Hilbert series** is $H_G(t)=\sum_{d\ge0}\dim_K(K[x]^G)_d\,t^d$. An element $A\in G$ is a
**pseudoreflection** if $A\ne I$ and $A-I$ has rank $1$ (so $A$ fixes a hyperplane pointwise),
and $G$ is a **reflection group** if it is generated by pseudoreflections. The symmetric
polynomials, the invariants of $S_n$ permuting the variables, are treated in section 6.

* **14.1. Reynolds operator.** Suppose $|G|$ is invertible in $K$. The **Reynolds operator**
  $$R_G(f)(x)=\frac1{|G|}\sum_{A\in G}f(Ax)$$
  is a $K$-linear map from $K[x]$ onto $K[x]^G$ that preserves degrees, is the identity on
  $K[x]^G$, and is $K[x]^G$-linear: $R_G(hf)=h\,R_G(f)$ for invariant $h$. Hence $K[x]^G$ is
  spanned by the symmetrized monomials $R_G(x^\alpha)$. For every finite $G$, without hypothesis
  on $K$, each $x_i$ is a root of the monic polynomial $\prod_{A\in G}(t-(Ax)_i)$ with
  coefficients in $K[x]^G$; so $K[x]$ is integral over $K[x]^G$, and $K[x]^G$ contains $n$
  algebraically independent invariants.

* **14.2. Finite generation (Hilbert, Noether).** For every field $K$ and every finite
  $G\subseteq GL_n(K)$, the ring $K[x]^G$ is a finitely generated $K$-algebra, and $K[x]$ is a
  finitely generated module over $K[x]^G$. More generally, if a finite group acts by
  automorphisms on a finitely generated commutative $K$-algebra $A$, then $A^G$ is finitely
  generated and $A$ is a finite $A^G$-module.

* **14.3. Noether's degree bound.** If $K$ has characteristic $0$, then $K[x]^G$ is generated as
  a $K$-algebra by the $R_G(x^\alpha)$ with $|\alpha|\le|G|$; in particular it is generated by at
  most $\binom{n+|G|}{n}$ homogeneous invariants of degree at most $|G|$. The bound is attained:
  the cyclic group of order $m$ acting on $\mathbb C$ by a primitive $m$-th root of unity has
  invariant ring $\mathbb C[x^m]$. The same degree bound holds whenever $|G|$ is invertible in
  $K$ (Fleischmann, Fogarty).

* **14.4. Molien's formula.** If $K$ has characteristic $0$, then
  $$H_G(t)=\frac1{|G|}\sum_{A\in G}\frac1{\det(I-tA)}.$$
  Near $t=1$ one has
  $H_G(t)=\frac1{|G|}(1-t)^{-n}+\frac r{2|G|}(1-t)^{-n+1}+O\bigl((1-t)^{-n+2}\bigr)$, where $r$ is
  the number of pseudoreflections in $G$. Examples: for $S_3$ permuting three coordinates,
  $H_G(t)=1/((1-t)(1-t^2)(1-t^3))$; for the cyclic group of order $4$ generated by the rotation
  $(x,y)\mapsto(-y,x)$ of the plane, $H_G(t)=(1+t^4)/((1-t^2)(1-t^4))$.

* **14.5. Invariants separate orbits.** Let $K$ be algebraically closed and
  $K[x]^G=K[f_1,\ldots,f_m]$, and let $I_F\subseteq K[y_1,\ldots,y_m]$ be the ideal of
  polynomial relations among $f_1,\ldots,f_m$, so that $K[y]/I_F\cong K[x]^G$. Then the map
  $\Phi=(f_1,\ldots,f_m):K^n\to K^m$ maps $K^n$ onto the variety $V(I_F)$, and
  $\Phi(a)=\Phi(b)$ if and only if $b=Aa$ for some $A\in G$. Thus the orbit space $K^n/G$ is in
  bijection with $V(I_F)$.

* **14.6. Chevalley–Shephard–Todd theorem.** Suppose $|G|$ is invertible in $K$. Then $K[x]^G$ is
  a polynomial ring $K[f_1,\ldots,f_n]$ in $n$ algebraically independent homogeneous invariants if
  and only if $G$ is generated by pseudoreflections; and then $K[x]$ is a free
  $K[x]^G$-module. In that case the degrees $d_i=\deg f_i$ are determined by $G$ up to order,
  $$d_1d_2\cdots d_n=|G|,\qquad\sum_{i=1}^n(d_i-1)=\text{number of pseudoreflections in }G,$$
  and in characteristic $0$, $H_G(t)=\prod_i(1-t^{d_i})^{-1}$. Examples: $S_n$ permuting the
  coordinates has degrees $1,2,\ldots,n$ (the elementary symmetric polynomials), with
  $n!$ elements and $\binom n2$ transpositions; the dihedral group of order $8$ acting on the
  plane has degrees $2,4$ and four reflections. The group $\{\pm I\}\subseteq GL_2(\mathbb C)$
  contains no pseudoreflection, and its invariant ring $\mathbb C[x^2,xy,y^2]$ is not
  polynomial.

* **14.7. Cohen–Macaulay property and Hironaka decomposition.** Suppose $|G|$ is invertible in
  $K$ (Hochster–Eagon). Let $\theta_1,\ldots,\theta_n\in K[x]^G$ be homogeneous **primary
  invariants**, i.e. invariants over whose subalgebra $K[\theta]=K[\theta_1,\ldots,\theta_n]$
  the ring $K[x]^G$ is a finitely generated module; they exist and are algebraically
  independent. Then $K[x]^G$ is a free $K[\theta]$-module:
  $$K[x]^G=\bigoplus_{j=1}^sK[\theta]\,\eta_j$$
  for homogeneous **secondary invariants** $\eta_1=1,\eta_2,\ldots,\eta_s$. In characteristic
  $0$, with $d_i=\deg\theta_i$, one has $s=d_1\cdots d_n/|G|$ and
  $\sum_jt^{\deg\eta_j}=H_G(t)\prod_i(1-t^{d_i})$. For the cyclic group of order $4$ in 14.4,
  $\theta=(x^2+y^2,\,x^2y^2)$ and $\eta=(1,\,x^3y-xy^3)$.

* **14.8. Invariants of forms (Gordan, Hilbert).** Let $SL_n(\mathbb C)$ act on the forms of
  degree $d$ in $n$ variables by linear substitution, and hence on polynomials in their
  coefficients. The algebra of invariant polynomials in the coefficients is finitely generated
  (Hilbert; for binary forms, $n=2$, Gordan). For a binary form of degree $d$ the number of
  linearly independent invariants of degree $k$ is $p(k,d;dk/2)-p(k,d;dk/2-1)$, where
  $p(k,d;N)$ is the number of partitions of $N$ into at most $k$ parts each at most $d$ (and $0$
  when $dk$ is odd) (Cayley–Sylvester); this number is symmetric in $d$ and $k$ (Hermite
  reciprocity). The invariant algebra is $\mathbb C[\Delta]$ with $\Delta$ the discriminant (of
  degree $2$ in the coefficients) for $d=2$, $\mathbb C[\Delta]$ with $\Delta$ of degree $4$ for
  $d=3$, and $\mathbb C[i,j]$ with algebraically independent $i,j$ of degrees $2$ and $3$ for
  $d=4$.

## 15. Positive polynomials and sums of squares

Throughout this section $R$ is a real closed field (item 7.1) and $x=(x_1,\ldots,x_n)$. A
polynomial $f\in R[x]$ is **positive semidefinite** (psd) if $f(a)\ge0$ for all $a\in R^n$, and
a **sum of squares** (sos) if $f=\sum_{i=1}^kg_i^2$ with $g_i\in R[x]$; $\Sigma R[x]^2$ is the
set of sums of squares. A **form** is a homogeneous polynomial. For a finite set
$S=\{g_1,\ldots,g_s\}\subset R[x]$ put $K_S=\{a\in R^n:g_1(a)\ge0,\ldots,g_s(a)\ge0\}$, let the
**preordering** $T_S$ be the set of sums $\sum_{e\in\{0,1\}^s}\sigma_eg_1^{e_1}\cdots g_s^{e_s}$
with $\sigma_e\in\Sigma R[x]^2$, and let the **quadratic module** $M_S$ be the set of sums
$\sigma_0+\sigma_1g_1+\cdots+\sigma_sg_s$ with $\sigma_j\in\Sigma R[x]^2$. Every element of
$T_S\supseteq M_S$ is nonnegative on $K_S$. Statements 15.1 to 15.7 hold over every real
closed field; statements 15.8 to 15.10 are stated over $\mathbb R$ and use its archimedean
property.

* **15.1. One variable.** For $f\in R[x]$ in one variable the following are equivalent: (i)
  $f$ is psd; (ii) $f=0$, or $\mathop{\mathrm{lc}}(f)>0$ and every real root of $f$ has even
  multiplicity; (iii) $f=g^2+h^2$ for some $g,h\in R[x]$. In particular every sum of squares
  in $R[x]$, and in $R(x)$, is a sum of two squares.

* **15.2. Hilbert's theorem on psd forms (1888).** For $n\ge1$ and even $d\ge2$ let
  $P_{n,d}$ be the set of psd forms of degree $d$ in $n$ variables over $R$ and
  $\Sigma_{n,d}\subseteq P_{n,d}$ the subset of sums of squares; a form of degree $d$ that is a
  sum of squares of polynomials is a sum of squares of forms of degree $d/2$. Then
  $P_{n,d}=\Sigma_{n,d}$ if and only if $n\le2$, or $d=2$, or $(n,d)=(3,4)$. Over $\mathbb R$,
  every psd ternary quartic form is even a sum of three squares of quadratic forms. A
  polynomial $f$ of even degree at most $d$ in $n-1$ variables is psd, respectively a sum of
  squares, if and only if its homogenization $x_0^df(x_1/x_0,\ldots,x_{n-1}/x_0)$ is; so every
  psd polynomial in one variable, every psd quadratic polynomial and every psd polynomial of
  degree at most $4$ in two variables is a sum of squares of polynomials, and for every other
  number of variables and even degree there is a psd polynomial that is not a sum of squares.

* **15.3. Psd polynomials that are not sums of squares.** The **Motzkin polynomial**
  $$M(x,y)=1+x^4y^2+x^2y^4-3x^2y^2$$
  is psd on $R^2$ (by the inequality of arithmetic and geometric means applied to
  $1,x^4y^2,x^2y^4$), vanishes at $(\pm1,\pm1)$, and is not a sum of squares in $R[x,y]$; its
  homogenization $z^6+x^4y^2+x^2y^4-3x^2y^2z^2$ lies in $P_{3,6}\setminus\Sigma_{3,6}$. It is a
  sum of four squares of rational functions:
  $$M=\frac{x^2y^2(x^2+y^2+1)(x^2+y^2-2)^2+(x^2-y^2)^2}{(x^2+y^2)^2}.$$
  Further elements of $P_{n,d}\setminus\Sigma_{n,d}$ are **Robinson's form**
  $x^6+y^6+z^6-(x^4y^2+x^2y^4+x^4z^2+x^2z^4+y^4z^2+y^2z^4)+3x^2y^2z^2$ in $P_{3,6}$ and the
  **Choi–Lam form** $w^4+x^2y^2+y^2z^2+z^2x^2-4xyzw$ in $P_{4,4}$; multiplying them by even
  powers of one of their variables and regarding them as forms in more variables gives elements
  of $P_{n,d}\setminus\Sigma_{n,d}$ for all $n\ge3$, $d\ge6$ and all $n\ge4$, $d\ge4$.

* **15.4. Artin's theorem (Hilbert's 17th problem).** Every psd polynomial $f\in R[x]$ is a sum
  of squares of rational functions in $R(x)$. More generally, if $K\subseteq R$ is a subfield
  with the induced ordering and $f\in K[x]$ is psd on $R^n$, then $f=\sum_ic_ir_i^2$ with
  $c_i\in K$ positive and $r_i\in K(x)$; if $R=\mathbb R$ it suffices that $f$ be nonnegative
  on $K^n$. Every rational
  function $f\in\mathbb Q(x)$ that is nonnegative wherever it is defined on $\mathbb Q^n$ is a sum
  of squares in $\mathbb Q(x)$. The denominators cannot in general be omitted (items 15.2 and 15.3).

* **15.5. Pfister's theorem.** Every sum of squares in $R(x_1,\ldots,x_n)$ is a sum of $2^n$
  squares; hence every psd $f\in R[x_1,\ldots,x_n]$ is a sum of $2^n$ squares of rational
  functions. In every field of characteristic $\ne2$ the nonzero sums of $2^m$ squares form a
  multiplicative group. For a real field $F$ the polynomial $1+x_1^2+\cdots+x_n^2$ is not a sum
  of $n$ squares in $F(x_1,\ldots,x_n)$, so the least number $p$ such that every sum of squares
  in $R(x_1,\ldots,x_n)$ is a sum of $p$ squares satisfies $n+1\le p\le2^n$.

* **15.6. Positivstellensatz (Krivine 1964, Stengle 1974).** Let $S\subset R[x]$ be finite and
  $f\in R[x]$. Then: (i) $f>0$ on $K_S$ if and only if $pf=1+q$ for some $p,q\in T_S$; (ii)
  $f\ge0$ on $K_S$ if and only if $pf=f^{2m}+q$ for some integer $m\ge0$ and $p,q\in T_S$;
  (iii) $f=0$ on $K_S$ if and only if $-f^{2m}\in T_S$ for some integer $m\ge0$; (iv)
  $K_S=\varnothing$ if and only if $-1\in T_S$. In general form: for finite families
  $(f_j)$, $(g_k)$, $(h_l)$ in $R[x]$, the set
  $\{a\in R^n:f_j(a)\ge0,\ g_k(a)\ne0,\ h_l(a)=0\ \text{for all}\ j,k,l\}$ is empty if and only if
  $p+g^2+h=0$ for some $p$ in the preordering generated by the $f_j$, some $g$ in the
  multiplicative monoid generated by the $g_k$ and some $h$ in the ideal generated by the
  $h_l$. Part (ii) with $S=\varnothing$ gives Artin's theorem (item 15.4).

* **15.7. Artin–Lang theorem and real Nullstellensatz.** (**Artin–Lang homomorphism theorem.**)
  If $A$ is a finitely generated $R$-algebra and there is an $R$-algebra homomorphism from $A$
  to some real closed field containing $R$, then there is an $R$-algebra homomorphism
  $A\to R$; equivalently, a finite system of polynomial equations, inequalities and strict
  inequalities with coefficients in $R$ that has a solution in a real closed extension of $R$
  has a solution in $R^n$. An ideal $I$ of a commutative ring is **real** if
  $a_1^2+\cdots+a_k^2\in I$ implies $a_1,\ldots,a_k\in I$. For an ideal $I$ of $R[x]$ with real
  zero set $Z(I)\subseteq R^n$ and $\mathcal I(Z(I))$ the ideal of polynomials vanishing on
  $Z(I)$ (**real Nullstellensatz**, Krivine, Dubois, Risler):
  $$\mathcal I(Z(I))=\sqrt[r]I=\Bigl\{f:\ f^{2m}+q_1^2+\cdots+q_k^2\in I\ \text{for some}\
  m\ge0,\ q_1,\ldots,q_k\in R[x]\Bigr\},$$
  the **real radical** of $I$, which is the smallest real ideal containing $I$; in
  particular $I=\mathcal I(Z(I))$ if and only if $I$ is real.

* **15.8. Schmüdgen's theorem.** Let $S\subset\mathbb R[x]$ be finite with $K_S$ compact. If
  $f\in\mathbb R[x]$ satisfies $f>0$ on $K_S$, then $f\in T_S$. In fact $K_S$ is compact if and
  only if $T_S$ is **archimedean**, that is, for every $h\in\mathbb R[x]$ there is an integer
  $N$ with $N-h\in T_S$. If only $f\ge0$ on $K_S$, then $f+\varepsilon\in T_S$ for every real
  $\varepsilon>0$.

* **15.9. Putinar's theorem.** Let $S\subset\mathbb R[x]$ be finite and suppose the quadratic
  module $M_S$ is archimedean, that is, for every $h\in\mathbb R[x]$ there is an integer $N$ with
  $N-h\in M_S$; equivalently, $N-(x_1^2+\cdots+x_n^2)\in M_S$ for some integer $N$. If
  $f\in\mathbb R[x]$ satisfies $f>0$ on $K_S$, then $f\in M_S$, that is,
  $f=\sigma_0+\sigma_1g_1+\cdots+\sigma_sg_s$ with sums of squares $\sigma_j$. If $M_S$ is
  archimedean then $K_S$ is compact, but compactness of $K_S$ alone does not make $M_S$
  archimedean.

* **15.10. Pólya's theorem.** Let $n\ge1$ and let $f\in\mathbb R[x_1,\ldots,x_n]$ be a form of
  degree $d$ with $f>0$ on the simplex $\{a\in\mathbb R^n:a_i\ge0,\ a_1+\cdots+a_n=1\}$,
  equivalently on $\mathbb R_{\ge0}^n\setminus\{0\}$. Then for some integer $N\ge0$ every monomial
  of degree $d+N$ has a positive coefficient in $(x_1+\cdots+x_n)^Nf$.

## 16. Arithmetic of integer polynomials

This section treats polynomials with integer coefficients, or with rational coefficients and
integer values, as arithmetic objects: their values at integers and the primes dividing them,
and the size of their roots as measured by the Mahler measure. For $f=\sum_{i=0}^da_ix^i$
write $\|f\|_2=(\sum|a_i|^2)^{1/2}$, $L(f)=\sum|a_i|$ and $H(f)=\max|a_i|$. For $f\ne0$ of
degree $d$, the **reciprocal** of $f$ is $f^*(x)=x^df(1/x)$, and $f$ is **reciprocal** if
$f^*=f$. A polynomial is **cyclotomic** if it is a product of cyclotomic polynomials $\Phi_n$.

* **16.1. Integer-valued polynomials (Pólya).** A polynomial $f\in\mathbb Q[x]$ is
  **integer-valued** if $f(n)\in\mathbb Z$ for all $n\in\mathbb Z$. Each binomial polynomial
  $\binom xk=x(x-1)\cdots(x-k+1)/k!$ is integer-valued. For $f\in\mathbb Q[x]$ of degree
  $m\ge0$ the following are equivalent: (i) $f$ is integer-valued; (ii) $f(n)\in\mathbb Z$ for
  $m+1$ consecutive integers $n$; (iii) $f=\sum_{k=0}^mc_k\binom xk$ with
  $c_0,\ldots,c_m\in\mathbb Z$. The coefficients are $c_k=(\Delta^kf)(0)$, where
  $(\Delta f)(x)=f(x+1)-f(x)$, and the integer-valued polynomials form a free
  $\mathbb Z$-module with basis $\binom xk$, $k\in\mathbb N$. If $f$ is integer-valued of degree
  $m$, then $m!\,f\in\mathbb Z[x]$. A rational function in $\mathbb Q(x)$ that takes integer
  values at all integers is an integer-valued polynomial. For a nonzero integer-valued $f$, the
  greatest common divisor of the values $f(n)$, $n\in\mathbb Z$ (the **fixed divisor** of $f$)
  equals $\gcd(c_0,\ldots,c_m)$; if $f\in\mathbb Z[x]$ is primitive of degree $m$, its fixed
  divisor divides $m!$.

* **16.2. Prime divisors of values (Schur).** A prime $p$ is a **prime divisor** of an
  integer-valued polynomial $f$ if $p\mid f(n)$ for some $n\in\mathbb Z$ with $f(n)\ne0$. Every
  nonconstant integer-valued polynomial has infinitely many prime divisors. More generally, for
  nonconstant $f_1,\ldots,f_k\in\mathbb Z[x]$ there are infinitely many primes that are prime
  divisors of every $f_i$. If $f\in\mathbb Z[x]$ is nonzero and has a rational root, then all
  but finitely many primes are prime divisors of $f$; the converse fails, since every prime is a
  prime divisor of $(x^2-2)(x^2-3)(x^2-6)=x^6-11x^4+36x^2-36$.

* **16.3. Mahler measure.** For $f=a_d\prod_{j=1}^d(x-\alpha_j)\in\mathbb C[x]$ with
  $a_d\ne0$, the **Mahler measure** is
  $$M(f)=|a_d|\prod_{j=1}^d\max\{1,|\alpha_j|\}.$$
  By Jensen's formula
  $$\log M(f)=\int_0^1\log\bigl|f(e^{2\pi it})\bigr|\,dt .$$
  The measure is multiplicative, $M(fg)=M(f)M(g)$, $M(f^*)=M(f)$, and
  $M(f)\ge\max\{|a_d|,|f(0)|\}$. If $f\in\mathbb Z[x]$ is
  nonzero, then $M(f)\ge1$. For a nonzero algebraic number $\alpha$, $M(\alpha)$ is the Mahler
  measure of its minimal polynomial in $\mathbb Z[x]$ (primitive, unique up to sign).

* **16.4. Landau's inequality and coefficient bounds.** For $f=\sum_{j=0}^da_jx^j\in\mathbb C[x]$
  of degree $d\ge1$,
  $$|a_j|\le\binom djM(f)\quad(0\le j\le d),\qquad
  \frac{M(f)}{\sqrt{d+1}}\le H(f)\le\binom d{\lfloor d/2\rfloor}M(f),$$
  $$M(f)\le\|f\|_2\le L(f)\le2^dM(f),$$
  and $M(f)<\|f\|_2$ unless $f$ is a monomial (**Landau's inequality**). More precisely
  $M(f)^2+|a_0a_d|^2M(f)^{-2}\le\|f\|_2^2$, with equality for $f=x^d-1$.

* **16.5. Kronecker's theorem.** If $\alpha$ is a nonzero algebraic integer all of whose
  conjugates lie in the closed unit disc, then $\alpha$ is a root of unity. Equivalently, a
  monic $f\in\mathbb Z[x]$ with $f(0)\ne0$ and all roots of absolute value at most $1$ is
  cyclotomic. Hence a nonzero $f\in\mathbb Z[x]$ has $M(f)=1$ if and only if
  $f=\pm x^k g$ with $k\in\mathbb N$ and $g$ cyclotomic. If $\beta$ is an algebraic integer whose
  conjugates are all real and lie in $[-2,2]$, then $\beta=2\cos(r\pi)$ for some
  $r\in\mathbb Q$.

* **16.6. Lehmer's problem; Dobrowolski's bound.** For each $d\ge1$ there is $\mu_d>1$ such that
  $M(f)\ge\mu_d$ for every non-cyclotomic irreducible monic $f\in\mathbb Z[x]$ of degree $d$ with
  $f\ne x$. *Lehmer's problem* (open) asks whether there is an absolute constant $c>1$ with
  $M(f)\ge c$ for every $f\in\mathbb Z[x]$ with $M(f)>1$. The smallest value $M(f)>1$ known is
  that of Lehmer's polynomial
  $$x^{10}+x^9-x^7-x^6-x^5-x^4-x^3+x+1,$$
  which is irreducible and reciprocal, with $M=1.17628081\ldots$. Dobrowolski's theorem gives an
  unconditional bound: there is an absolute constant $c_0>0$ such that every algebraic number
  $\alpha$ of degree $d\ge3$ that is not a root of unity satisfies
  $$\log M(\alpha)\ge c_0\left(\frac{\log\log d}{\log d}\right)^3 .$$

* **16.7. Smyth's theorem.** Let $\theta_0=1.32471795\ldots$ be the real root of $x^3-x-1$. If
  $f\in\mathbb Z[x]$ is irreducible and not reciprocal, and $f(0)f(1)\ne0$, then
  $M(f)\ge\theta_0$. More generally $M(f)\ge\theta_0$ for every $f\in\mathbb Z[x]$ with
  $f(0)\ne0$ and $f^*\ne\pm f$. The bound is attained by $f=x^3-x-1$, so $\theta_0$ is the
  least Mahler measure of such polynomials. The hypothesis $f(1)\ne0$ in the first form
  excludes $f=x-1$, which has $f^*=-f$ and $M(f)=1$.

* **16.8. Mahler measure in several variables.** For nonzero
  $P\in\mathbb C[x_1,\ldots,x_k]$ the integral
  $$m(P)=\int_{[0,1]^k}\log\bigl|P(e^{2\pi it_1},\ldots,e^{2\pi it_k})\bigr|\,dt_1\cdots dt_k$$
  converges, and $M(P)=e^{m(P)}$ is multiplicative; for $k=1$ it is the measure of item 16.3,
  by Jensen's formula.

## 17. Composition and decomposition of polynomials

For $f,g\in R[x]$ the **composition** is $f\circ g=f(g(x))$. Composition is associative, $x$ is
a two-sided identity, and $f\mapsto f\circ g$ is a ring homomorphism $R[x]\to R[x]$. Over a field
$F$ the polynomials of degree $1$, called **linear**, form a group under composition; the inverse
of $ax+b$ is $(x-b)/a$. A decomposition $f=g\circ h$ is **nontrivial** if $\deg g\ge2$ and
$\deg h\ge2$, and $f\in F[x]$ with $\deg f\ge2$ is **indecomposable** over $F$ if it has no
nontrivial decomposition with $g,h\in F[x]$. The **Chebyshev polynomials** $T_n\in\mathbb Z[x]$ are
defined by $T_0=1$, $T_1=x$, $T_{n+1}=2xT_n-T_{n-1}$, and $U_{n-1}=T_n'/n$ for $n\ge1$. For
$a\in R$ the **Dickson polynomials** $D_n(x,a)\in R[x]$ are defined by $D_0(x,a)=2$,
$D_1(x,a)=x$, $D_n(x,a)=xD_{n-1}(x,a)-aD_{n-2}(x,a)$.

* **17.1. Degrees and normalized decompositions.** Let $D$ be an integral domain and
  $f,g\in D[x]$ with $g$ nonconstant and $f\ne0$. Then
  $\deg(f\circ g)=\deg f\cdot\deg g$ and
  $\mathop{\mathrm{lc}}(f\circ g)=\mathop{\mathrm{lc}}(f)\mathop{\mathrm{lc}}(g)^{\deg f}$.
  Composition cancels on the right: if $f\circ h=g\circ h$ with $h$ nonconstant, then $f=g$; it
  does not cancel on the left ($x^2\circ x=x^2\circ(-x)$). Over a field $F$, if $f=g\circ h$ and
  $\lambda$ is linear then also $f=(g\circ\lambda)\circ(\lambda^{-1}\circ h)$, and every
  decomposition $f=g\circ h$ with $\deg h\ge1$ can be normalized in this way, uniquely, so that
  $h$ is monic with $h(0)=0$. Every $f$ with $\deg f\ge2$ is a composition
  $f=g_1\circ\cdots\circ g_r$ of indecomposable polynomials (a **complete decomposition**), and
  for linear $\lambda$, $f$ is indecomposable if and only if $\lambda\circ f$ is, if and only if
  $f\circ\lambda$ is.

* **17.2. Lüroth's theorem and intermediate fields.** Let $t$ be an indeterminate over $F$.
  (a) If $u=P/Q\in F(t)\setminus F$ with $P,Q\in F[t]$ coprime, then $t$ is algebraic over $F(u)$
  and $[F(t):F(u)]=\max(\deg P,\deg Q)$; in particular $[F(t):F(g)]=\deg g$ for a nonconstant
  polynomial $g$.
  (b) (**Lüroth's theorem.**) Every field $K$ with $F\subsetneq K\subseteq F(t)$ is of the form
  $K=F(u)$ for some $u\in F(t)\setminus F$. If $K$ contains a nonconstant polynomial, $u$ can be
  chosen to be a polynomial.
  (c) Let $f\in F[t]$ be nonconstant. A polynomial lying in $F(f)$ has the form $g\circ f$ with
  $g\in F[x]$. The fields $K$ with $F(f)\subseteq K\subseteq F(t)$ are exactly the fields $F(h)$
  with $h\in F[t]$ and $f=g\circ h$ for some $g\in F[x]$, and $F(h)=F(h')$ for polynomials
  $h,h'$ if and only if $h'=\lambda\circ h$ with $\lambda$ linear. Hence decompositions of $f$ up
  to linear normalization correspond to intermediate fields of $F(t)/F(f)$, and $f$ is
  indecomposable over $F$ if and only if there is no field strictly between $F(f)$ and $F(t)$.

* **17.3. Ritt's first theorem.** Let $f\in F[x]$ with $\deg f\ge2$ and
  $\mathop{\mathrm{char}}F\nmid\deg f$ (no condition if $\mathop{\mathrm{char}}F=0$).
  (a) If $f=g_1\circ\cdots\circ g_r=h_1\circ\cdots\circ h_s$ with all $g_i$, $h_j$
  indecomposable over $F$, then $r=s$ and $(\deg h_1,\ldots,\deg h_r)$ is a permutation of
  $(\deg g_1,\ldots,\deg g_r)$. Moreover, the second decomposition can be reached from the first
  by finitely many steps, each of which either replaces two adjacent factors $(g_i,g_{i+1})$ by
  $(g_i\circ\lambda,\lambda^{-1}\circ g_{i+1})$ with $\lambda$ linear, or replaces two adjacent
  factors $(a,b)$ by $(c,d)$ with $a\circ b=c\circ d$, $\deg a=\deg d$, $\deg b=\deg c$ and
  $\gcd(\deg a,\deg b)=1$.
  (b) If $f$ is indecomposable over $F$, it is indecomposable over every extension field of $F$.
  (c) (**Engstrom.**) If $G,H\in F[x]$ and $F(G)\cap F(H)$ contains a nonconstant
  polynomial whose degree is not divisible by $\mathop{\mathrm{char}}F$, then
  $F(G)\cap F(H)=F(A)$ and $F(G,H)=F(B)$ for polynomials $A,B$ with
  $\deg A=\mathop{\mathrm{lcm}}(\deg G,\deg H)$ and $\deg B=\gcd(\deg G,\deg H)$.
  The hypothesis on the degree cannot be dropped. In characteristic $p$,
  $x^{p+1}\circ(x^p+x)\circ(x^p-x)=(x^{p^2}-x^{p^2-p+1}-x^p+x)\circ x^{p+1}$; for $p=2$ all
  five factors are indecomposable over $\mathbb F_2$, so complete decompositions of lengths $3$
  and $2$ coexist. Over $\mathbb F_2$, the polynomial $x^4+x^2+x$ is
  indecomposable but equals $(x^2+cx)^2+c^{-1}(x^2+cx)$ over $\mathbb F_8$, where $c^3+c+1=0$.

* **17.4. Ritt's second theorem.** Let $m>n>1$ be coprime integers, and let $G,A,H,B\in F[x]$ with
  $\deg G=\deg B=m$, $\deg A=\deg H=n$, and $G'\ne0\ne H'$ (automatic if
  $\mathop{\mathrm{char}}F=0$). Then $G\circ A=H\circ B$ if and only if there are linear
  $\ell_1,\ell_2,\mu,\nu\in F[x]$ such that
  $$G=\ell_1\circ G_0\circ\mu,\quad A=\mu^{-1}\circ A_0\circ\ell_2,\quad
    H=\ell_1\circ H_0\circ\nu,\quad B=\nu^{-1}\circ B_0\circ\ell_2,$$
  where either
  (i) $G_0=x^rP(x)^n$, $A_0=x^n$, $H_0=x^n$, $B_0=x^rP(x^n)$ for some $P\in F[x]$ with
  $r=m-n\deg P\ge0$, or
  (ii) $G_0=D_m(x,a^n)$, $A_0=D_n(x,a)$, $H_0=D_n(x,a^m)$, $B_0=D_m(x,a)$ for some $a\in F$.
  The two families are solutions because $x^n\circ x^rP(x^n)=x^rP(x)^n\circ x^n$ and
  $D_m(x,a^n)\circ D_n(x,a)=D_{mn}(x,a)=D_n(x,a^m)\circ D_m(x,a)$ (item 17.6). The hypothesis
  $G'H'\ne0$ cannot be dropped: in characteristic $p\ge5$,
  $x^p\circ(x^{p-1}+x)=(x^{p-1}+x)\circ x^p$, and neither normal form applies, since
  $x^{p-1}+x$ has $p-2\ge3$ distinct critical values while a linear transform of $x^{p-1}$ has
  one critical point and a Dickson polynomial has at most two critical values.

* **17.5. Chebyshev polynomials.** For $n\ge1$, $T_n$ has degree $n$ and leading coefficient
  $2^{n-1}$, and $T_n(-x)=(-1)^nT_n(x)$ for all $n\ge0$.
  (a) $T_n(\cos\theta)=\cos n\theta$, and in the Laurent polynomial ring
  $\mathbb Q[z,z^{-1}]$, $T_n\bigl(\tfrac12(z+z^{-1})\bigr)=\tfrac12(z^n+z^{-n})$.
  (b) $T_n=\sum_{j=0}^{\lfloor n/2\rfloor}\binom n{2j}x^{n-2j}(x^2-1)^j$.
  (c) $T_m\circ T_n=T_{mn}$ for all $m,n\ge0$; in particular any two Chebyshev polynomials
  commute.
  (d) $U_{n-1}\in\mathbb Z[x]$, $U_{n-1}(\cos\theta)=\sin n\theta/\sin\theta$, and
  $T_n^2-(x^2-1)U_{n-1}^2=1$; hence if $(x_1,y_1)$ is a positive integer solution of
  $x^2-dy^2=1$, so is $(T_n(x_1),y_1U_{n-1}(x_1))$ for every $n\ge1$.
  (e) For an odd prime $p$, $T_p\equiv x^p\pmod p$ coefficientwise.

* **17.6. Dickson polynomials.** Let $a\in R$ and $n\ge1$.
  (a) $D_n(x,a)=\sum_{i=0}^{\lfloor n/2\rfloor}\frac{n}{n-i}\binom{n-i}{i}(-a)^ix^{n-2i}$, where
  the coefficients $\frac n{n-i}\binom{n-i}i$ are integers; $D_n(x,0)=x^n$ and
  $D_n(2x,1)=2T_n(x)$.
  (b) In $R[y,y^{-1}]$, $D_n(y+ay^{-1},a)=y^n+a^ny^{-n}$.
  (c) $D_{mn}(x,a)=D_m(D_n(x,a),a^n)$ for all $m,n\ge1$; in particular $D_m(x,a)$ and
  $D_n(x,a)$ commute when $a\in\{0,1\}$.
  (d) The permutation polynomials of $\mathbb F_q$ among the $D_n(x,a)$, $a\ne0$, are described
  in item 9.7(c).

* **17.7. Commuting polynomials.** Two polynomials **commute** if $f\circ g=g\circ f$; for linear
  $\lambda$ the pair $(\lambda^{-1}\circ f\circ\lambda,\lambda^{-1}\circ g\circ\lambda)$ is
  **conjugate** to $(f,g)$ and commutes if $(f,g)$ does.
  Let $K$ be a field of characteristic $0$.
  (a) Let $n\ge2$ and $k\ge1$. The polynomials of degree $k$ in $K[x]$ that commute with
  $x^n$ are $\varepsilon x^k$ with $\varepsilon^{n-1}=1$; those that commute with $T_n$ are $T_k$
  if $n$ is even and $\pm T_k$ if $n$ is odd.
  (b) If $(p_j)_{j\ge1}$ are pairwise commuting polynomials in $K[x]$ with
  $\deg p_j=j$, then for some linear $\lambda$ either $p_j=\lambda^{-1}\circ x^j\circ\lambda$ for
  all $j$ or $p_j=\lambda^{-1}\circ T_j\circ\lambda$ for all $j$.
  (c) (**Ritt.**) Let $K$ be algebraically closed and let $f,g\in K[x]$ commute, with
  $\deg f=m\ge2$ and $\deg g=n\ge2$. Then
  $(f,g)$ is conjugate to one of: $(x^m,\varepsilon x^n)$ with $\varepsilon^{m-1}=1$;
  $(\sigma T_m,\tau T_n)$ with $\sigma,\tau\in\{1,-1\}$ and $\sigma^{n-1}=\tau^{m-1}$;
  $(\varepsilon_1R^{\circ k},\varepsilon_2R^{\circ l})$ where $R=xP(x^q)$ for some
  $P\in K[x]$ and $q\ge1$, $R^{\circ k}$ is the $k$-fold iterate of $R$, and
  $\varepsilon_1^q=\varepsilon_2^q=1$. Conversely, all pairs of these three kinds commute. For
  commuting $f,g$ over a field of characteristic $0$ that is not algebraically closed the
  conjugation is in general only over the algebraic closure: $x^2+1$ commutes with itself, but
  every pair in the list has a rational fixed point, so it is not conjugate over $\mathbb Q$.

* **17.8. Indecomposability and the separated difference (Fried).** Let $f\in F[x]$ have degree
  $n\ge2$, and let $\mathop{\mathrm{char}}F=0$ or $\mathop{\mathrm{char}}F>n$. The following
  are equivalent:
  (i) $(f(x)-f(y))/(x-y)$ is irreducible in $\overline F[x,y]$;
  (ii) $(f(x)-f(y))/(x-y)$ is irreducible in $F(\zeta_n)[x,y]$, where $\zeta_n$ is a primitive
  $n$-th root of unity;
  (iii) $f$ is indecomposable over $F$, and if $n$ is an odd prime then $f$ is not of the form
  $\alpha D_n(x+b,a)+c$ with $\alpha,a,b,c\in F$, $\alpha\ne0$, and $a=0$ when $n=3$.
  For instance $(x^3-y^3)/(x-y)$ and $(D_5(x,1)-D_5(y,1))/(x-y)$ factor over $\mathbb Q(\zeta_3)$
  and $\mathbb Q(\sqrt5)$ respectively, whereas $(D_3(x,1)-D_3(y,1))/(x-y)=x^2+xy+y^2-3$ is
  absolutely irreducible.

* **17.9. Computing decompositions.** Let $R$ be a commutative ring, $f\in R[x]$ monic of degree
  $n$, and $r$ a divisor of $n$ that is a unit in $R$ (over a field: $\mathop{\mathrm{char}}F\nmid
  r$); put $s=n/r$. There is at most one decomposition $f=g\circ h$ with $g,h$ monic,
  $\deg g=r$ and $h(0)=0$. If it exists, the reversal $h^*=x^sh(x^{-1})$ is the unique
  polynomial of degree less than $s$ with $h^*(0)=1$ and $(h^*)^r\equiv x^nf(x^{-1})\pmod{x^s}$,
  and $g$ is read off from the $h$-adic expansion $f=\sum_ig_ih^i$, which must have constant
  coefficients $g_i$. This yields an algorithm (Kozen–Landau, von zur Gathen) that finds the
  decomposition with $\deg g=r$ or proves that none exists using $O(\mathsf M(n)\log r)$
  operations in $R$, where $\mathsf M(n)$ bounds the cost of multiplying polynomials of degree
  less than $n$; in particular, over a field with $\mathop{\mathrm{char}}F\nmid n$ a complete
  decomposition can be computed in time polynomial in $n$.

## Reference guide

The [bibliography](POLY-bib.md) lists the main texts and monographs. Locators use the printed
pagination of the copies in `References/`. Pólya–Szegő is volume II of *Problems and Theorems
in Analysis*, cited from the 1998 Classics in Mathematics reprint. Cox–Little–O'Shea IVA is
*Ideals, Varieties, and Algorithms* (4th ed., 2015), and Cox–Little–O'Shea UAG is *Using
Algebraic Geometry* (2nd ed., 2005). Mignotte (1992) is *Mathematics for Computer Algebra*, and
Mignotte–Ştefănescu is *Polynomials: An Algorithmic Approach*. Mora I–IV are the four volumes of
*Solving Polynomial Equation Systems*. Borwein (2002) is *Computational Excursions in Analysis
and Number Theory*. Bourbaki is *Algebra II*, Chapters 4–7, cited by chapter, section and page.
The local copies of Barbeau, Milovanović–Mitrinović–Rassias, Rahman–Schmeisser and Tignol are in
DjVu format, and the copy of Lenstra's thesis is a scan without a text layer; these are not cited
with locators. Where sources differ in a convention, such as the sign of a resultant or of a
discriminant, the guide to the section records the difference.

### 1. Polynomial rings, evaluation and interpolation

Item 1.1 is Lang, §II.3, pp. 97–100 (polynomial algebra, the evaluation homomorphism on p. 98,
the reduction map and the extension of φ: A → B with X ↦ x on pp. 99–100), together with
Bourbaki, Ch. IV, §1, p. A.IV.4 (substitution) and Proposition 2 with Corollary 1, p. A.IV.5
(the kernel of evaluation at a is generated by the Xᵢ − aᵢ). See also Cox–Little–O'Shea (IVA),
§1.1, Proposition 5, p. 3.

Item 1.2 is Lang, §II.3, p. 100 (degree of a product when the leading coefficient is not a zero
divisor; R[X] entire when R is), together with Bourbaki, Ch. IV, §1, Proposition 7, Proposition 8
and Corollaries 1–2 (units of A[X] over an integral domain), and Proposition 9 (a polynomial is
nilpotent iff its coefficients are), p. A.IV.9. Bourbaki, Ch. V, §15, Proposition 1,
p. A.V.118, gives the special case that 1 − xT is invertible in A[T] iff x is nilpotent. The
general units criterion (a₀ a unit and a₁, a₂, … nilpotent) and the example (1+2x)² = 1 in
(ℤ/4ℤ)[x] were not located in the local references; the example was checked by computation.

Item 1.3 is Bourbaki, Ch. IV, §1, Proposition 3 and its Corollary, p. A.IV.5 (homogeneous
components; characterization by f(tX) = tᵈf(X)), the Remark on p. A.IV.10 (over an integral
domain a divisor of a homogeneous polynomial is homogeneous), and Proposition 6 (Euler's
identity), p. A.IV.8, together with Lang, §II.3, p. 103 (homogeneous components).

Item 1.4 is Bourbaki, Ch. IV, §1, no. 8, pp. A.IV.6–7 (derivations of A[X], partial derivatives,
and the chain rule (8) on p. A.IV.7), together with Lang, §IV.1, p. 178 (the derivative of a
polynomial, product rule and chain rule), and von zur Gathen–Gerhard, Lemma 9.19, p. 266
(linearity, Leibniz rule, chain rule).

Item 1.5 is Bourbaki, Ch. IV, §1, no. 8, formulas (9)–(12), p. A.IV.7 (the operators Δ^ν of
Hasse type), and formula (13), Proposition 5 (ν! Δ^ν = D^ν) and the Taylor formulas (15)–(17),
p. A.IV.8. The Taylor expansion over an arbitrary ring is also von zur Gathen–Gerhard,
pp. 113–114 (Taylor expansion and Hermite interpolation). The D^(k) of the synopsis are
Bourbaki's Δ^k. The characteristic-p example D^(p)xᵖ = 1 was checked by computation.

Item 1.6 is Lang, §IV.1, Theorem 1.4 (X − a divides f iff f(a) = 0; at most n roots over an
integral domain), p. 175, and Corollaries 1.5–1.7, p. 176, together with Bourbaki, Ch. IV, §2,
Theorem 1 (the sum of the orders of the roots is at most deg f over an integral domain) and its
Corollary, p. A.IV.16, and Cox–Little–O'Shea (IVA), §1.5, Corollary 3, p. 40. The example
of x² − 1 in ℤ/8ℤ was not located in the local references; it was checked by computation.

Item 1.7 is Lang, §IV.1, Corollary 1.8, p. 177 (infinite integral domain; reduced polynomials
over a finite field), together with Bourbaki, Ch. IV, §2, Corollaries 1 and 2, p. A.IV.18
(polynomial functions on infinite sets, and the counterexample over a finite ring), Cox–Little–
O'Shea (IVA), §1.1, Proposition 5, p. 3, and Corollary 6, p. 4. The example x^q − x is
Lidl–Niederreiter, discussion of functions 𝔽_q → 𝔽_q, p. 348; the finite-field case is item 9.6.

Item 1.8 is Lidl–Niederreiter, Theorem 1.71 (Lagrange's interpolation formula), p. 28, together
with Bourbaki, Ch. IV, §2, Proposition 6 (Lagrange), p. A.IV.16, Prasolov, §4.1.1, p. 133
(Lagrange, with the form ω(x)/((x−aᵢ)ω′(aᵢ))), and von zur Gathen–Gerhard, formula (3),
p. 102. The Vandermonde determinant is Basu–Pollack–Roy, Lemma 4.11, p. 104. Newton's form with
general divided differences is von zur Gathen–Gerhard, Exercise 5.11, p. 134; Prasolov, p. 135,
gives Newton's formula only for equally spaced nodes.

Item 1.9 is von zur Gathen–Gerhard, Theorem 5.2 (Chinese Remainder Theorem in F[x]), p. 105,
with notation on p. 104, pp. 113–114 (Hermite interpolation), and §5.11 and Lemma 5.29
(partial fraction decomposition), pp. 128–129, together with Lang, §II.2, Theorem 2.1 (Chinese
remainder theorem for ideals), p. 94, and Prasolov, §4.1.2, p. 136 (Hermite interpolation).

### 2. Division, greatest common divisors and the Euclidean algorithm

Item 2.1 is Lang, §IV.1, Theorem 1.1 (Euclidean algorithm for a divisor whose leading
coefficient is a unit), p. 173, and Theorem 1.4, p. 175, together with Bourbaki, Ch. IV, §1,
Corollary of Proposition 10 (Euclidean division; A[X]/(g) free with basis 1, X, …, X^(d−1) for
g monic), p. A.IV.11, and Ch. IV, §2, Proposition 1 (the remainder on division by X − a is
f(a)), p. A.IV.14. See also Cox–Little–O'Shea (IVA), §1.5, Proposition 2, p. 38.

Item 2.2 is Bourbaki, Ch. IV, §1, Proposition 10 (a₀^μ g = uf + v), p. A.IV.10, together with
Mishra, Theorem 5.2.1 (pseudodivision, uniqueness when the leading coefficient is not a zero
divisor), p. 168, Winkler, Theorem 2.2.2, p. 40, and Mignotte (1992), Theorem 3.1 bis, p. 92.

Item 2.3 is Lang, §IV.1, Theorem 1.2 (k[X] is principal), p. 174, and §IV.2, Remark 1 (k[X₁, …,
Xₙ] is not principal for n ≥ 2), p. 183, together with von zur Gathen–Gerhard, Theorem 4.1
(a mod f is a unit iff gcd(a, f) = 1; F[x]/(f) is a field iff f is irreducible), p. 73, and
Lemma 4.5, p. 74, and Cox–Little–O'Shea (IVA), §1.5, Corollary 4, p. 41.

Item 2.4 is Bourbaki, Ch. IV, §1, Propositions 11 and 12, Definition 1 and Corollary 1 (the gcd
does not change under field extension), p. A.IV.12, and Corollaries 2–7, p. A.IV.13 (Bézout,
Gauss's lemma f | gh, coprime iff no common root in an extension), together with
von zur Gathen–Gerhard, Definition 3.3 (gcd and lcm), p. 46, Prasolov, Theorem 2.1.1 (Bézout and
invariance under extension), p. 47, Cox–Little–O'Shea (IVA), §1.5, Proposition 6, p. 41, and
Basu–Pollack–Roy, Proposition 1.5 and Corollary 1.6 (lcm and its degree), p. 16.

Item 2.5 is von zur Gathen–Gerhard, Lemma 3.10, p. 52 (the degrees of the cofactors sℓ, tℓ
computed by the extended Euclidean algorithm, which give existence with the stated bounds),
Lemma 6.13, p. 153 (a nontrivial common factor iff sf + tg = 0 with small (s, t) ≠ (0, 0)), and
Theorem 6.14, p. 153, with Corollary 6.15, p. 155 (for coprime f, g the map (s, t) ↦ sf + tg is
an isomorphism, so the cofactors are unique); uniqueness for general f, g follows by applying
this to f/d and g/d. The exclusion of associates is needed because for g = cf the bounds force
s = t = 0, so no such cofactors exist.

Item 2.6 is von zur Gathen–Gerhard, Algorithm 3.6, p. 48, Lemma 3.8 (the invariants
sᵢf + tᵢg = rᵢ, gcd(rᵢ, rᵢ₊₁) = gcd(f, g) and sᵢtᵢ₊₁ − tᵢsᵢ₊₁ = (−1)ⁱ), p. 49, Corollary 3.9
and the bound ℓ ≤ deg g + 1, p. 51, Lemma 3.10 (deg sᵢ and deg tᵢ), p. 52, and Theorem 3.11
(at most m + 1 inversions and O(nm) further operations in F), p. 52, together with Prasolov,
§2.1.1, p. 47 (Euclid's algorithm). Lemma 3.15, p. 58, of von zur Gathen–Gerhard gives the
same invariants for the monic normalization of the remainders. The degree formulas and the
determinant identity were checked by computation on 300 random pairs.

### 3. Unique factorization, content and multiple roots

Item 3.1 is Lang, §IV.1, Corollary 1.3 (k[X] is factorial), p. 175, together with Bourbaki,
Ch. IV, §1, Definition 2 (irreducible polynomial), p. A.IV.13, and Proposition 13 (unique
factorization), pp. A.IV.13–14, and Prasolov, Theorem 2.1.2 and its Lemma, p. 48. The criterion
for degrees 2 and 3 is Lidl–Niederreiter, Theorem 1.69, p. 28 (stated there for an arbitrary
field; its proof uses only that a factor of degree 1 gives a root).

Item 3.2 is Lang, §IV.2, Theorem 2.1 (Gauss's lemma), p. 181, and Corollary 2.2, p. 182, together
with von zur Gathen–Gerhard, Definition 6.2 (content and primitive part), p. 147, Lemma 6.5,
Theorem 6.6 (Gauß' lemma) and Corollary 6.7, p. 148, and Prasolov, §2.1.1, p. 49 (Lemma
cont(fg) = cont(f) cont(g) over ℤ, and its Corollary).

Item 3.3 is Lang, §IV.2, Theorem 2.3 (A[X] factorial, with the description of its primes),
p. 182, and Corollary 2.4 (A[X₁, …, Xₙ] factorial), p. 183, together with von zur Gathen–Gerhard,
Corollaries 6.9 and 6.10 (gcd in R[x] via contents and primitive parts; R[x] is a UFD), p. 150.
Prasolov, Corollary on p. 49, is the case D = ℤ (irreducible over ℤ iff over ℚ, for content 1).

Item 3.4 is Bourbaki, Ch. IV, §2, Propositions 2–4 (multiplicity of a root), p. A.IV.15, and
Propositions 7 and 8 with the Corollary (multiplicity read off from derivatives when p!·1 is
cancellable), p. A.IV.17, together with Lang, §IV.1, Proposition 1.11 (a root is multiple iff
f′(a) = 0), p. 179. The criterion with Hasse derivatives over an arbitrary ring was not located
as a single statement; it follows from Bourbaki, formula (10), p. A.IV.7, and the Taylor
formula, p. A.IV.8, and was checked by computation (multiplicity 4 of the root 1 of
(x−1)⁴(x+1) over 𝔽₃, where all ordinary derivatives vanish at 1). See also
von zur Gathen–Gerhard, Lemma 9.20, p. 267.

Item 3.5 is Lang, §IV.1, Proposition 1.12 (f′ = 0 iff f ∈ k[Xᵖ] in characteristic p), p. 179, and
the discussion of the Frobenius map and of X^(p^r) − c, p. 180, together with Bourbaki, Ch. V,
§7, Proposition 4, p. A.V.38.

Item 3.6 is Bourbaki, Ch. V, §7, Proposition 3 and Definition 2 (separable polynomials;
equivalence with gcd(f, f′) = 1, with dis(f) ≠ 0, and invariance under extension), p. A.V.37, and
Proposition 4 with Corollaries 1 and 2 (an irreducible polynomial is separable iff f′ ≠ 0 iff
f ∉ K[Xᵖ]; K perfect iff every irreducible polynomial is separable), p. A.V.38, together with
Lang, §V.6, Proposition 6.1 (characteristic 0), p. 247, and the definition of perfect fields
and Corollary 6.12, p. 252, and Winkler, Definition 4.4.1 and Theorem 4.4.1, p. 101. The example
xᵖ − t over 𝔽_p(t) was checked by hand (Eisenstein at t, and f′ = 0).

Item 3.7 is von zur Gathen–Gerhard, Algorithm 14.19 and Theorem 14.20 (squarefree part in
characteristic 0), p. 394, Algorithm 14.21 (Yun's algorithm) and Lemma 14.22, p. 395, and
Theorem 14.23, p. 396, together with Winkler, §4.4, p. 102 (squarefree factorization), and
Mignotte (1992), Ch. 6, §3, pp. 245–246 (the methods of Tobey–Horowitz, Musser and Yun). Yun's
algorithm was checked by computation. The range char F > deg f is not
stated in these references; the formalization covers it.

Item 3.8 is Lang, §IV.7, Theorem 7.1 (Mason–Stothers), p. 194, stated over an algebraically
closed field of characteristic 0, and the consequences on p. 195 (Fermat's equation for
polynomials and Davenport's inequality), together with Prasolov, Theorem 4.3.1 (Mason), p. 154,
Theorem 4.3.2 (Davenport, for coprime nonconstant f, g), p. 155, and Theorem 4.3.3 (Fermat),
p. 156. The version over an arbitrary field with the hypothesis that a′, b′, c′ are not all
zero was not located in the local references; it was checked by computation in characteristics
2, 3 and 5 (2740 cases), and the hypothesis is needed (xᵖ + 1 − (x+1)ᵖ = 0). The equality case
f = x² + 2, g = x³ + 3x of Davenport's inequality (f³ − g² = 3x² + 8) was checked by computation.
The forms of Fermat's equation and Davenport's inequality in positive characteristic, with the
hypotheses n ≠ 0 and 2, 3 ≠ 0, were not located in the local references; the formalization
covers them.

### 4. Resultants, discriminants and subresultants

Conventions. The synopsis uses Res(f, g) = det Syl(f, g) with the n rows of f first, which is
the convention of Lang, Bourbaki, von zur Gathen–Gerhard, Prasolov, Cox–Little–O'Shea and Mishra
(up to the order of the coefficients within a row, which does not affect the determinant), and
Disc(f) = lc(f)^(2m−2) ∏_{i<j}(αᵢ − αⱼ)², as in Lang, Bourbaki, von zur Gathen–Gerhard and
Prasolov. Gelfand–Kapranov–Zelevinsky, (1.23), p. 403, and (1.29), p. 404, Mignotte (1992),
p. 107 (product over i ≠ j), and Mishra, Definition 7.4.3, p. 240, include the sign
(−1)^(m(m−1)/2), so that their discriminant equals Res(f, f′)/lc(f). Prasolov, Theorem 1.3.1,
p. 22, writes the second product formula as b₀ᵐ ∏ f(βⱼ) without the sign (−1)^(mn). The
Bezout–Cayley formula, Gelfand–Kapranov–Zelevinsky, (1.16)–(1.17), p. 401, is stated without
sign for polynomials written in increasing powers; with the present convention the sign
(−1)^(n(n−1)/2) appears, as checked by computation. Basu–Pollack–Roy's signed subresultants
differ from the subresultants of 4.9 by signs only. Sign checks used the Sylvester determinant
of item 4.1 directly.

Item 4.1 is Lang, §IV.8, p. 200 (the Sylvester determinant and its homogeneity), together with
Bourbaki, Ch. IV, §6, no. 6, Definition 1 and the examples, p. A.IV.76, von zur Gathen–Gerhard,
the Sylvester matrix, p. 154, and Prasolov, §1.3.1, pp. 20–21. Dependence on the formal
degrees is Gelfand–Kapranov–Zelevinsky, p. 400 (after (1.12)), and Mignotte (1992), property
(iii), p. 105. The Bézoutian is Gelfand–Kapranov–Zelevinsky, (1.16)–(1.17), p. 401 (see the sign
remark above).

Item 4.2 is Lang, §IV.8, Proposition 8.3, pp. 202–203, and Corollary 8.4, p. 203, together with
Bourbaki, Ch. IV, §6, Proposition 7 (the resultant as a norm), p. A.IV.77, and Corollary 1,
formulas (39)–(40), p. A.IV.80, Prasolov, Theorem 1.3.1 and Corollaries 1–2, p. 22,
Gelfand–Kapranov–Zelevinsky, (1.3), p. 398, and Mignotte (1992), properties (iv)–(v), p. 106.
See also von zur Gathen–Gerhard, Exercise 6.12.

Item 4.3 is Bourbaki, Ch. IV, §6, the symmetry on p. A.IV.76, Remarks (28)–(29), p. A.IV.77,
Corollaries 1–3, p. A.IV.78, and Propositions 8 and 9 (multiplicativity), p. A.IV.79, together
with Gelfand–Kapranov–Zelevinsky, p. 398 (symmetry and multiplicativity), Basu–Pollack–Roy,
Lemma 4.17 (Res(P, Q) = (−1)^(pq) b_q^(p−r) Res(Q, R) for the remainder R), p. 107, and Mignotte
(1992), properties (i)–(iii), p. 105. The reduction rule was checked by computation.

Item 4.4 is von zur Gathen–Gerhard, Corollary 6.17, p. 156 (gcd(f, g) = 1 iff res(f, g) ≠ 0),
and Lemma 6.13, p. 153, together with Lang, §IV.8, Corollary 8.4, p. 203, Cox–Little–O'Shea
(IVA), §3.6, Lemma 1, p. 161, Proposition 3, p. 163, and Corollary 4 (common root over an
algebraically closed field), p. 164, and Basu–Pollack–Roy, Proposition 4.15, p. 106 (over a
domain D: Res = 0 iff a common factor in K[X]; with Gauss's lemma, item 3.2, this gives the
UFD form).

Item 4.5 is Lang, §IV.8, the identity φf + ψg = Res, p. 202, and Proposition 8.1, p. 202,
together with von zur Gathen–Gerhard, Corollaries 6.20 and 6.21 (sf + tg = res(f, g) with the
degree bounds), p. 157, Prasolov, Theorem 1.3.2 (identity with integer coefficients), p. 23,
and Cox–Little–O'Shea (IVA), §3.6, Proposition 5, p. 164.

Item 4.6 is von zur Gathen–Gerhard, Lemma 6.25 and Example 6.24 (f = 4x³ − x, g = 2x + 1),
p. 158, together with Mishra, Lemma 7.3.1, p. 233, Cox–Little–O'Shea (IVA), §3.6, Proposition 6,
p. 167, and Basu–Pollack–Roy, Propositions 4.19 and 4.20, p. 109. The three cases, with their
signs, were checked by computation over ℤ → 𝔽_p for p = 2, 3, 5 (266 cases).

Item 4.7 is Lang, §IV.6, p. 193 (the discriminant), and §IV.8, formula (4) and Proposition 8.5,
p. 204 (Res(f, f′) and D(f), with Serre's remark on the sign), together with Bourbaki, Ch. IV,
§6, no. 7, Definition 2, p. A.IV.81, formulas (46)–(47) and Proposition 10, p. A.IV.82,
Proposition 11, p. A.IV.83, and Corollary 1 (dis(fg)), p. A.IV.84, and Prasolov, §1.3, p. 23
(definition), Theorem 1.3.3, and Theorem 1.3.4 (D(fg), for monic f, g), p. 24. The formal degree
m − 1 for f′ is Bourbaki's convention in (47). The product formula, the Res(f, f′) identity
(also in characteristic p with formal degrees) and Disc(fg) were checked by computation.

Item 4.8 is Bourbaki, Ch. IV, §6, Examples 3–4, p. A.IV.85 (quadratic, cubic, and
−(4p³ + 27q²)), Lidl–Niederreiter, formula (1.9), p. 35 (cubic), Prasolov, Exercises
1.3.7–1.3.9, p. 25, and Exercises 1.3.10–1.3.11 (xⁿ + a and the trinomial), p. 26, and
Gelfand–Kapranov–Zelevinsky, (1.33)–(1.37), pp. 405–406 (with their sign convention). The
trinomial formula was checked symbolically for n ≤ 8 and all 0 < k < n.

Item 4.9 is von zur Gathen–Gerhard, Theorem 6.47 (the fundamental theorem on subresultants),
p. 178, and Corollaries 6.48 and 6.49, pp. 179–180, together with Mishra, Definition 7.7.1,
pp. 250–251, and Theorem 7.9.1 (Subresultant Chain Theorem), p. 268, and Basu–Pollack–Roy,
Notation 4.21, Lemma 4.23, p. 110, Propositions 4.24 and 4.25 (degree of the gcd), p. 111, and
Theorem 8.30 (structure theorem for signed subresultants) with Corollaries 8.32–8.34,
pp. 307–309. Statements (i)–(iii) and the vanishing in (ii) were checked by computation,
including defective sequences such as f = x¹¹ − x¹⁰ + 1, g = 11x¹⁰ − 10x⁹.

Item 4.10 is Cox–Little–O'Shea (IVA), §3.6, Proposition 5 and formula (8), p. 164 and p. 167,
Proposition 6 (h(a) = c₀(a)^(m−p) Res(…)), p. 167, and Corollary 7, p. 168; its Theorem 8,
p. 169, proves the Extension Theorem of item 12.7 by resultants. Mishra, Lemma 7.3.1, p. 233,
gives the specialization step.

### 5. Irreducibility criteria

Item 5.1 is Lang, Theorem IV.3.2 (Reduction Criterion), p. 185, with the remark there that the
conclusion holds in K[X] when A is factorial and the example Xᵖ − X − 1; Roman, Theorem 1.7.1 and
Corollary 1.7.2, p. 36; and Stewart, §3.5, p. 57 (reduction modulo p, not numbered). The
counterexamples are Prasolov, Theorem 2.1.7, p. 51 (x⁴ + ax² + b² is reducible modulo every prime),
and Example 1, p. 52 (x⁴ + 1); Roman, Example 1.7.2, p. 36, and Pólya–Szegő, Part VIII, Problem
129, pp. 133–134, give further examples.

Item 5.2 is Lang, Theorem IV.3.1, p. 183 (A factorial, p a prime of A; conclusion in K[X]), with
the examples Xⁿ − a and Xᵖ⁻¹ + ⋯ + 1 on p. 184; Roman, Theorem 1.7.3, p. 37 (D an integral domain,
p a prime element; "degreewise irreducible", and irreducible when primitive); Stewart, Theorem
3.19, p. 55, and Lemma 3.22, p. 56; and Prasolov, Theorem 2.1.3 and Example 2.1.5, p. 50. See also
Mignotte–Ştefănescu, Corollary 1.8.2 and the following remark, pp. 59–60. The form with an arbitrary
prime ideal P of D was not located in the local references; the proof in Roman applies verbatim to
the reduction modulo P.

Item 5.3 is Mignotte–Ştefănescu, Theorem 1.8.1, p. 59 (Schönemann), with Eisenstein's criterion
deduced as Corollary 1.8.2, p. 59, and the generalization of Panaitopol–Ştefănescu, Theorem 1.8.3,
pp. 60–61.

Item 5.4 is Prasolov, §2.2.1, pp. 52–55: the Newton diagram on pp. 52–53, Theorem 2.2.1 (Dumas), p.
53, the Corollary on p. 55 (one segment without interior lattice points), and Examples 2.2.2
(Eisenstein) and 2.2.3 (xⁿ + cpᵐ), p. 55. Prasolov states the theorem for f, g, h ∈ ℤ[x]; by
clearing denominators it holds over ℚ. The Newton polytope theorem is Schinzel, Definition 9, p.
88, and Theorem 18, p. 89 (Laurent polynomials over any field), with the note on p. 90 that the
case of one variable over ℚ is due to Dumas (1906) and the general case to Ostrowski (1975).

Item 5.5 is Prasolov, §2.2.2: Theorem 2.2.5 (Perron), p. 56, Theorem 2.2.6 (Brauer), p. 57, and
Theorem 2.2.7 (Osada), p. 58. Prasolov writes f = xⁿ + a₁xⁿ⁻¹ + ⋯ + aₙ, so his a₁ is the
coefficient of xⁿ⁻¹ here.

Item 5.6(a) is Prasolov, Theorem 2.2.8, p. 58 (m = [(n + 1)/2] = ⌈n/2⌉), and Pólya–Szegő, Part
VIII, Problem 118, p. 132, with the solution on p. 325. The conclusion is irreducibility over ℚ:
2((x − 1)⋯(x − 10) + 1) satisfies the hypotheses and is not irreducible in ℤ[x]. Item 5.6(b) is
Pólya–Szegő, Part VIII, Problems 121 and 122, p. 133, with solutions on p. 326 (the two exceptional
cases n = 2 and n = 4), Mignotte–Ştefănescu, Proposition 1.8.6, p. 62 (the sign −1), and
Proposition 1.8.7, p. 63 (the sign +1 for n ≥ 6), and the Example in Prasolov, p. 59. Item 5.6(c)
is stated in Prasolov, Example 2.1.6, p. 51; the Eisenstein argument given there only controls the
coefficients of xᵏ with k < p and does not by itself prove irreducibility (for n = 4 and p = 3 the
coefficient of x³ in 4!f is 4). A complete proof (Schur 1929; Coleman 1987, by Newton polygons at
the primes up to n) was not located in the local references.

Item 5.7 for b = 10 is Pólya–Szegő, Part VIII, Problem 128, p. 133 (deduced from Problem 127: if
f(m) is prime, f(m − 1) ≠ 0 and every root has real part less than m − ½, then f is irreducible).
The case b = 2 is Borwein (2002), Chapter 8, Exercise E4, p. 63, which cites Brillhart, Filaseta
and Odlyzko (1981) for the general base; the statement for arbitrary b was not located in the local
references.

Item 5.8 is Schinzel, Theorem 19, p. 92 (Capelli's theorem, for every field), and Lang, Theorem
VI.9.1, p. 297 (the sufficiency of the conditions, for a ≠ 0). The factorization of X⁴ + 4 is Lang,
Remark 2, p. 183.

Item 5.9 is Prasolov, Theorem 2.3.5, p. 63 (Ljunggren), proved from Theorems 2.3.3 and 2.3.4, pp.
62–63; see also the remarks on p. 64. Prasolov assumes n ≥ 2m; for n = 2m the polynomial x²ᵐ ± xᵐ +
1 needs separate treatment (for instance x³⁶ − x¹⁸ + 1 = Φ₁₀₈ is irreducible), which is why the
item assumes n > 2m. The sign ε^{m₁}ε′^{n₁} of the exceptional factor, which the extracted text of
the local copy does not show legibly, was fixed by computation. Selmer's theorem on xⁿ − x − 1 and
xⁿ + x + 1 follows from the item; it was not located as a separate statement in the local
references.

Item 5.10 is Schinzel, Definition 21 and Theorem 46, p. 298 (for a finite extension K of ℚ;
Schinzel proves in §4.4 that every infinite finitely generated field is Hilbertian), and Prasolov,
Theorem 2.4.1, p. 65 (one polynomial f(t, x) over ℚ, infinitely many rational t₀), with Dörge's
proof on pp. 65–68.

### 6. Symmetric polynomials and the relations between roots and coefficients

Macdonald works in the ring Λ of symmetric functions in infinitely many variables and notes how
each statement specializes to n variables; his eᵣ, hᵣ, pᵣ are the notation used here. Prasolov
writes σₖ for eₖ, pₖ for hₖ and sₖ for pₖ; Cox–Little–O'Shea (IVA) and Bourbaki write σⱼ or sₖ for
the elementary and sⱼ or pₖ for the power sums.

Item 6.1 is Macdonald, I, (2.2), p. 19 (with the finite-variable form on p. 20), (2.5), (2.6) and
(2.6′), p. 21, and (2.10), (2.10′), p. 23; and Prasolov, §3.1.1, pp. 77–78, including σ(t)p(−t) = 1
and (3.1) on p. 78.

Item 6.2(a) is Bourbaki, IV, §6, no. 1, Theorem 1(a), (b), p. A.IV.62 (any commutative ring A);
Lang, Theorem IV.6.1, p. 191 (weight at most d, isobaric in the homogeneous case), with the
algebraic independence on p. 192; Escofier, Theorem 3.3.1, p. 29 (any commutative ring);
Mignotte–Ştefănescu, Theorem 1.6.2, p. 43 (A an integral domain); Prasolov, Theorem 3.1.1, p. 79,
with the remark on integer coefficients on p. 80; Cox–Little–O'Shea (IVA), §7.1, Theorem 3, p. 347
(over a field); and Sturmfels, Theorem 1.1.1, p. 2 (over ℂ). Item 6.2(b) is Macdonald, I, (2.1), p.
18, and Bourbaki, IV, §6, no. 1, p. A.IV.66. Item 6.2(c) is Macdonald, I, (2.8), p. 22, with the
Remark there for finitely many variables. Item 6.2(d) is Bourbaki, IV, §6, no. 1, Theorem 1(c), p.
A.IV.62.

Item 6.3 is Macdonald, I, (2.11) and (2.11′), p. 23 (named Newton's formulas on p. 24); Bourbaki,
IV, §6, no. 4, Lemma 4 ("Newton's relations"), p. A.IV.70, with the finite form and (22) for k > n
on p. A.IV.71; Cox–Little–O'Shea (IVA), §7.1, proof of Theorem 8, p. 352 (both ranges, proved in
Exercise 14); Escofier, §3.4, p. 32; Mignotte–Ştefănescu, Theorem 1.6.3, p. 45; and Prasolov, (3.2)
and (3.3), p. 78.

Item 6.4(a) is Macdonald, I, (2.12), p. 24 (over ℚ, with the example h₂ = ½(p₁² + p₂) showing that
the p_λ are not a ℤ-basis); Cox–Little–O'Shea (IVA), §7.1, Theorem 8, p. 352 (fields containing ℚ);
Sturmfels, Proposition 1.1.2, p. 4 (over ℂ); Bourbaki, IV, §6, no. 4, Proposition 3(a), p. A.IV.71
(n!·1 invertible, stated for formal power series); and Prasolov, p. 80. Item 6.4(b) is Macdonald,
I, (2.14) and (2.14′), pp. 24–25; the determinant forms are Macdonald, I, §2, Example 8, p. 28, and
Prasolov, p. 79. Waring's formula 6.4(c) was not located in the local references; it follows from
(2.10′) of Macdonald by expanding log E(t), and was checked by computation for n ≤ 4 and k ≤ 7.
Item 6.4(d) is Bourbaki, IV, §6, no. 4, Corollary to Proposition 3, p. A.IV.72.

Item 6.5 is Escofier, Proposition 3.2.2, p. 27 (monic f over a field); Bourbaki, IV, §6, formula
(4), p. A.IV.62; Lang, p. 190; and Prasolov, p. 77. See also Mignotte (1992), Chapter 3, Exercise
16, p. 123.

Item 6.6 is Bourbaki, IV, §6, no. 5, Proposition 6, p. A.IV.74, and Escofier, Proposition 3.3.3, p.
32 (the values lie in the ring generated by the coefficients). The application to the discriminant
is Prasolov, p. 80, and Lang, pp. 192–193.

Item 6.7: the factorization f = Δg is Prasolov, Theorem 3.1.2, p. 81 (stated without a hypothesis
on the characteristic; over a field of characteristic 2 every alternating polynomial is symmetric
and the statement fails), and the decomposition of A_n-invariants is Sturmfels, Proposition 1.1.3,
p. 5 (over ℂ). The discriminants for n = 2, 3 are Lang, p. 193 (for X³ + aX + b), and Lang,
Exercise IV.12, p. 215; the general form in e₁, e₂, e₃ was checked by computation.

Item 6.8 is Macdonald, I, (3.1), p. 40, and (3.3)–(3.5), p. 41 (Jacobi–Trudi and its dual);
Prasolov, §3.1.4, pp. 83–84, Theorem 3.1.4 (Jacobi–Trudi identity), p. 84; and Sturmfels, Corollary
1.1.4, p. 6 (the Schur polynomials of degree d form a basis over ℂ).

### 7. Real roots: counting and isolation

Item 7.1 is Basu–Pollack–Roy, §2.1, p. 34 (definition of a real closed field and of the
intermediate value property; Theorem 2.11, the four equivalent conditions), Proposition 2.19,
p. 40 (irreducible factors), and Proposition 2.22 (Rolle's theorem), p. 41, together with
Bochnak–Coste–Roy, Definition 1.2.1 and Theorem 1.2.2, p. 9 (real closed as a real field
without proper real algebraic extension; unique ordering with the squares as positive cone;
F[i] algebraically closed), Proposition 1.2.4 (intermediate value property), Proposition 1.2.5
(Rolle) and Corollary 1.2.6 (mean value theorem), p. 11, and Theorem 1.3.2, p. 15 (existence
and uniqueness of the real closure). See also Mishra, Theorems 8.2.7 and 8.2.8 and Corollary
8.2.4, pp. 302–304, Prasolov, Theorems 7.2.2 and 7.2.3, pp. 260–261, and Prestel–Delzell,
Theorem 1.2.10, pp. 14–15 (Artin–Schreier characterization).

Item 7.2 is Mishra, Corollary 8.3.2 (Cauchy's inequality), p. 307, for roots in an ordered
field; for complex roots of a monic polynomial it is Mignotte (1992), Exercise 26(2°), p. 183.
Bochnak–Coste–Roy, Lemma 1.2.11, p. 13, and Basu–Pollack–Roy, Lemma 10.2, p. 352, give the
weaker bound 1 + Σ|aᵢ/aₙ| together with the sign of f outside it. Cauchy's sharper bound by the
positive root of |aₙ|xⁿ = |aₙ₋₁|xⁿ⁻¹ + ⋯ + |a₀| is Mignotte–Ştefănescu, Theorem 2.5.1, p. 114.

Item 7.3 is Basu–Pollack–Roy, Notation 2.32 and Theorem 2.33, p. 44, Bochnak–Coste–Roy,
Proposition 1.2.14 (Descartes's lemma, inequality only), p. 14, Mignotte (1992), Theorem 5.5
and its Complement (the cases v = 0, 1), p. 197, and Pólya–Szegő, Part V, Problems 36 and 37,
p. 41. The exactness for polynomials with only real roots is Mignotte (1992), Proposition 5.7,
p. 199 (stated for real nonzero roots; a root at 0 changes neither side), and follows from
Basu–Pollack–Roy, Remark 2.38, p. 47. See also Prasolov, Theorem 1.4.1, Corollary 1, p. 28, and
McNamee, Theorem 3.1.2, p. 54.

Item 7.4 is Basu–Pollack–Roy, Notation 2.34 and Theorem 2.35, pp. 44–45, for the half-open
interval (a, b] and arbitrary a < b in R ∪ {±∞}, with the exact case in Remark 2.38, p. 47,
and the reduction of Descartes' rule on p. 45. Prasolov, Theorem 1.4.1, p. 27, Mignotte (1992),
Theorem 5.4, p. 196, and McNamee, Theorem 3.1.1, p. 53, assume f(a)f(b) ≠ 0; McNamee,
Theorem 3.2.1, pp. 54–55, is Budan's formulation by Taylor shifts.

Item 7.5 is Basu–Pollack–Roy, Definition 1.7, p. 16 (signed remainder sequence), and Theorem
2.50, p. 52, with Example 2.52; Bochnak–Coste–Roy, Corollary 1.2.10, p. 13, and Corollary
1.2.12, p. 14 (count at ±∞ from leading coefficients); Mignotte (1992), Theorem 5.3, p. 194,
and Proposition 5.6 with its Corollary, p. 195; Prasolov, Theorem 1.4.3, p. 31; Mishra,
Corollary 8.4.4, p. 314. Basu–Pollack–Roy state Theorem 2.50 without the hypothesis on a and
b, but derive it from Theorem 2.61, which assumes it; the hypothesis is kept here. McNamee,
§2.2, pp. 37–38, states Sturm's theorem for general Sturm sequences via the Cauchy index.

Item 7.6 is Basu–Pollack–Roy, Definition 2.53 (Cauchy index), p. 53, Notation 2.56 (Tarski
query) and Proposition 2.57, p. 54, Theorem 2.58, p. 55, and Theorem 2.61 (Tarski's theorem),
p. 57; Bochnak–Coste–Roy, Definition 1.2.8 and Theorem 1.2.9 (Sylvester's theorem), p. 12;
Mishra, Theorem 8.4.3 (general Sturm–Tarski theorem), pp. 313–314, and Corollary 8.4.6, p. 315
(the linear system for c₍>0₎, c₍=0₎, c₍<0₎). McNamee, Sturm's theorem in §2.2, p. 38, is the
Cauchy-index form.

Item 7.7 is Basu–Pollack–Roy, §4.3.2, pp. 127–130: the Hermite form and its trace description
in Proposition 4.53, p. 128, and Remark 4.56, p. 130, and Theorems 4.57 and 4.58, p. 130 (rank
and signature); Basu–Pollack–Roy write Her(P, Q) for monic P and deg Q < deg P, which loses no
generality since both depend only on the roots of P and on Q modulo P. The case g = 1 is
Bochnak–Coste–Roy, Proposition 6.2.6, p. 109 (signature and rank of the Newton-sum matrix),
with Corollary 6.2.7, p. 109 (all roots real if and only if the form is positive
semidefinite), and Remark 6.2.9, p. 110 (n distinct real roots if and only if the leading
principal minors are positive). See also Prasolov, Theorem 1.4.4 (Sylvester), p. 32, for a
squarefree polynomial, and Theorem 1.4.5, p. 33 (trace form), stated over ℝ.

Item 7.8: the bound on an interval is Prasolov, Remark after Corollary 1 to Theorem 1.4.1,
p. 28 (Jacobi), and Basu–Pollack–Roy, Notation 10.25 and Proposition 10.27, p. 361, and
Proposition 10.32, p. 362 (Bernstein coefficients). The theorem of three circles is
Basu–Pollack–Roy, Theorem 10.44, p. 371, with Corollary 10.45, Remark 10.46 (the separation
condition) and Example 10.47, pp. 372–373. Descartes' isolation method is Basu–Pollack–Roy,
Algorithm 10.4 (Real Root Isolation), p. 373, and Algorithm 10.5 (Descartes' Real Root
Isolation), p. 379. McNamee, Lemmas 3.3.1 and 3.3.2, p. 55, give the two facts behind the
theorem (no sign variation when all roots have negative real part; one variation for one
positive root and the others clustered near −1). Isolation by bisection with Sturm sequences is
McNamee, §2.3, p. 38, and is mentioned by Prasolov at the start of §1.4.4, p. 35.

Item 7.9 is Mignotte (1992), Theorem 5.6 (Vincent), pp. 202–204, and McNamee, Theorem 3.3.3
(Vincent 1836), p. 56 (a₁ ≥ 0, later partial quotients ≥ 1, rational coefficients, simple
roots implicit), with the Uspensky–Akritas bound on the number of steps in Theorem 3.4.1,
pp. 56–57. Both sources take integers as partial quotients. Basu–Pollack–Roy remark (p. 351)
that the methods of their §10.2 require an archimedean real closed field.

### 8. Cyclotomic polynomials

Lidl–Niederreiter write Qₙ for Φₙ and define it over any field whose characteristic does not divide
n; Bourbaki writes "cyclotomic polynomial of level n".

Item 8.1 is Lang, pp. 278–279 (definition, Xⁿ − 1 = ∏ Φ_d, integrality, degree φ(n)) and formula 5
among the exercises on p. 280 (the Möbius formula); Escofier, §9.4.2, Proposition 1)–3), p. 154;
Prasolov, §3.3.1, p. 89, with the Möbius formula and Theorem 3.3.3 (integrality), p. 91;
Lidl–Niederreiter, Definition 2.44 and Theorem 2.45, p. 64, Example 2.46, p. 65 (Φ_{r^k}), and
Theorem 3.27, p. 93 (Möbius formula); Roman, Theorem 11.2.4, pp. 242–243; Stewart, Definition 21.5
and Corollary 21.6, p. 255; Mignotte–Ştefănescu, Propositions 3.2.1–3.2.2 and Corollary 3.2.3, pp.
154–155, and Corollary 3.2.6, p. 157; and Bourbaki, V, §11, no. 4, formulas (5)–(7), pp. A.V.81–82,
and Remark (8), p. A.V.83. The statement over a field F of characteristic prime to n is Bourbaki,
V, §11, no. 5, Lemma 3, p. A.V.83, and Lidl–Niederreiter, Theorem 2.42(i), p. 63, with Definition
2.44, p. 64.

Item 8.2 is Lang, Theorem VI.3.1, p. 278, and p. 279; Bourbaki, V, §11, no. 5, Theorem 2 (Gauss),
p. A.V.84; Prasolov, Theorem 3.3.4, p. 92 (a proof through resultants and the discriminant of xⁿ −
1); Escofier, §9.4.2, Proposition 4), pp. 154–155, with the historical note on Gauss on p. 154 and
the degree in §9.5, p. 156; Roman, Theorem 11.2.7, p. 246; Lidl–Niederreiter, Theorem 2.47(i), p.
65; Stewart, Corollary 21.6, p. 255; and Mignotte–Ştefănescu, Proposition 3.2.8, p. 158.

Item 8.3 is Lang, the recursion formulas 1–4 left as exercises on p. 280; Prasolov, Theorem 3.3.1,
p. 90 (Φ₂ₙ(x) = Φₙ(−x)), and Theorem 3.3.5, p. 93; and Lidl–Niederreiter, Exercise 2.57(a)–(d), p.
82. See also Stewart, Exercise 21.11, p. 264.

Item 8.4 is Lidl–Niederreiter, Exercise 2.57(e)–(h), p. 82, and Prasolov, pp. 93–94 (values at ±1,
derived from Theorem 3.3.5) and p. 89 (even degree for n > 2). All values were checked by
computation for n ≤ 300 (Φₙ(1)) and n ≤ 30 (Φₙ(−1)).

Item 8.5 is Prasolov, §3.3.5, p. 94 (discriminant, with the sign (−1)^{φ(n)/2} from the absence of
real roots), and §3.3.6, pp. 95–96 (resultants; Prasolov states the result for m ≥ n in the order
R(Φₙ, Φₘ)). Prasolov's resultant has R(f, g) = ∏ g(α) over the roots α of f for monic f, which is
the convention used here; reversing the arguments multiplies by (−1)^{φ(n)φ(m)}, which is 1 unless
{n, m} = {1, 2}. Both formulas were checked by computation (the discriminant for 3 ≤ n ≤ 300, the
resultant for n < m ≤ 120).

Item 8.6(a) is Stewart, Exercise 21.10, p. 264 (n = pq with p, q odd), with Exercise 21.11 for the
passage to prime powers; the attribution to Migotti (1883) was not located in the local references.
Item 8.6(b) is Lang, p. 281 (after Bang: Φ₁₀₅ is the cyclotomic polynomial of smallest degree with
a coefficient other than 0, ±1, the coefficient of X⁷ and X⁴¹ being −2), and Stewart, Exercise
21.12, p. 264; it was checked by computation. Item 8.6(c) is Bourbaki, V, §11, Exercise 19, p.
A.V.165 ("I. Schur's theorem"), and Prasolov, §3.3.7, pp. 96–97, which proves Suzuki's theorem that
every integer occurs as a coefficient. Bourbaki's exercise does not state that the number t of
primes is odd; the item needs it (for t even the expansion of Φₙ modulo x^{p_t+1} is the reciprocal
one).

Item 8.7 is Lang, Chapter VI, Exercise 21(a), (b), p. 324. The statements were checked by
computation for 2 ≤ n ≤ 40 and |a| ≤ 15, and the converse for n ≤ 40 and p < 400.

The first part of item 8.8 is item 9.4; see also Mignotte–Ştefănescu, Proposition 3.2.7, p. 157, and
Bourbaki, V, §12, no. 4, Proposition 6 and its Corollary, pp. A.V.97–98, with the examples Φ₃, Φ₄,
Φ₅ and Φ₁₂ over F₅ on p. A.V.98. The congruence in item 8.8 follows from Lidl–Niederreiter, Theorem
2.42(ii), p. 63 (in characteristic p the roots of x^{mp^e} − 1 are the m-th roots of unity, each of
multiplicity p^e); the congruence itself was not located in the local references and was checked by
computation for p ≤ 7, m ≤ 40 and k ≤ 3.

### 9. Polynomials over finite fields

Item 9.1 is Lidl–Niederreiter, Theorem 2.5, p. 49 (existence and uniqueness, splitting field of
x^q − x), Theorem 2.6, p. 49 (subfield criterion), Theorem 2.8, p. 50 (cyclic multiplicative
group), and Theorem 2.21, p. 53 (the automorphisms are the powers of a ↦ a^q). It is also Lang,
§V.5, Theorem 5.1, Corollary 5.2 and Theorems 5.3 and 5.4, p. 246, and Theorem 5.5, p. 247, and
Stewart, Theorems 19.1 and 19.2, pp. 221–222, and Theorem 19.8, p. 223.

Item 9.2 is Lidl–Niederreiter, Lemma 2.13 and Theorem 2.14, p. 52 (roots α, α^q, …, α^(q^(m−1))
of an irreducible polynomial), Theorem 3.20, p. 91 (product formula for x^(q^n) − x), and
Theorem 3.46, p. 106, with Corollary 3.47, p. 107 (factorization over F_(q^k)). The product
formula is also von zur Gathen–Gerhard, Theorem 14.2, p. 380.

Item 9.3 is Lidl–Niederreiter, Corollary 3.21, p. 91 (Σ_(d|n) d N_q(d) = q^n), and Theorem 3.25
with the remark after Example 3.26, p. 93 (Möbius formula and N_q(n) > 0). The two-sided bound is
von zur Gathen–Gerhard, Lemma 14.38, p. 409.

Item 9.4 is Lidl–Niederreiter, Theorem 2.47(ii), p. 65. Lidl–Niederreiter define the cyclotomic
polynomial over each field of characteristic not dividing n; by their Theorem 3.27, p. 93, it is
the reduction of the integer polynomial Φ_n. The irreducibility criterion is the case
d = φ(n).

Item 9.5 is Lidl–Niederreiter, Lemma 3.1 and Definition 3.2, p. 84 (existence and definition of
the order), Theorem 3.3 and Corollary 3.4, p. 84 (order of an irreducible polynomial), Theorem 3.5
and Lemma 3.6, p. 85 (number of irreducible polynomials of given degree and order; f | x^c − 1 if
and only if ord(f) | c), and Definition 3.15 and Theorem 3.16, p. 89 (primitive polynomials).
Lidl–Niederreiter also define ord(f) when f(0) = 0 and then count the polynomial x in Theorem 3.5;
the restriction to f(0) ≠ 0 above removes that case. The number φ(q^m − 1)/m of primitive
polynomials is Theorem 3.5 with e = q^m − 1; it is posed as Lidl–Niederreiter, Exercise 3.20,
p. 141.

Item 9.6 is Lang, §IV.1, pp. 176–177 (reduction of exponents to degree less than q, Corollary 1.8,
p. 177, and the uniqueness of the reduced polynomial on p. 177), with Lang, Exercise IV.7(d),
p. 214 (every function k^n → k is a polynomial function), and Lidl–Niederreiter, p. 368, §7.5
(every mapping F_q^n → F_q is given by a polynomial of degree less than q in each indeterminate).
The description of the kernel by the ideal (x_1^q − x_1, …, x_n^q − x_n) is Lidl–Niederreiter,
Lemma 7.40(ii), p. 371, and Lemma 7.40(i) is the uniqueness of the reduced polynomial.

Item 9.7 is Lidl–Niederreiter, Theorem 7.4 (Hermite's criterion) and Corollary 7.5, p. 349,
Theorem 7.8, p. 351 (linear polynomials and monomials, with the remark on composition on the same
page), and Theorem 7.16, p. 356 (permutation property of the Dickson polynomials for a ≠ 0).
Lidl–Niederreiter write g_k(x, a) for D_k(x, a). The criterion of (c) was checked by computer for
q ≤ 27 and k ≤ 30.

Item 9.8 is Lidl–Niederreiter, Definition 3.49 with (3.11) and (3.12), p. 108 (q-polynomials and
their F_q-linearity), Theorem 3.50, p. 108 (roots form a subspace; multiplicities), and
Theorem 3.52, p. 110 (the converse for subspaces). The permutation criterion is
Lidl–Niederreiter, Theorem 7.9, p. 351, stated there for p-polynomials over F_q; applied to the
field F_(q^m) it gives the statement for q-polynomials over F_(q^m), since a q-polynomial is a
p-polynomial.

Item 9.9 is Lidl–Niederreiter, Definition 2.22, p. 54, Theorem 2.23, p. 55 (linearity,
surjectivity, Tr(a) = ma, Tr(α^q) = Tr(α)), Theorems 2.24 and 2.25, p. 56 (linear functionals;
Tr(α) = 0 if and only if α = β^q − β), and Definition 2.27 and Theorem 2.28, p. 57 (the norm).

Item 9.10 is Lidl–Niederreiter, Theorem 6.5 (Warning) and Corollary 6.6 (Chevalley), p. 272, for
one polynomial, Example 6.7, pp. 272–273 (the condition deg f < n is best possible), Theorem 6.8
and Corollary 6.9, p. 273 (systems), and Theorem 6.11, p. 274 (N ≥ q^(n−d)). See also Lang,
Exercise IV.7(a)–(c), pp. 213–214, and Mignotte (1992), Exercise 6.16, pp. 278–279.

### 10. Factorization algorithms

Item 10.1 is von zur Gathen–Gerhard, Theorem 14.2, p. 380, with the distinct-degree decomposition,
Algorithm 14.3 and Theorem 14.4, p. 381 (correctness and the cost O(s M(n) log(nq)), s the
largest degree of an irreducible factor), and the early-abort remark on p. 382. The count of roots
by gcd(x^q − x, f) is Shparlinski, §1.1, p. 7. The removal of repeated factors over F_q, including
the case f′ = 0 in which f is a p-th power, is Lidl–Niederreiter, §4.1, p. 148.

Item 10.2 is von zur Gathen–Gerhard, Corollary 14.35, p. 406, with Algorithm 14.36, p. 407, and
Theorem 14.37, p. 408; the Notes on p. 421 attribute Algorithm 14.36 to Rabin.

Item 10.3(a) is Lidl–Niederreiter, Theorem 4.1, p. 148, with the remark on p. 149 that h is
f-reducing when 0 < deg h < deg f, and Mignotte (1992), Theorem 6.2(i), p. 251. Item 10.3(b) is
Lidl–Niederreiter, pp. 149–150 (the q^k solutions of h^q ≡ h mod f, and rank(B − I) = n − k for
their matrix B), von zur Gathen–Gerhard, §14.8, pp. 401–402 (the Berlekamp subalgebra, the
Petr–Berlekamp matrix Q, and irreducibility if and only if rank(Q − I) = n − 1), Mignotte (1992),
Theorem 6.2(ii)–(iii), p. 251 (separation of the factors by a basis), and Winkler, Theorem 5.1.2,
p. 113. See also Pohst–Zassenhaus, §2.5, pp. 83–85, with Berlekamp's algorithm (5.41), p. 85.
Shparlinski, §1.1, pp. 7–8, states that Berlekamp's method factors a polynomial of degree n over
F_q, q = p^r, deterministically in time (nrp)^O(1), and the factorization pattern in time
(nr log p)^O(1).

Item 10.4 is von zur Gathen–Gerhard, Lemma 14.7, p. 384, the computation of the failure
probability 2^(1−r) for a coprime to f on p. 385, Algorithm 14.8 and Theorem 14.9, p. 385,
Algorithm 14.10 and Theorem 14.11, p. 387, Algorithm 14.13 and Theorem 14.14, p. 390 (complete
factorization with an expected O∼(n^2 log q) operations in F_q), and Corollary 14.30, p. 401 (an
expected O∼(n^2 + n log q) operations with the iterated Frobenius algorithm). See also
Shparlinski, §1.1, p. 8 (the expected O(n^(2+ε) log p) operations of the fastest probabilistic
algorithms known in 1992).

Item 10.5 is von zur Gathen–Gerhard, Algorithm 15.10 (Hensel step), pp. 445–446, Theorem 15.11,
p. 446, Theorem 15.12 (Hensel's lemma), p. 447, and Theorem 15.14 (uniqueness of Hensel lifting),
p. 448. The version over Z is Mignotte–Ştefănescu, Theorem 4.2.3, p. 252, whose uniqueness
assertion holds with the normalization used above (h_k monic and deg h_k = deg h); a variant that
allows a common factor of g and h modulo p is Mignotte (1992), Theorem 7.1, p. 295. The lifting
theorem for several variables and arbitrary ideals is Winkler, Theorem 3.2.2, p. 62.

Item 10.6 is von zur Gathen–Gerhard, Theorem 6.32, p. 165 (with |h_i| ≤ (m choose i) M(h) in its
proof on p. 166), and Corollary 6.33 (Mignotte's bound), p. 166; the example Φ_105 is on p. 164.
It is also Mignotte (1992), §4.4, p. 158 (|c_j| ≤ (d choose j) M(R) and Theorem 4 for products of
factors), Mignotte–Ştefănescu, Lemma 2.1.9, p. 84, and Proposition 4.2.2, p. 252, and
Brunault–Zudilin, Lemma 1.6 and Exercise 1.11, p. 8, where the bounds are called the
Landau–Mignotte bounds. The inequality M(g) ≤ |lc(g)/lc(f)| M(f) used here is the multiplicativity
of M together with M(f/g) ≥ |lc(f/g)|.

Item 10.7 is von zur Gathen–Gerhard, Algorithm 15.2 and Theorem 15.3, pp. 436–437 (factoring with
a single large modulus), Algorithm 15.19, p. 453 (Zassenhaus' algorithm with multifactor Hensel
lifting), and §15.3, p. 441 (the Swinnerton-Dyer polynomials: irreducible of degree 2^k, split
modulo every prime into factors of degree at most 2 because the square roots lie in F_(p^2)),
with the Galois group (Z/2Z)^k on p. 443. See also Mignotte–Ştefănescu, §4.2, pp. 249ff., and
Winkler, §5.2.

Item 10.8 is Mignotte–Ştefănescu, the definition of a reduced basis and Proposition 4.3.1, p. 262,
Lemma 4.3.3, p. 264, Theorem 4.3.6, p. 268 (O(n^4 log B) operations on integers of O(n log B)
binary digits when ‖b_i‖^2 ≤ B), and Theorem 4.3.13, p. 281 (factorization of a monic polynomial
with O(n^6 + n^5 log‖F‖) operations on integers of length O(n^3 + n^2 log‖F‖)). It is also
Mignotte (1992), Chapter 7, §5, pp. 303–304 (definition and Proposition 7.1), and Theorem 7.2,
p. 317
(factorization of a primitive polynomial with the same bounds; this is the second theorem
numbered 7.2 in that chapter), Pohst–Zassenhaus, §3.3, Definition (3.38) and Lemma (3.39),
p. 200, and Winkler, Theorem 5.3.1, p. 126, with Algorithm FACTOR_LLL and Theorem 5.3.10, p. 136.
Von zur Gathen–Gerhard use a weaker notion of reduced basis (Definition 16.8, p. 478) with the same
conclusion ‖f_1‖ ≤ 2^((n−1)/2)‖f‖ (Theorem 16.9, p. 478) and the same cost (Theorem 16.11,
p. 480), and give a probabilistic factorization in expected O∼(n^10 + n^8 log^2 A) word
operations, A = H(f) (Corollary 16.25, p. 492). Lenstra's thesis (1984) treats the same
material; its scanned copy is not readable here.

Item 10.9 is Mignotte–Ştefănescu, §4.1.1, pp. 241–242, with Theorem 4.1.1 (Kronecker), p. 242,
and Edwards, Essay 1.4, Theorem 1, pp. 13–14 (divisors of a polynomial with integer coefficients
in any number of indeterminates, by interpolation at points where the polynomial does not
vanish).

Item 10.10 is Winkler, §5.4, Theorems 5.4.1 and 5.4.2, p. 141, and Lemma 5.4.3 and
Theorem 5.4.5, p. 142, and Pohst–Zassenhaus, §5.4, Definition (4.6) and Lemmas (4.8) and (4.9),
p. 346, who attribute the method to van der Waerden and Trager. Edwards, Essay 1.7, pp. 31–32,
quotes Kronecker's 1881 description of the same reduction, with the substitution x ↦ z + uy.

### 11. Galois theory of polynomial equations

Stewart works with subfields of ℂ in Chapters 1–15 and with arbitrary fields from Chapter 16 on;
Escofier works with subfields of ℂ except in Chapters 14–16. Tignol treats the classical theory
of equations (Lagrange resolvents, cyclotomic equations, Abel–Ruffini, Galois) in historical
order; no locators are given because the local copy is not readable.

Item 11.1 is Lang, Chapter V, Theorem 3.1, p. 236 (uniqueness up to isomorphism over k, and
existence inside an algebraic closure), with Exercise V.8, p. 253 ([K : k] divides n!), together
with Roman, Theorem 2.9.1, p. 63, and Stewart, Definition 17.6 and Theorem 17.8, p. 196 (the
extension of an isomorphism σ is Lemma 9.5 and Theorem 9.6, pp. 130–131, which p. 196 carries
over to arbitrary fields). See also Bourbaki, V, §4, no. 2, Definition 2 and Proposition 4,
p. A.V.21; Escofier, §7.1, p. 107, and §7.7, p. 112; and Edwards, Essay 1.2, pp. 6–9, for
Kronecker's construction of a splitting field.

Item 11.2: the permutation representation, the divisibility of n! and the transitivity criterion
are Escofier, §§8.1.2 and 8.1.4, p. 120, Bourbaki, V, §10, no. 2, p. A.V.58 (orbits of
the Galois group are the root sets of the irreducible factors; f irreducible if and only if the
group is transitive), Prasolov, Theorem 5.2.6, p. 195, Stewart, Proposition 22.3, p. 268, Roman,
§7.1, p. 173, and Lang, Chapter VI, §2, p. 269. The fundamental theorem is Stewart, Theorem 12.2,
p. 151 (subfields of ℂ), and Theorem 17.23, p. 202 (arbitrary fields), Lang, Chapter VI, Theorem
1.1, p. 262, Escofier, §8.5, p. 126, and Prasolov, Theorem 5.2.4, p. 194.

Item 11.3 is Stewart, Definition 22.6 and Theorem 22.7, p. 271, Bourbaki, V, §10, no. 2,
Example 6, p. A.V.60, and Roman, Theorem 7.4.1, p. 181, whose part 3) records the failure in
characteristic 2. For monic irreducible f ∈ ℤ[x] it is Prasolov, Theorem 5.4.1, p. 212, and
Escofier, §16.2.6, p. 266. The sources define the discriminant of a monic polynomial as
∏_{i<j}(αᵢ − αⱼ)²; the factor lc(f)^{2n−2} does not affect whether it is a square.

Item 11.4: Cardano's formula is Stewart, §1.4, pp. 25–26 (formula (1.8)), and its derivation by
Lagrange resolvents is Escofier, §10.7, pp. 184–186. The Galois group of a cubic, with the two
examples, is Lang, Chapter VI, §2, Example 2, p. 270 (char k ≠ 2, 3, discriminant −4a³ − 27b²).
See also Stewart, Proposition 22.4, p. 270, and Examples 22.5, p. 271 (over ℚ), and Roman,
Theorem 7.5.2, p. 184.

Item 11.5: the classification is Roman, Theorem 7.5.4, p. 190, and Stewart, Exercise 22.7,
pp. 275–276, both for char F ≠ 2, 3 and stated for the reduced quartic; the transitive subgroups
of S₄ are Stewart, Exercise 22.6, p. 275, Roman, pp. 185–186, and Escofier, §16.2.5,
pp. 264–265. Roman and Escofier use the resolvent with roots (α₁ + α₂)(α₃ + α₄), …, which equal
b − θ₁, …, so their cubic is obtained from R by x ↦ b − x and has the same splitting field;
Escofier, §10.8, pp. 186–187, gives its coefficients 2p, p² − 4r, −q² for the reduced quartic,
which yield the form in (a). Ferrari's method is Stewart, §1.4, pp. 28–29 (resolvent cubic
(1.12) for the reduced quartic), and §18.5, pp. 214–217. The classification also holds in
characteristic 3 (Kappe–Warren, Amer. Math. Monthly 96 (1989)), but no local reference covers
that case. The five examples were checked with PARI/GP.

Item 11.6: (a) and (b) are Lang, Chapter VI, Theorem 6.2, p. 289, Escofier, §10.2,
p. 179, and §10.5, p. 182, Roman, Theorem 12.1.1, p. 262, and Prasolov, Theorems 5.2.9 and
5.2.10, p. 197; Stewart, Theorem 18.19, p. 212, treats prime degree. (c) is Escofier, §10.6,
p. 183 (properties 1)–5) of Lagrange resolvents). (d) is Lang, Chapter VI, Theorems 8.1, p. 294,
and 8.2, p. 295, and Bourbaki, V, §11, no. 8, Lemma 5, p. A.V.88, and Theorem 4, p. A.V.89; see
also Roman, §15.3, pp. 312–316.

Item 11.7 is Stewart, Theorem 15.8, p. 176, and Theorem 18.21, p. 214, with Theorem 14.7, p. 164
(Aₙ simple for n ≥ 5) and Corollary 14.8, p. 166; Escofier, §12.1.2, p. 208,
§12.2, p. 209, and §12.4, p. 210, with §11.6.1, p. 198; Prasolov,
Theorems 5.3.2 and 5.3.3, p. 201; and Roman, Theorem 13.5.1, p. 276. Lang, Chapter VI, Theorem
7.2, p. 292, gives the version for separable extensions in arbitrary characteristic, where
Artin–Schreier steps are admitted besides radicals.

Item 11.8: the general polynomial is Stewart, Lemma 18.13 and Theorem 18.15, p. 210, and Theorem
18.16, p. 211; Lang, Chapter VI, §2, Example 4, p. 272; Bourbaki, V, §10, no. 2, Example 5,
p. A.V.59; Roman, Theorem 7.2.3, p. 176, and Corollary 13.7.4, p. 282; Escofier, §12.5.4,
p. 211; and Edwards, Essay 2.4, p. 56. The prime-degree criterion is Stewart, Lemma 15.9,
p. 176, Lang, Chapter VI, §2, Example 6, p. 273 (x⁵ − 4x + 2), and Prasolov, Theorem 5.2.8,
p. 196; the examples x⁵ − 6x + 3 and x⁵ − 10x + 5 are Stewart, Theorem 15.10, p. 177, and
Escofier, §12.3, pp. 209–210. The three Galois groups were checked with PARI/GP.

Item 11.9: (a) is Lang, Chapter V, Theorem 5.4, p. 246, Roman, Theorem 9.5.1, p. 215, and
Escofier, §14.8.1, p. 233; the cycle type of the Frobenius is Pohst–Zassenhaus,
Proposition (9.40), p. 128, and Prasolov, Theorem 5.4.5 b) and c), p. 217. (b) is Lang, Chapter
VI, §2, Example 7, p. 274, proved as Chapter VII, Theorem 2.9, p. 345, Prasolov, Theorem 5.4.5,
p. 217 (for irreducible f), with the example x⁵ − x − 1 on p. 218, and the van der Waerden
criterion in Pohst–Zassenhaus, pp. 129–130. (c) is stated without proof in Prasolov, p. 218,
and Pohst–Zassenhaus, p. 130 (as a consequence of Chebotarev's theorem).

Item 11.10: (a) is Lang, Chapter VI, §3, p. 277 (the embedding into (ℤ/nℤ)^×), and Theorem 3.1,
p. 278, Bourbaki, V, §11, Theorem 2, p. A.V.84, Escofier, §9.5, p. 156, Stewart,
Theorems 21.9, p. 256, and 21.10, p. 257, Roman, Theorem 11.2.7, p. 246, and Prasolov, Theorem
5.2.9 c), p. 197. (b) is Stewart, Theorem 20.13, p. 234; the criterion that constructible
numbers lie in towers of quadratic extensions is Escofier, §5.5, p. 83, and §5.7,
p. 85.

### 12. Polynomials in several variables: monomial orders and Gröbner bases

Item 12.1 is Lang, Ch. IV, Theorem 4.1, p. 186, Benson, Theorem 1.2.4, p. 4 (with Lemma 1.2.3:
Noetherian if and only if every ideal is finitely generated), and Becker–Weispfenning,
Theorem 4.6, p. 145. The case of a polynomial ring over a field is Cox–Little–O'Shea IVA, §2.5,
Theorem 4, p. 77, von zur Gathen–Gerhard, Theorem 21.23 and Corollary 21.24 (ascending chain
condition), p. 604, and Prasolov, Theorem 6.1.2, p. 220.

Item 12.2: the definition of a monomial order and of lex, grlex and grevlex is Cox–Little–O'Shea
IVA, §2.2, Definition 1, p. 55, Definition 3, p. 56, and Definitions 5 and 6, p. 58, and von zur
Gathen–Gerhard, Definition 21.4, p. 596, with Theorem 21.6, p. 597 (the three orders are monomial
orders and coincide for n = 1) and Lemma 21.8, p. 598 (mdeg(fg) = mdeg(f) + mdeg(g)). Dickson's
lemma is Cox–Little–O'Shea IVA, §2.4, Theorem 5, p. 72, with Corollary 6, p. 73 (well-order if
and only if α ≥ 0), von zur Gathen–Gerhard, Theorem 21.18, p. 602, and Corollary 21.20, p. 603,
Becker–Weispfenning, Corollary 4.48, p. 163, and Sturmfels, Lemma 1.2.2 and Corollary 1.2.3,
p. 11. Membership in monomial ideals is von zur Gathen–Gerhard, Lemmas 21.15 and 21.16, p. 601.

Item 12.3 is Cox–Little–O'Shea IVA, §2.3, Theorem 3, p. 64, with the two divisions of
x²y + xy² + y² on pp. 65–67 and Example 5, p. 68 (xy² − x lies in the ideal although one
remainder is nonzero), and von zur Gathen–Gerhard, Algorithm 21.11, p. 599, Theorem 21.12,
p. 600, and Example 21.10, pp. 599–600. The remainders in the item were recomputed.

Item 12.4 is Cox–Little–O'Shea IVA, §2.5, Definition 5 and Corollary 6, p. 78, §2.6,
Proposition 1, p. 83, and Corollary 2, p. 84, together with von zur Gathen–Gerhard,
Definition 21.25, p. 604, and Corollary 21.26, Lemma 21.27 and Theorem 21.28, p. 605, and
Becker–Weispfenning, Definition 5.37, p. 207, Theorem 5.41, p. 208, and Corollary 6.16, p. 257
(I = K[X] if and only if a Gröbner basis contains a constant). The basis of standard monomials is
Sturmfels, Theorem 1.2.6, p. 11, and Cox–Little–O'Shea IVA, §5.3, Propositions 1 and 4, pp. 248
and 250. See also Sturmfels, Theorem 1.2.4, p. 11, and Prasolov, Theorems 6.2.2 and 6.2.3,
pp. 235–236.

Item 12.5: the S-polynomial is Cox–Little–O'Shea IVA, §2.6, Definition 4, pp. 84–85, and
Buchberger's criterion and algorithm are §2.6, Theorem 6, p. 86, and §2.7, Theorem 2, p. 91. See
also von zur Gathen–Gerhard, Definition 21.29, p. 606, Theorem 21.31, p. 607, and Theorem 21.34,
p. 610, Becker–Weispfenning, Definition 5.46 and Theorem 5.48, p. 211, Theorem 5.53, p. 213,
and Lemma 5.66 (Buchberger's first criterion), p. 222, and Prasolov, Theorem 6.2.5, p. 237. The
example is the running example of Cox–Little–O'Shea IVA, §§2.5–2.7: the generators are not a
Gröbner basis (p. 78), and the minimal Gröbner basis x², xy, y² − (1/2)x is obtained on p. 93;
it was recomputed.

Item 12.6 is Cox–Little–O'Shea IVA, §2.7, Definition 4 and Theorem 5, p. 93 (with the remark
there that minimal Gröbner bases share their leading terms), von zur Gathen–Gerhard,
Definition 21.37 and Theorem 21.38, p. 611, Becker–Weispfenning, Theorem 5.43, p. 209, and
Prasolov, Theorems 6.2.6 and 6.2.7, p. 240.

Item 12.7: the elimination theorem is Cox–Little–O'Shea IVA, §3.1, Theorem 2, p. 122, and, for an
arbitrary elimination order, Becker–Weispfenning, Proposition 6.15, p. 257. The extension theorem
is Cox–Little–O'Shea IVA, §3.1, Theorem 3, p. 125 (over ℂ), and §3.5, Theorem 3, p. 159 (any
algebraically closed field); the example xy = 1, xz = 1 is on p. 124. Implicitization by
elimination is von zur Gathen–Gerhard, §21.6, Example 21.39, p. 614.

Item 12.8 is Cox–Little–O'Shea IVA, §9.3, Proposition 9, p. 492 (I and ⟨LT(I)⟩ have the same
Hilbert function, for every monomial order), Definition 10 and Theorem 11 (the dimension theorem),
p. 493, with the affine versions Proposition 4, p. 488, and Theorem 8, p. 491. The existence of
the Hilbert polynomial, of degree at most n, for a finitely generated graded module over
K[x₀, …, xₙ] is Prasolov, Theorem 6.1.6, p. 225. In Cox–Little–O'Shea the dimension of a variety
is defined as the degree of its Hilbert polynomial, and its agreement with the transcendence
degree of the coordinate ring is §9.5, Theorem 2, p. 507 (affine case). The Hilbert function of
the twisted cubic was recomputed.

Item 12.9: the upper bound is quoted in von zur Gathen–Gerhard, Notes 21.7, pp. 616–617
(formula (13), Mayr and Ritscher 2010), together with Hermann's doubly exponential bound for
ideal membership and the EXPSPACE-completeness of computing reduced Gröbner bases
(Theorem 21.40, p. 616). The Mayr–Meyer examples are Mora II, p. 108 (G = δ^(2^(ν−1)), D = δ + 2,
n = 10ν + 2), and §38.4, pp. 735ff. Mishra, Bibliographic Notes, pp. 131–132, lists the upper
bound 2(2d)^(2^(n−1)) of Masser and Wüstholz for ideal membership and the Mayr–Meyer lower bound
d^(2^(n′)) with n′ ≈ n/10. Becker–Weispfenning, Appendix, pp. 513–514, surveys the bounds of
Möller–Mora, Giusti and Huynh. None of these sources proves the bounds.

### 13. The Nullstellensatz, Bézout's theorem and the polynomial method

Item 13.1 is Lang, Ch. IX, Theorem 1.4, p. 379 (a proper ideal of k[X] has a zero in the algebraic
closure), and Becker–Weispfenning, Proposition 7.53, p. 321 (zero in Lⁿ for any algebraically
closed L ⊇ K). The algebraically closed case is Cox–Little–O'Shea IVA, §4.1, Theorem 1, p. 177,
and Prasolov, Theorem 6.1.4, p. 221 (over ℂ, in the form g₁f₁ + ⋯ + gᵣfᵣ = 1). The description of
the maximal ideals is Cox–Little–O'Shea IVA, §4.5, Theorem 11, p. 210, and the Gröbner test is
Becker–Weispfenning, Corollary 6.16, p. 257.

Item 13.2 is Becker–Weispfenning, Theorem 7.40, p. 312 (K any field, zeros in an algebraically
closed extension L), Lang, Ch. IX, Theorem 1.5, p. 380, Cox–Little–O'Shea IVA, §4.2, Theorem 6
(strong Nullstellensatz), and Theorem 7 (ideal–variety correspondence), p. 183, and Prasolov,
Theorem 6.1.3, p. 221 (over ℂ). See also von zur Gathen–Gerhard, Notes 21.7, p. 617.

Item 13.3 is Cox–Little–O'Shea IVA, §4.2, Proposition 8, p. 184 (arbitrary field), with the
Rabinowitsch trick in the proofs of Lang, Ch. IX, Theorem 1.5, p. 380, and Prasolov,
Theorem 6.1.3, p. 223. The algorithmic form is Becker–Weispfenning, Corollary 6.41, p. 268. The
examples were recomputed.

Item 13.4 is Cox–Little–O'Shea IVA, §5.3, Theorem 6 (finiteness theorem), p. 251, which proves
(i)–(iv) equivalent and implying finiteness of V(I) ⊆ kⁿ, with equivalence for k algebraically
closed; Proposition 7, p. 253 (the bound #V(I) ≤ dim, with equality for I radical and k
algebraically closed), and Exercise 12, p. 257 (the converse). Becker–Weispfenning, Theorem 6.54,
p. 274, and Lemma 6.50, p. 272, give (i), (iii) and (iv). Cox–Little–O'Shea UAG, Ch. 2,
Theorem (2.10), p. 43, is the counting statement over ℂ. Zeros in the algebraic closure are
counted because a Gröbner basis over F is one over F̄, so dim_F F[x]/I does not change under
extension of the field; this remark is not stated in the sources. The examples were recomputed.

Item 13.5 is Cox–Little–O'Shea UAG, Ch. 4, Definition (2.1), p. 146, Theorem (2.2), p. 148, and
Corollary (2.5), p. 150, with the characteristic polynomial in Proposition (2.7), p. 150, and the
eigenvalue theorem in Ch. 2, Theorem (4.5), p. 59.

Item 13.6 is Cox–Little–O'Shea IVA, §8.7, Theorem 7, p. 456 (at most mn points), Definition 8,
p. 458, and Theorem 10 (Bezout's theorem), p. 459, stated over ℂ for the reduced equations of the
curves, with the intersection multiplicity defined through the resultant Res(f, g, z) after a
generic change of coordinates. That this agrees with the local definition used here, and the
version for non-reduced f and g, were not located in the local references. The affine bound
follows from the projective one; the example was recomputed.

Item 13.7 is Cox–Little–O'Shea UAG, Ch. 3, Theorem (5.5) (Bézout's theorem), p. 115, stated over
ℂ, with the notion of solutions at ∞ explained on pp. 114–115. The example was recomputed.

Item 13.8 is von zur Gathen–Gerhard, Lemma 6.44, p. 176 (R an integral domain, total degree at
most d); the notes there credit the probabilistic use to DeMillo–Lipton, Schwartz and Zippel. The
sharpness example and the counterexample over ℤ/6 were checked by computation.

Item 13.9 (Alon, 1999) was not located in the local references; the statement follows N. Alon,
"Combinatorial Nullstellensatz", Combin. Probab. Comput. 8 (1999), Theorems 1.1 and 1.2. Part
(ii) was checked by computation on random instances over 𝔽₇.

### 14. Invariants of finite groups

Cox–Little–O'Shea IVA, Chapter 7, and Sturmfels, Chapter 2, work over a field of characteristic
0 (Sturmfels over ℂ); Benson works over an arbitrary field and treats the case of characteristic
coprime to |G| separately. Cox–Little–O'Shea call f invariant when f(A·x) = f(x), as here;
Benson lets G act on the symmetric algebra K[V] of the dual of V. Benson's pseudoreflections are
the elements fixing a hyperplane pointwise; Sturmfels says "reflection".

Item 14.1: the Reynolds operator and its properties are Cox–Little–O'Shea IVA, §7.3,
Definition 2 and Proposition 3, p. 365, and Sturmfels, Proposition 2.1.2, p. 26 (including the
module property (c)); in Benson the operator is the projection (1/|G|)Tr on p. 9, for |G|
invertible. The integrality argument is Sturmfels, Proposition 2.1.1, p. 25, and Benson,
proof of Theorem 1.3.1, p. 5. Invariance of the homogeneous components is Cox–Little–O'Shea IVA,
§7.2, Proposition 10, p. 359.

Item 14.2 is Benson, Theorem 1.3.1 (Hilbert–Noether), p. 5, and Corollary 1.3.2, p. 5, for an
arbitrary field. In characteristic 0 see Sturmfels, Theorem 2.1.3 (Hilbert's finiteness
theorem), p. 26, and Cox–Little–O'Shea IVA, §7.3, Theorem 5, p. 366.

Item 14.3 is Cox–Little–O'Shea IVA, §7.3, Theorem 5, p. 366, Sturmfels, Theorem 2.1.4 (Noether's
degree bound, with the count of generators), p. 27, and Benson, §1.5, p. 9, and Corollary 1.5.3,
p. 10, all in characteristic 0. The extension to |G| invertible in K (Fleischmann, Fogarty) is
Derksen–Kemper, Corollary 3.2.4, p. 76, and the failure of the bound in the modular case is their
example on p. 78. The cyclic example was checked by computation.

Item 14.4 is Sturmfels, Theorem 2.2.1 (Molien), p. 29, and Benson, Theorem 2.5.2, p. 22
(characteristic 0). The Laurent expansion at t = 1 is Sturmfels, Lemma 2.4.4, p. 47. The two
Molien series, and the expansion for the dihedral group of order 8, were recomputed; the cyclic
group of order 4 is Sturmfels, Example 1.3.2, p. 15, and Example 2.2.4, p. 31.

Item 14.5 is Cox–Little–O'Shea IVA, §7.4, Theorem 10, pp. 378–379, with the ideal of relations
in Propositions 2 and 3, p. 374; Cox–Little–O'Shea assume characteristic 0 in Chapter 7, but the
statement and its proof by elimination and extension do not use it.

Item 14.6 is Benson, Theorem 7.2.1, p. 83 (all five conditions equivalent in characteristic coprime
to the order of G, and the number of pseudoreflections equals Σ(dᵢ − 1)), with the evaluation |G| =
d₁⋯dₙ in its proof, p. 85, and Sturmfels, Theorem 2.4.1 (Shephard–Todd–Chevalley), p. 44, and
Corollary 2.4.5, p. 48 (|G| = d₁⋯dₙ and r = d₁ + ⋯ + dₙ − n, over ℂ). The examples were checked by
computing Molien series and counting reflections.

Item 14.7: that K[x]^G is Cohen–Macaulay for |G| invertible is Benson, Theorem 4.3.6
(Hochster–Eagon), p. 51, with the equivalence to freeness over a homogeneous system of parameters
in Theorem 4.3.5, p. 51, and graded Noether normalization in Theorem 2.2.7, p. 17. Over ℂ see
Sturmfels, Theorem 2.3.1, p. 38, Theorem 2.3.5, p. 40, and Proposition 2.3.6, p. 41 (the number
and degrees of the secondary invariants). The example is Sturmfels, Example 1.3.2, p. 15.

Item 14.8: Hilbert's finiteness theorem is Sturmfels, Theorem 4.3.1, p. 155, and Corollary 4.4.1,
p. 162, and Olver, Theorem 2.42, p. 40, with Gordan's theorem for binary forms and the lists of
fundamental invariants of the quadratic, cubic and quartic on p. 39 (Definition 2.41). Benson,
Theorem 1.6.3, p. 12, proves finite generation for linearly reductive groups. The Cayley–Sylvester
count and Hermite reciprocity are Sturmfels, Corollaries 4.2.8 and 4.2.9, p. 153; the resulting
Hilbert series 1/(1 − t²), 1/(1 − t⁴) and 1/((1 − t²)(1 − t³)) for d = 2, 3, 4 were checked by
computation. Olver states invariants of GL(2) with a weight; these are the SL(2)-invariants used
here.

### 15. Positive polynomials and sums of squares

Item 15.1 is Marshall, Proposition 1.2.1, p. 4 (stated over ℝ; the proof by the two-squares
identity works over every real closed field), and Prasolov, §7.1.1, p. 243. That sums of
squares in R[x] and R(x) are sums of two squares is Bochnak–Coste–Roy, Example 6.4.2, p. 114
(Pythagoras number 2); the factorization used is Basu–Pollack–Roy, Proposition 2.19, p. 40.

Item 15.2 is Bochnak–Coste–Roy, Notation 6.3.1 and Remark 6.3.2 (sums of squares of forms),
p. 111, Proposition 6.3.3 (n ≤ 2 or degree 2), pp. 111–112, Proposition 6.3.4 (ternary
quartics), pp. 112–113, Proposition 6.3.6, pp. 113–114, and Theorem 6.3.7, p. 114, all over a
real closed field, and Marshall, Theorem 1.2.6, pp. 7–8, with Proposition 1.2.4, p. 7
(homogenization preserves psd and sos for even degree). Marshall's notation is P_{d,n} with the
degree first; Bochnak–Coste–Roy write P_{n,m} with m the degree. That a psd ternary quartic is a
sum of three squares is Prasolov, Theorem 7.1.8 (Hilbert), p. 253, stated for the
dehomogenized quartic p₄(x, y) over ℝ, with the quadratic case on the same page; Bochnak–Coste–
Roy and Marshall prove only that it is a sum of squares.

Item 15.3: the Motzkin polynomial is Marshall, Proposition 1.2.2, p. 5, with Remarks 1.2.3,
pp. 5–6 (zeros at (±1, ±1); the Robinson, Choi–Lam and Schmüdgen examples; the expression as a
sum of four squares of rational functions, p. 6), and Prasolov, Example 7.1.1, p. 244, where it
is written x²y²(x² + y² − 3) + 1. The homogenized Motzkin form and the Choi–Lam form are
Bochnak–Coste–Roy, Proposition 6.3.6, pp. 113–114, and Marshall, proof of Theorem 1.2.6,
pp. 7–8, which also give the multiplication by powers of a variable. Robinson's polynomial is
Prasolov, Example 7.1.2, pp. 244–245, in the dehomogenized form
x²(x² − 1)² + y²(y² − 1)² − (x² − 1)(y² − 1)(x² + y² − 1), whose homogenization is the form
of item 15.3.

Item 15.4 is Bochnak–Coste–Roy, Theorem 6.1.1, p. 103 (real closed field), Theorem 6.1.3,
p. 104 (subfield F with positive coefficients), Corollary 6.1.6, pp. 104–105 (F ⊆ ℝ,
nonnegativity on Fⁿ suffices), with Example 6.1.7, p. 105 (density is needed), and Remark
6.1.10, p. 106 (rational functions); Prestel–Delzell, Theorem 2.1.12, p. 36; Prasolov,
Theorem 7.2.10, p. 268, and Theorem 7.2.11 with its Corollary (the case of ℚ), p. 269; and
Marshall, 1.4.1, pp. 11–13.

Item 15.5 is Bochnak–Coste–Roy, Theorem 6.4.18 (Pfister), p. 121 (for an irreducible real
algebraic set of dimension n; the case V = Rⁿ is the statement here), Corollary 6.4.19 and
Remark 6.4.20, p. 121 (bounds n + 1 ≤ p ≤ 2ⁿ, and p(R(x, y)) = 4 by Cassels–Ellison–Pfister),
Corollary 6.4.13, p. 118 (products of sums of 2ⁿ squares), and Corollary 6.4.8, p. 117 (the
polynomial 1 + x₁² + ⋯ + xₙ²); Prestel–Delzell, Theorem 3.4.8, p. 69, with the preceding remark
on sums of 2ⁿ squares; Prasolov, Theorem 7.3.4, p. 275 (every n-fold Pfister form represents
every sum of squares), and Theorem 7.1.6, p. 251.

Item 15.6 is Marshall, Positivstellensatz 2.2.1, p. 25, with Notes 2.2.2, p. 26 (validity over
any real closed field; Hilbert's 17th problem from part (2)); Bochnak–Coste–Roy, Theorem 4.4.2
(general form) and Corollary 4.4.3 (for an algebraic set V; V = Rⁿ here), p. 92; and Prestel–
Delzell, Positivstellensatz 4.2.10 and Theorem 4.2.11, p. 90. Marshall, p. 25, and Prestel–
Delzell, pp. 109–110 (historical comments), discuss the attribution to Krivine and Stengle.

Item 15.7: the Artin–Lang homomorphism theorem is Bochnak–Coste–Roy, Proposition 4.1.1, p. 83,
and Theorem 4.1.2, p. 84, and Prasolov, Theorem 7.2.9, p. 266. The real Nullstellensatz is
Bochnak–Coste–Roy, Definition 4.1.3 and Theorem 4.1.4, p. 84, Proposition 4.1.7 (real
radical), p. 85, and Corollary 4.1.8, p. 86; Marshall, Notes 2.2.2(vi), p. 26; Prestel–Delzell,
Real Nullstellensatz 4.2.12, p. 90; and Prasolov, Theorem 7.2.12 (Risler), p. 270.

Item 15.8 is Marshall, Theorem 6.1.1 (Wörmann: T_S archimedean if and only if K_S compact),
p. 87, and Corollary 6.1.2 (Schmüdgen) with the following Note (f ≥ 0 gives f + ε ∈ T_S),
p. 88, and Prestel–Delzell, Theorem 5.1.17, p. 118, and Theorem 5.2.9 (Schmüdgen), p. 123,
with Example 5.2.10, p. 123 (the simplex).

Item 15.9 is Marshall, Theorem 5.6.1, p. 83 (Jacobi's form of Putinar's theorem; the remark on
p. 83 that adding N − Σxᵢ² to S makes M_S archimedean when K_S is compact), and Example 7.3.1
(Jacobi–Prestel), p. 103 (K_S compact, M_S not archimedean), and Prestel–Delzell, Definition
5.1.11, p. 116, Corollary 5.1.14, p. 117, and Theorem 5.3.8, p. 129.

Item 15.10 is Prestel–Delzell, Exercise 5.5.8 (Pólya's theorem), p. 136, where all
coefficients of degree d + N are asserted to be positive, and Marshall, Theorem 5.5.1, p. 81,
which states only that the coefficients are nonnegative.

### 16. Arithmetic of integer polynomials

Item 16.1 is Pólya–Szegő, Part VIII, Problems 84–87, p. 129 (the binomial basis, m!P ∈ Z[x], and
integer values at m + 1 consecutive integers), and Prasolov, Theorem 3.2.1, p. 85 (integer values
at n, n + 1, …, n + k), and Theorem 3.2.2, p. 86 (an integer-valued rational function is a
polynomial). The fixed divisor, its equality with gcd(c_0, …, c_m), and its divisibility of m! for
primitive f ∈ Z[x] were not located as separate statements in the local references; the first
two follow from the binomial-basis description.

Item 16.2 is Pólya–Szegő, Part VIII, Problem 108, p. 131 (Schur's theorem), and Prasolov,
Theorem 5.1.6, p. 190, whose case n = 1 is Schur's theorem and whose general case gives
infinitely many common prime divisors of f_1, …, f_n. Prasolov prints the conclusion with a union
of the sets of prime divisors; the proof on p. 191 establishes it for the intersection, as stated
above. The example x^6 − 11x^4 + 36x^2 − 36 is Pólya–Szegő, Problems 101–102, p. 131. The
assertion for polynomials with a rational root is a direct consequence of the definition and was
not located as a separate statement.

Item 16.3 is Brunault–Zudilin, definition (1.3) and Proposition 1.5, p. 7, Jensen's formula as
Proposition 1.4, p. 6, and multiplicativity on p. 8; Mignotte (1992), §4.3, p. 149, with
Proposition 4.4 and the integral formula on p. 153; Mignotte–Ştefănescu, definition and
Lemma 2.1.3 (Jensen), p. 79; Prasolov, §4.2, pp. 142–144 (definition, multiplicativity and the
integral formula); and Schinzel, §3.4, Lemma 1, p. 223, Definition 14, p. 224, and Corollary 5,
p. 225. The invariance M(f*) = M(f) follows from the integral formula (|f*(z)| = |f(z)|
on |z| = 1) and was not located as a separate statement. The minimal polynomial convention for M(α)
is Brunault–Zudilin, p. 1.

Item 16.4 is Mignotte (1992), Theorem 4.3 (Gonçalves) and the Corollary (Landau), p. 152, and
§4.4, p. 158 (|c_j| ≤ (d choose j) M and L ≤ 2^d M); Mignotte–Ştefănescu, Proposition 2.1.4
(Gonçalves) and Corollary 2.1.5 (Landau), p. 80; Brunault–Zudilin, Lemmas 1.6 and 1.7, p. 8;
Prasolov, Theorem 4.2.1, p. 142 (M/√(d+1) ≤ H ≤ 2^(d−1) M); von zur Gathen–Gerhard,
Theorem 6.31 (Landau), p. 165; and Schinzel, Corollary 6, p. 225.

Item 16.5 is Prasolov, Theorem 4.5.4, p. 175 (both forms of Kronecker's theorem), Brunault–Zudilin,
Proposition 1.1, p. 2, and the characterization of M = 1 on p. 8, and Borwein (2002), p. 15
(Kronecker's theorem) and p. 43 (monic integer polynomials of measure 1). The refinement of
Schinzel and Zassenhaus is Prasolov, Theorem 4.5.6, p. 176.

Item 16.6 is Brunault–Zudilin, Lemma 1.3 and Lehmer's polynomial with M = 1.17628081…, p. 5, and
Theorem 2.5 (Dobrowolski), p. 19, stated there for algebraic numbers of degree d not roots of
unity; and Borwein (2002), p. 16 (Lehmer's polynomial and lower bounds) and Problem P9, p. 17
(Lehmer's problem). Lehmer's problem is open; it is stated here as a question, not as a theorem.
The bound 1.17 < M < 1.18 is Mignotte–Ştefănescu, Exercise 106, p. 90.

Item 16.7 is Borwein (2002), p. 17 (Smyth's theorem for irreducible, non-reciprocal p with
p(0)p(1) ≠ 0), Brunault–Zudilin, Theorem 2.1, p. 14, and, in the general form, Schinzel,
Corollary 5, p. 407, with the notation J on p. 10 and Definition 28 of a reciprocal polynomial,
p. 391. Brunault–Zudilin define reciprocity by P = P*, under which their statement needs the
exception of x − 1 (and of x); Schinzel's definition (J F(1/x) = ±F) avoids it.

Item 16.8 is Brunault–Zudilin, §3.1, p. 30 (definition and multiplicativity), Proposition 3.1,
p. 31 (convergence). The analytic theory of this measure (Smyth's evaluation of m(1 + x + y),
Proposition 3.4, p. 36, and the limit theorem of Boyd and Lawton, Theorem 3.5, pp. 37–38) lies
outside the scope of the synopsis.

### 17. Composition and decomposition of polynomials

The principal source is Schinzel, Chapter 1, §§1.2–1.5, pp. 12–57, which works over an arbitrary
field k and writes ∂F for the degree. Rivlin treats Chebyshev polynomials over ℝ and Lidl–
Niederreiter treats Dickson polynomials over finite fields.

Item 17.1: the formula for the degree is implicit in Schinzel, Lemma 2, p. 18 ([k(x):k(F)] = ∂F)
together with the tower law, and the existence of complete decompositions and the normalization
by linear factors are used throughout Schinzel, §§1.2–1.3, pp. 18–23 (Definition 1 and
Corollaries 1–3, p. 20; Definition 2, p. 21). An explicit textbook statement of the degree and
leading-coefficient formula was not located in the local references; it is elementary.

Item 17.2: (a) is Roman, Theorem 2.4.5, p. 53, and, for polynomials, Schinzel, Lemma 2, p. 18.
(b) is Schinzel, Theorem 2 (Lüroth), p. 13, and Theorem 4, p. 16, and Roman, Theorem 4.4.1,
p. 105. (c) is Schinzel, Lemma 1, p. 18, Theorem 4, p. 16, and Corollary 3, p. 20 (F is
indecomposable if and only if k(x)/k(F) has no intermediate field).

Item 17.3: (a) is Schinzel, Theorem 7, p. 21 (Ritt's first theorem; equivalence of
decompositions is Definition 2, p. 21). (b) is Schinzel, Theorem 6, p. 20, with Example 3,
p. 21 (x⁴ + x² + x over 𝔽₂). Schinzel places α in 𝔽₄ with α² − α + 1 = 0, but comparing
coefficients requires α³ + α + 1 = 0, so α lies in 𝔽₈; the statement here uses 𝔽₈.
(c) is Schinzel, Theorem 5, p. 18 (Engstrom), with Examples 1–2, p. 19. The characteristic-p
identity is Schinzel, Example 4, p. 23, checked for p = 2, 3, 5.
Historical notes are Schinzel, p. 23, and Lidl–Niederreiter, notes to Chapter 7, pp. 384–385.

Item 17.4 is Schinzel, Theorem 8, p. 24, with Lemma 1, pp. 24–25 (sufficiency), and Theorem 9,
p. 50. Schinzel's Example 1, p. 50, offered for the necessity of G′H′ ≠ 0, is itself of the
normal form (i), with μ = x − a and ℓ₁ = x + a^p; the example given here is not from the local
references; Schinzel writes the conclusion as an
equivalence ⟨L₁ ∘ G, A ∘ L₂⟩ ∼ ⟨x^rP(x)^n, x^n⟩ of decompositions (Definition 2, p. 21), which
is unfolded here with the intermediate linear factors μ, ν. The notes on p. 51 attribute the
present form to Zannier (1993). The two identities were checked symbolically.

Item 17.5: the definition is Rivlin, (1.2), p. 1; (b) is (1.10)–(1.11), pp. 3–4; parity is
(1.13), p. 5; (c) is Exercise 1.1.6, p. 5, and Prasolov, Theorem 3.4.3, p. 102; the recurrence
is §1.5.2, p. 39; (d) is Rivlin, p. 231, and Prasolov, p. 104; (e) is Rivlin, (5.32), p. 232,
and Prasolov, Corollary to Theorem 3.4.2, p. 102. Prasolov, §3.4, p. 100, introduces T_n via
cos nθ. All identities were checked symbolically for small n and p.

Item 17.6: (a) is Schinzel, Definition 3 and Corollary 1, p. 24, and Lidl–Niederreiter, (7.6),
p. 355; the relation with T_n is Lidl–Niederreiter, (7.7), p. 355. (b) is Schinzel, Corollary 2,
p. 24, and Lidl–Niederreiter, (7.8), p. 356. (c) is Lidl–Niederreiter, (7.10), p. 359, and was
checked by computer. For (d) see the guide to item 9.7; exceptional polynomials are
Lidl–Niederreiter, Definition 7.25 and Theorem 7.27, p. 363.

Item 17.7: (a) is Rivlin, Theorem 4.1 (Bertram), p. 193, and Theorem 4.2, p. 194 (stated for
real polynomials; the complex case was checked by computer for small degrees). (b) is Rivlin,
Theorem 4.4, pp. 195–196, with the definition of a chain on p. 194; Schinzel, p. 52, attributes
the chain theorem to Jacobsthal. (c) is Prasolov, Theorem 3.4.4, p. 103; Rivlin, p. 197,
discusses the work of Julia and Ritt. The sign conditions were checked directly.

Item 17.8 is Schinzel, Theorem 10, p. 52 (Fried), with Definition 4 and Corollary 1, p. 52
(tame polynomials; tameness holds when char k = 0 or char k > ∂f), the factorization of
D_n(x, a) − D_n(y, a) in Lemma 1, p. 52, and notes on p. 57. Schinzel's theorem covers all tame f;
the statement here restricts to the sufficient condition of Corollary 1. The examples were
checked symbolically. Schur's conjecture and Fried's theorem on polynomials that permute
infinitely many residue fields were not located in the local references beyond bibliographic
mentions.

Item 17.9 is von zur Gathen–Gerhard, Exercise 20.3 and Algorithm 20.4, pp. 581–582 (normal
decompositions with h(0) = 0, uniqueness when r is a unit, and the cost O(M(n) log r)), with the
attribution to Kozen and Landau (1989) on p. 576. The worked example of Exercise 20.3 (v) over
𝔽₅ was checked by computer.
