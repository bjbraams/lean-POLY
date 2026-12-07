# Principal gaps in the algebra of polynomials

This file belongs to the project *Polynomials*, which describes the algebraic
theory of polynomials expected of graduate students and beginning researchers
and compares it with the results proved in the Lean libraries Mathlib and
TauCeti. The [mathematical synopsis](SYNOPSIS.md) describes the subject in 151
numbered statements in 17 sections, with a reference guide to the
[bibliography](POLY-bib.md). The [coverage inventory](STRUCTURE.md) records
how far Mathlib and TauCeti cover those statements, with declarations, source
locations and hypotheses.

This catalogue selects **83 principal theorem statements and theorem
families** from the 151 synopsis statements for which Lean code would be a
genuine addition to the combined Mathlib and TauCeti core. The emphasis is
on the central theorems of each section, the results that organize its
theory, and the results that many others depend on. The catalogue does not
attempt to list every omitted lemma or every result in the reference books.

The comparison uses Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
(16 November 2026) and TauCeti at `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`
(19 November 2026), and rests on the coverage inventory, which was checked by
source inspection on 6 December 2026. Only completed proofs count as
library results; admissions, roadmap text and Mathlib's `Archive/` do not.
Library results are described here in words; [STRUCTURE.md](STRUCTURE.md)
gives the declaration names and full hypotheses.

Statements are selected principally for requiring substantial mathematical
work beyond the combined libraries. A missing named declaration, a routine
specialization, finite algebraic bookkeeping, or repackaging in a new
definition does not by itself qualify. Some central theorems that neither
library states are nevertheless selected although they follow from existing
results by a comparatively short argument; their assessments sketch that
argument. These are 1.8, 3.8, 4.10, 7.3, 9.2, 9.3, 10.6, 11.1, 11.4,
11.5, 11.6, 11.9, 12.5, 13.3, 14.6, 14.8, 15.1, 15.3, 16.1, 16.2, 16.5, 16.6,
17.6 and 17.9, in each case for the part delimited in the assessment. Entries
partly covered in the sense of [STRUCTURE.md](STRUCTURE.md) are selected when
the missing part is substantial, and their assessments say what is present.
The algorithms of sections 2, 3 and 10 are selected for the mathematical
statements on which they rest: what the algorithm computes and the identities
and inequalities that prove it correct. Running-time claims are recorded as
part of some statements, but neither library has a cost model, and the Lean
target is the mathematical content.

As in the synopsis, unless a statement says otherwise $R$ is a commutative ring with identity,
$D$ an integral domain, $F$ a field and $\overline F$ an algebraic closure of $F$; the degree
of the zero polynomial is $-\infty$, and roots are counted with multiplicity.

Numbers retain the synopsis provenance: **9.3** means statement 3 of section
9 of the synopsis. They are deliberately nonconsecutive. Statements have
occasionally been reformulated to stand alone, without dropping any
hypothesis of the synopsis statement; secondary conclusions are sometimes
omitted, and the assessment then delimits the selected gap. Each section
links to its part of the synopsis and of the coverage inventory; the
synopsis also supplies the reference guide. The **numbered assertions**, at
the scope specified in each assessment, are the selected gaps. Counts refer
to selected statements or families, not to independent theorems or
percentages of a subject.

The synopsis statements not selected are the covered statements 1.4, 1.5, 1.6,
1.7, 3.1, 3.4, 3.5, 5.8, 6.3, 6.5, 8.1, 8.2, 9.1, 11.2, 11.3, 12.1, 12.3,
13.8, 13.9 and 14.2; the partly covered statements 1.1, 1.2, 1.3, 1.9, 2.1,
2.3, 2.4, 2.5, 3.2, 3.3, 3.6, 4.2, 4.3, 4.4, 4.5, 4.6, 4.7, 4.9, 5.1, 5.2,
5.3, 6.1, 6.6, 6.8, 7.2, 7.5, 7.6, 8.3, 8.4, 8.7, 8.8, 9.4, 9.6, 9.9, 10.2,
10.9, 12.2, 12.4, 12.6, 13.1, 13.2, 14.1, 14.4, 14.5, 16.3, 16.4, 17.1 and
17.5, whose missing parts are short consequences of library results, routine
generalizations or repackaging; for 10.9, Kronecker's factorization method,
the missing part is a routine consequence of Lagrange interpolation and the
finiteness of divisor sets in $\mathbb Z$. The section paragraphs below say
for each of these what is missing and why it is short.

## Where the largest gaps lie

Of the 151 synopsis statements, 20 are covered and 83 partly covered by the
libraries together; the remaining 48 are not covered. The coverage is
uneven, and on the whole much denser than the subject's breadth suggests: the
foundations of the polynomial ring, unique factorization, resultants,
symmetric polynomials, cyclotomic polynomials, finite fields, Galois theory,
Gröbner bases and the invariants of finite groups all have substantial
footholds, often with the central theorem present and a refinement missing.
The large gaps are the theory of positive polynomials and sums of squares
(section 15), where no statement is even partly covered; the factorization
algorithms (section 10), where the mathematics behind distinct-degree and
equal-degree factorization, Berlekamp's algorithm, Hensel lifting and lattice
reduction is absent; the arithmetic of integer polynomials beyond the basic
Mahler-measure theory (section 16); the irreducibility criteria beyond
Eisenstein, Newton polygons and Capelli (section 5); composition and
decomposition (section 17); and, in several variables, Bézout's theorem and
the finiteness theorem for zero-dimensional systems. Mathlib contributes:

* the polynomial ring: polynomials in one and several variables with
  evaluation, degrees, the formal and Hasse derivatives, homogeneous
  components, Lagrange interpolation, division by monic polynomials,
  Euclidean structure over a field with Bézout's identity and the extended
  Euclidean algorithm, content and Gauss's lemma, unique factorization of
  $D[x]$ over a unique factorization domain, separability and perfect fields,
  and the Mason–Stothers theorem with the radical;
* resultants and discriminants: the Sylvester resultant with its Bézout
  identity, its vanishing criterion and its product formulas, and the
  discriminant with $\mathrm{Res}(f,f')$; elementary symmetric polynomials
  with Newton's identities and the fundamental theorem; Eisenstein's
  criterion, Selmer's theorem and Ljunggren's criterion;
* fields and arithmetic: cyclotomic polynomials with their irreducibility over
  $\mathbb Q$ and the Möbius formula; finite fields with their existence and
  uniqueness, the Frobenius and the Chevalley–Warning theorem; splitting
  fields, the fundamental theorem of Galois theory and the Galois group of a
  polynomial; real closed fields, sign variations and the inequality of
  Descartes' rule; the Mahler measure with Northcott's and Kronecker's
  theorems; Chebyshev and Dickson polynomials;
* several variables: monomial orders with division and Dickson's lemma, the
  Nullstellensatz, the Schwartz–Zippel lemma and the Combinatorial
  Nullstellensatz.

TauCeti adds:

* subresultants with their Bézout identity, gcd criterion and structure
  theorem, the resultant as a norm, the root-product formula and laws of the
  discriminant, Newton polygons with Dumas's theorem, Capelli's theorem, and
  monomial and Schur bases of the symmetric polynomials;
* real algebra over every ordered real closed field: real closures, Rolle's
  theorem, Sturm's theorem, Cauchy indices, Tarski queries and the
  Sturm–Tarski theorem, the extension of preorderings to orderings and Pfister
  forms;
* the cubic and quartic Galois groups, Kummer degrees, Dedekind's theorem and
  Chebotarev density; Henselian lifting of factorizations;
* Gröbner bases over commutative rings with Buchberger's criterion,
  completion, reduced bases, elimination and Hilbert functions, the weak
  Nullstellensatz and local intersection multiplicities; and the invariant
  theory of finite groups with the Reynolds operator, Noether's bound,
  Molien's formula and the Chevalley–Shephard–Todd theorem.

For local development the natural order follows the dependencies among the
gaps. The univariate foundations of sections 1–3 (Newton interpolation,
pseudo-division, the invariants of the extended Euclidean algorithm and the
squarefree decomposition) are used by the algorithms of section 10 and by
the resultant and subresultant material of section 4. The finite-field
statements of section 9, in particular the product formula for $x^{q^n}-x$,
underlie distinct-degree, equal-degree and Berlekamp factorization in
section 10. Real algebra (section 7) is the base for the positivity theory
of section 15, whose univariate theorem and Hilbert's theorem in the cases
$n=1$ and $d=2$ are the entry points. The Galois-theoretic gaps of section 11
need the cyclotomic and Kummer material already present, and the
decomposition theory of section 17 rests on Lüroth's theorem and on the
Galois correspondence. In several variables, Bézout's theorem (13.6, 13.7)
needs the multiplicities of 13.5 and the Hilbert polynomial of 12.8.

## 1. Polynomial rings, evaluation and interpolation

Mathlib supplies the universal property of polynomial rings, coefficient maps and the splitting off of a variable, degree bounds and the domain, nilpotent and unit criteria, the homogeneous decomposition and Euler's identity, formal, partial and Hasse derivatives with the product, chain, composition and Leibniz rules, the Taylor shift, the bound on roots over a domain and the identity principle on boxes with infinite sides, Lagrange interpolation with the barycentric form and the Vandermonde determinant, the Chinese remainder isomorphism and partial fractions; TauCeti adds the multivariate chain rule, homogeneity of divisors of homogeneous polynomials, the characteristic-$p$ vanishing of iterated derivatives, and Hermite interpolation. Items 1.4, 1.5, 1.6 and 1.7 are covered. Items 1.1, 1.2, 1.3, 1.8 and 1.9 are partly covered: the universal property, the degree and unit claims, the homogeneous decomposition and Euler's identity, Lagrange interpolation, the Chinese remainder isomorphism, Hermite interpolation and partial fractions are present. Missing are the kernel of evaluation at a general point of $R^n$, the degree equality under a regular leading coefficient, the scaling identity for homogeneity in $R[x_1,\ldots,x_n,t]$, the Newton form of the interpolant with divided differences, the degree-bounded Chinese remainder representative, and the vanishing of the polynomial part of a partial fraction decomposition when $\deg g<\deg f$. Apart from Newton's form, these are short consequences of library results: the kernel at $a$ is the translate of the kernel at $0$, the degree equality follows by comparing top coefficients when $\mathop{\mathrm{lc}}(f)$ is regular, the scaling identity is checked on monomials and its converse by comparing powers of $t$, the representative is the remainder modulo $m$ of a preimage under the Chinese remainder isomorphism, and the polynomial part vanishes by comparing degrees.

Sources: [mathematical synopsis](SYNOPSIS.md#1-polynomial-rings-evaluation-and-interpolation); [coverage inventory](STRUCTURE.md#1-polynomial-rings-evaluation-and-interpolation).

* **1.8. Lagrange and Newton interpolation.** Let $a_0,\ldots,a_n\in F$ be distinct and
  $b_0,\ldots,b_n\in F$, and let $f$ be the unique polynomial with $\deg f\le n$ and
  $f(a_i)=b_i$ for all $i$. Define the divided differences by $[a_i]=b_i$ and
  $[a_i,\ldots,a_{i+k}]=([a_{i+1},\ldots,a_{i+k}]-[a_i,\ldots,a_{i+k-1}])/(a_{i+k}-a_i)$.
  Then $f=\sum_{k=0}^n[a_0,\ldots,a_k]\prod_{j<k}(x-a_j)$ (Newton's form). Mathlib proves
  existence and uniqueness of the interpolant, the Lagrange and barycentric forms, and the
  Vandermonde determinant. The selected gap is Newton's form with the divided-difference
  recursion. A short argument: by induction on $n$, the interpolants $p$ on
  $a_0,\ldots,a_{n-1}$ and $q$ on $a_1,\ldots,a_n$ give the interpolant
  $f=((x-a_0)q-(x-a_n)p)/(a_n-a_0)$ on all nodes (check at each node and compare degrees);
  comparing leading coefficients gives that the coefficient of $x^n$ in $f$ satisfies the
  divided-difference recursion, and $f-p$ vanishes at $a_0,\ldots,a_{n-1}$ and has degree at
  most $n$, so $f=p+[a_0,\ldots,a_n]\prod_{j<n}(x-a_j)$.

## 2. Division, greatest common divisors and the Euclidean algorithm

Mathlib supplies division with remainder by monic polynomials over any commutative ring with uniqueness, the remainder and factor theorems, the power basis of $R[x]/(g)$, the Euclidean-domain and principal-ideal structure of $F[x]$ with monic generators, the correspondence of irreducible polynomials with maximal and prime ideals and with field quotients, gcd and lcm with Bézout's identity and the ideal identities, invariance of gcd and coprimality under field extension, the common-root criterion for coprimality, and the extended Euclidean algorithm as a function with its Bézout invariant; TauCeti adds degree-bounded Bézout coefficients for coprime inputs with uniqueness, the degree half of the common-factor criterion, and the identification of the last signed remainder with the gcd. Items 2.1, 2.3, 2.4 and 2.5 are partly covered: monic division, the ideal theory of $F[x]$, the gcd and lcm identities, and degree-bounded Bézout coefficients in the coprime case are present. Items 2.2 and 2.6 are not covered. Missing are pseudo-division, division by divisors with non-monic unit leading coefficient, the invertibility criterion in $F[x]/(f)$, the lcm degree formula, the gcd cofactors with degree bounds, the non-principality of $(x_1,\ldots,x_n)$ for $n\ge2$, the equivalence (i)–(iii) of item 2.4, and the invariants of the extended Euclidean algorithm. The missing parts of items 2.1, 2.3, 2.4 and 2.5 are short consequences of library results: division by a divisor with unit leading coefficient reduces to monic division by $\mathop{\mathrm{lc}}(g)^{-1}g$, the invertibility criterion is Bézout's identity in $F[x]/(f)$, a generator of $(x_1,\ldots,x_n)$ would divide the non-associate irreducibles $x_1$ and $x_2$ and so be a unit, the lcm degree formula is the degree of $\gcd\cdot\mathop{\mathrm{lcm}}\sim fg$, and the gcd cofactors come from the coprime case applied to $f/d$ and $g/d$.

Sources: [mathematical synopsis](SYNOPSIS.md#2-division-greatest-common-divisors-and-the-euclidean-algorithm); [coverage inventory](STRUCTURE.md#2-division-greatest-common-divisors-and-the-euclidean-algorithm).

* **2.2. Pseudo-division.** Let $R$ be a commutative ring, $f,g\in R[x]$ with $g\ne0$,
  $m=\deg g$, $n=\deg f$, $b=\mathop{\mathrm{lc}}(g)$ and $\delta=\max(n-m+1,0)$. There are
  $q,r\in R[x]$ with $b^\delta f=qg+r$ and $\deg r<m$; $q$ and $r$ are unique when $b$ is not a
  zero divisor; and over an integral domain every common divisor of $f$ and $g$ divides $r$.
  The libraries supply division by monic polynomials over any commutative ring and division
  over a field, but no pseudo-quotient or pseudo-remainder. The selected gap is the
  pseudo-division theorem with its uniqueness and divisibility clauses, the basic tool of
  subresultant theory over rings. The existence proof is the division loop in which each step
  multiplies by $b$ instead of dividing; uniqueness uses that a nonzero polynomial times $g$ has
  degree at least $m$ when $b$ is regular; the divisibility claim is immediate from
  $r=b^\delta f-qg$.

* **2.6. The extended Euclidean algorithm.** Let $f,g\in F[x]$ be nonzero with $n=\deg f\ge
  m=\deg g$. Put $r_0=f$, $r_1=g$, $(s_0,t_0)=(1,0)$, $(s_1,t_1)=(0,1)$, and for $i\ge1$ while
  $r_i\ne0$ let $q_i$ and $r_{i+1}$ be the quotient and remainder of $r_{i-1}$ on division by
  $r_i$, and $s_{i+1}=s_{i-1}-q_is_i$, $t_{i+1}=t_{i-1}-q_it_i$. Let $\ell$ be the index with
  $r_\ell\ne0=r_{\ell+1}$ and $n_i=\deg r_i$. Then $n_1>n_2>\cdots>n_\ell$, so $\ell\le m+1$;
  $r_\ell$ is a nonzero scalar multiple of $\gcd(f,g)$, and $\gcd(r_i,r_{i+1})=\gcd(f,g)$ for
  $0\le i\le\ell$. For all $i$, $s_if+t_ig=r_i$ and $s_it_{i+1}-t_is_{i+1}=(-1)^i$; $\deg
  s_i=m-n_{i-1}$ for $2\le i\le\ell+1$ and $\deg t_i=n-n_{i-1}$ for $1\le i\le\ell+1$. The
  algorithm uses $O(nm)$ arithmetic operations in $F$. Mathlib computes Bézout coefficients by
  its extended gcd and records the invariant $s_if+t_ig=r_i$ for its recursion, and TauCeti
  identifies the last entry of the signed remainder sequence with the gcd. The selected gap is
  the remainder and cofactor sequence of the statement with its degree, determinant and gcd
  invariants; these determine the degree-bounded Bézout coefficients of item 2.5
  ($s_\ell,t_\ell$ up to a scalar). The operation count is an algorithmic complement and may be
  formalized as a bound on the sum of the quotient degrees, $\sum_{i=1}^{\ell}(\deg
  q_i+1)=n-n_\ell+\ell\le n+m+1$, together with the cost of each division.

## 3. Unique factorization, content and multiple roots

Mathlib supplies unique factorization in $F[x]$ into a leading coefficient and monic irreducibles, primality of irreducibles, the irreducibility criteria over algebraically closed fields and in degrees $2$ and $3$, content and primitive part over GCD domains with Gauss's lemma, unique factorization of $D[x]$ and $D[x_1,\ldots,x_n]$, the derivative criteria for root multiplicity, the gcd criterion for multiple roots, vanishing derivatives and the Frobenius identities, separability and perfect fields, the Mason–Stothers theorem in terms of the degree of the radical, and Fermat's equation for polynomials with nonzero entries; TauCeti adds the Hasse-derivative characterization of multiplicity, the discriminant criterion for separability, and the separability of the radical over perfect fields. Items 3.1, 3.4 and 3.5 are covered. Items 3.2, 3.3, 3.6 and 3.8 are partly covered: Gauss's lemma, unique factorization over a unique factorization domain, the separability criteria, and the Mason–Stothers theorem with the radical are present. Item 3.7 is not covered. Missing are the rescaling form of Gauss's lemma, the classification of the prime elements of $D[x]$ and the content formula for the gcd, the characterization of separability through irreducible factors, the squarefree decomposition with Yun's algorithm, the Mason–Stothers bound by the number of distinct roots over imperfect fields, and Davenport's inequality. The missing parts of items 3.2, 3.3 and 3.6 are short consequences of library results: the rescaling follows by writing $g$ and $h$ as scalar multiples of primitive polynomials and applying Gauss's lemma, the prime elements are classified by Gauss's irreducibility criterion and the primality of irreducibles in a unique factorization domain, the gcd formula follows from the multiplicativity of content and primitive part, and the factor characterization of separability follows from the separability of products of pairwise coprime separable polynomials and the squarefreeness of separable polynomials.

Sources: [mathematical synopsis](SYNOPSIS.md#3-unique-factorization-content-and-multiple-roots); [coverage inventory](STRUCTURE.md#3-unique-factorization-content-and-multiple-roots).

* **3.7. Squarefree decomposition.** Every monic $f\in F[x]$ of degree $\ge1$ can be written
  uniquely as $f=g_1g_2^2\cdots g_m^m$ with $g_1,\ldots,g_m$ monic, squarefree and pairwise
  coprime and $g_m\ne1$; $g_i$ is the product of the monic irreducible factors of $f$ of
  multiplicity exactly $i$. If $\mathop{\mathrm{char}}F=0$ or $\mathop{\mathrm{char}}F>\deg f$,
  then $\gcd(f,f')=g_2g_3^2\cdots g_m^{m-1}$, the squarefree part of $f$ is
  $f/\gcd(f,f')=g_1\cdots g_m$, and Yun's algorithm computes the $g_i$ by gcds alone: with
  $u=\gcd(f,f')$, $v_1=f/u$, $w_1=f'/u$ and, for $i\ge1$, $g_i=\gcd(v_i,w_i-v_i')$,
  $v_{i+1}=v_i/g_i$, $w_{i+1}=(w_i-v_i')/g_i$, until $v_{m+1}=1$. The libraries supply
  normalized factorizations, squarefreeness, the radical, and in characteristic $0$ the roots of
  $\gcd(f,f')$ over a splitting field. The selected gap is existence and uniqueness of the
  decomposition, the formula for $\gcd(f,f')$ under this hypothesis, and the correctness of
  Yun's recursion (the invariants $v_i=g_i\cdots g_m$ and $w_i-v_i'=g_i\,(v_i/g_i)\,
  \sum_{j\ge i}(j-i)g_j'/g_j$, from which $g_i=\gcd(v_i,w_i-v_i')$ follows).

* **3.8. Mason–Stothers theorem.** Let $a,b,c\in F[x]$ be coprime with $a+b+c=0$, and assume
  that $a',b',c'$ are not all $0$. Then $\max(\deg a,\deg b,\deg c)\le n_0(abc)-1$, where
  $n_0(abc)$ is the number of distinct roots of $abc$ in $\overline F$. If $n\ne0$ in $F$ and
  $u,v,w\in F[x]$ are coprime and not all constant, then $u^n+v^n=w^n$ forces $n\le2$; and if
  $2,3\ne0$ in $F$ and $f,g\in F[x]$ are coprime and nonconstant, then
  $\deg(f^3-g^2)\ge\frac12\deg f+1$, with equality for $f=x^2+2$, $g=x^3+3x$ when $3\ne0$ in
  $F$ (Davenport's inequality). Mathlib proves the bound with
  $\deg\mathop{\mathrm{rad}}(abc)$ in place of $n_0(abc)$ for nonzero $a,b,c$, and Fermat's
  equation for nonzero $u,v,w$ and $n\ge3$ invertible in $F$; TauCeti shows that the radical
  is separable over a perfect field, so that its degree is $n_0$ there. The selected gap is the
  $n_0$ form over arbitrary fields and Davenport's inequality. A short argument: the
  hypotheses are preserved in $\overline F[x]$ (coprimality by invariance of the gcd,
  derivatives commute with the coefficient map), $a,b,c\ne0$ follows from coprimality and the
  derivative hypothesis, and over $\overline F$ the radical is $\prod(x-\alpha)$ over the
  distinct roots, so Mathlib's bound applied there is the $n_0$ form. For Davenport's
  inequality with $h=f^3-g^2\ne0$ (the case $h=0$ is excluded by coprimality and
  nonconstancy), apply the theorem to $f^3-g^2-h=0$: $f^3$, $g^2$, $h$ are coprime and
  $3\deg f=2\deg g$ when $\deg h<3\deg f$ (otherwise the bound is immediate), and
  $3\deg f\le n_0(f)+n_0(g)+n_0(h)-1\le\deg f+\tfrac32\deg f+\deg h-1$ gives the bound; the
  equality case is a computation.

## 4. Resultants, discriminants and subresultants

Mathlib supplies the Sylvester matrix and resultant with formal degree bounds over every commutative ring, with symmetry, multiplicativity, the values against linear factors, scaling, changes of formal degree, base change, the Bézout identity with degree bounds and its adjugate coefficients, the vanishing criterion over a field, the product formulas for a split first argument, the discriminant with $\mathrm{Res}(f,f')=(-1)^{m(m-1)/2}a_m\mathrm{Disc}(f)$, and the quadratic and cubic discriminants. TauCeti adds the resultant as a norm, specialization with dropping degrees, the root-product formula for the discriminant with its scaling and product laws and the multiple-root criterion, the discriminants of $x^n-a$ and $x^5+ax+b$, and subresultants with the Bézout identity, the gcd criterion and the structure theorem. Items 4.1–4.10 are all partly covered. Missing are the Bézoutian, the discriminant of a general trinomial, and the Extension Theorem for two polynomials; the remaining gaps of items 4.2–4.7 and 4.9 are short consequences of library results.

Sources: [mathematical synopsis](SYNOPSIS.md#4-resultants-discriminants-and-subresultants); [coverage inventory](STRUCTURE.md#4-resultants-discriminants-and-subresultants).

* **4.1. Sylvester matrix and resultant: the Bézoutian.** Let $f,g\in R[x]$ with
  $\deg f=\deg g=n\ge1$, and define the **Bézoutian** matrix $(c_{ij})_{0\le i,j<n}$ by
  $(f(x)g(y)-g(x)f(y))/(x-y)=\sum_{i,j}c_{ij}x^iy^j$. Then
  $\det(c_{ij})=(-1)^{n(n-1)/2}\mathrm{Res}(f,g)$. Mathlib defines the Sylvester matrix and
  the resultant and proves their algebraic rules; the Bézoutian is not defined. The selected
  gap is the definition and the determinant identity, which require a factorization of the
  Sylvester matrix through the Bézoutian (or a reduction to the split case with distinct
  roots, where both sides are computed by Vandermonde determinants).

* **4.8. Explicit discriminants: trinomials.** For $0<k<n$, $d=\gcd(n,k)$, $n=n_1d$, $k=k_1d$,
  $$\mathrm{Disc}(x^n+ax^k+b)=(-1)^{n(n-1)/2}\,b^{k-1}\bigl[n^{n_1}b^{n_1-k_1}
  +(-1)^{n_1+1}(n-k)^{n_1-k_1}k^{k_1}a^{n_1}\bigr]^d$$
  as an identity of integer polynomials in $a,b$; in particular
  $\mathrm{Disc}(x^n+ax+b)=(-1)^{n(n-1)/2}[n^nb^{n-1}+(-1)^{n+1}(n-1)^{n-1}a^n]$. Mathlib
  proves the quadratic and cubic formulas and TauCeti the case $x^5+ax+b$, each by a
  fixed-degree computation, and TauCeti the binomial formula for $x^n-a$ for every $n$. The
  selected gap is the formula for all $n$ and $k$ (Swan's formula), whose proof
  evaluates $\prod f'(\alpha_i)$ through $xf'(x)=nf(x)-(n-k)ax^k-nb$ at the roots.

* **4.10. Elimination and extension.** Let $F$ be a field and
  $f,g\in F[x_1,\ldots,x_n]$ have positive degree in $x_1$, with leading coefficients
  $c_f,c_g\in F[x_2,\ldots,x_n]$ as polynomials in $x_1$, and let
  $h=\mathrm{Res}_{x_1}(f,g)$. Then $h\in(f,g)\cap F[x_2,\ldots,x_n]$. If $F$ is
  algebraically closed and $c\in F^{n-1}$, then $h(c)=0$ if and only if
  $c_f(c)=c_g(c)=0$ or there is $a\in F$ with $f(a,c)=g(a,c)=0$. Mathlib's Bézout identity
  over $F[x_2,\ldots,x_n]$ gives the membership as a direct instance; the selected gap is
  the characterization of the zeros of $h$. A short argument: a common zero $(a,c)$ makes
  the Bézout identity vanish at $(a,c)$, so $h(c)=0$; if $c_f(c)=c_g(c)=0$, the vanishing
  case of specialization (item 4.6) gives $h(c)=0$. Conversely, if $c_f(c)\ne0$, the
  specialization formula of TauCeti at the evaluation $\varphi$ at $c$ gives
  $h(c)=c_f(c)^{e}\,\mathrm{Res}(f(x,c),g(x,c))$ with $f(x,c)$ of positive degree, and the
  vanishing criterion over the algebraically closed field $F$ produces a common root $a$
  (when $g(x,c)=0$ any root of $f(x,c)$ serves); the case $c_g(c)\ne0$ is symmetric.

## 5. Irreducibility criteria

Mathlib supplies the reduction criterion for monic polynomials, Eisenstein's criterion for primitive polynomials at a prime ideal of a domain, a generalized Eisenstein criterion, the irreducibility of cyclotomic polynomials, Capelli's theorem for odd exponents, Selmer's theorem for $x^n-x-1$, and Ljunggren's criterion for unit trinomials coprime to their reversal. TauCeti adds Capelli's theorem over every field, Dumas's theorem on Newton polygons of products with the Newton polygon irreducibility criterion, and the algebraic step of Perron's criterion. Item 5.8 is covered; items 5.1, 5.2, 5.3, 5.4 and 5.9 are partly covered, and of these 5.1, 5.2 and 5.3 lack only short consequences of the library criteria. Missing are the Newton polytope theorem in several variables, the criteria of Perron, Osada and Brauer, Pólya's and Schur's theorems, Cohn's criterion, the Ljunggren–Selmer classification of trinomials with coefficients $\pm1$, and Hilbert's irreducibility theorem.

Sources: [mathematical synopsis](SYNOPSIS.md#5-irreducibility-criteria); [coverage inventory](STRUCTURE.md#5-irreducibility-criteria).

* **5.4. Newton polygons (Dumas): Newton polytopes.** Let $K$ be a field and $F,G$ nonzero
  polynomials or Laurent polynomials in several variables over $K$, and let $C(F)$ be the convex
  hull in $\mathbb R^n$ of the exponent vectors of $F$. Then $C(FG)=C(F)+C(G)$ (Minkowski sum).
  TauCeti proves the one-variable valuative analogue: the Newton polygon of a product is the
  Minkowski sum of the polygons of the factors (Dumas's theorem), with the irreducibility criterion
  for a single segment. The selected gap is the multivariate polytope identity, whose proof shows
  that every vertex of $C(F)+C(G)$ is the image of a unique pair of vertices, so that the
  corresponding coefficient of $FG$ is a single nonzero product.

* **5.5. A dominant coefficient.** Let $f=x^n+a_{n-1}x^{n-1}+\cdots+a_0\in\mathbb Z[x]$ with
  $n\ge1$ and $a_0\ne0$. (a) (Perron) If $|a_{n-1}|>1+|a_{n-2}|+\cdots+|a_0|$, then $f$ is
  irreducible over $\mathbb Q$; the same holds if
  $|a_{n-1}|\ge1+|a_{n-2}|+\cdots+|a_0|$ and $f(1)f(-1)\ne0$. (b) (Osada) If $a_0=\pm p$
  with $p$ prime and $p>1+|a_{n-1}|+\cdots+|a_1|$, then $f$ is irreducible over
  $\mathbb Q$. (c) (Brauer) If $n\ge2$ and $c_1\ge c_2\ge\cdots\ge c_n\ge1$ are integers,
  then $x^n-c_1x^{n-1}-\cdots-c_n$ is irreducible over $\mathbb Q$. TauCeti proves that a
  monic integer polynomial with nonzero constant term and exactly one complex root of
  absolute value at least $1$ is irreducible, the algebraic step of (a). The selected gap
  is all three criteria, which need the root-location arguments (Rouché's theorem or a
  direct estimate on the unit circle for (a), a bound on the roots of the factors for (b),
  and, for (c), the root count of (a) applied to $(x-1)f$, which satisfies Perron's
  inequality with equality and has the root $1$ on the unit circle).

* **5.6. Polynomials with small values.** (a) (Pólya) Let $f\in\mathbb Z[x]$ have degree
  $n\ge1$ and $m=\lceil n/2\rceil$. If there are $n$ distinct integers $b_1,\ldots,b_n$
  with $0<|f(b_i)|<m!/2^m$, then $f$ is irreducible over $\mathbb Q$. (b) (Schur) For
  distinct integers $a_1,\ldots,a_n$, $n\ge1$, the polynomial $(x-a_1)\cdots(x-a_n)-1$ is
  irreducible over $\mathbb Q$, and $(x-a_1)\cdots(x-a_n)+1$ is irreducible over
  $\mathbb Q$ except when $n=2$ and $|a_1-a_2|=2$, or $n=4$ and the $a_i$ are four
  consecutive integers, in which cases it is the square of a polynomial in $\mathbb Z[x]$.
  (c) (Schur) For every $n\ge1$, $\sum_{k=0}^nx^k/k!$ is irreducible over $\mathbb Q$. The
  libraries supply only Gauss's lemma and the arithmetic of integer polynomials. The
  selected gap is all three statements; (c) rests on Sylvester's theorem on prime factors
  of products of consecutive integers and on Newton polygons at those primes.

* **5.7. Cohn's criterion.** Let $b\ge2$ and let $p\ge b$ be a prime with base-$b$
  expansion $p=\sum_{i=0}^ma_ib^i$, $0\le a_i\le b-1$, $a_m\ne0$. Then
  $\sum_{i=0}^ma_ix^i$ is irreducible in $\mathbb Z[x]$. Mathlib supplies base-$b$ digits;
  nothing on the criterion is present. The selected gap is the theorem for every base
  (Brillhart–Filaseta–Odlyzko), whose proof bounds the complex roots of the digit
  polynomial away from $b$.

* **5.9. Trinomials with coefficients $\pm1$ (Ljunggren, Selmer).** Let $n>2m\ge2$,
  $\varepsilon,\varepsilon'\in\{1,-1\}$, $d=\gcd(n,m)$, $n=dn_1$, $m=dm_1$. Then
  $x^n+\varepsilon x^m+\varepsilon'$ is irreducible over $\mathbb Q$ unless
  $n_1+m_1\equiv0\pmod3$ and either $n_1,m_1$ are both odd and $\varepsilon=1$, or $n_1$ is
  even and $\varepsilon'=1$, or $m_1$ is even and $\varepsilon=\varepsilon'$; in these
  cases $x^n+\varepsilon x^m+\varepsilon'=(x^{2d}+\varepsilon^{m_1}\varepsilon'^{n_1}x^d+1)g$
  with $g$ irreducible over $\mathbb Q$. In particular $x^n-x-1$ is irreducible for
  $n\ge2$, and $x^n+x+1$ is irreducible if and only if $n=2$ or $n\not\equiv2\pmod3$.
  Mathlib proves Selmer's theorem for $x^n-x-1$ and that a unit trinomial relatively prime
  to its reversal is irreducible. The selected gap is the classification: the
  determination of the common roots of the trinomial and its reversal, which are roots of
  unity of order dividing $6d$, and the resulting factorization.

* **5.10. Hilbert's irreducibility theorem.** Let
  $F_1,\ldots,F_h\in\mathbb Q[t_1,\ldots,t_r,x_1,\ldots,x_s]$ be irreducible over
  $\mathbb Q$, none in $\mathbb Q[t_1,\ldots,t_r]$, and let $F_0\in\mathbb Q[t_1,\ldots,t_r]$
  be nonzero. Then there are an integer $a\ge1$ and $b\in\mathbb Z^r$ such that for every
  $t^*\in\mathbb Z^r$ with $t^*\equiv b\pmod a$, $F_0(t^*)\ne0$ and every
  $F_j(t^*,x_1,\ldots,x_s)$ is irreducible over $\mathbb Q$. In particular, an irreducible
  $F\in\mathbb Q[t,x]$ of positive degree in $x$ has $F(t_0,x)$ irreducible for infinitely
  many integers $t_0$. The same holds over every number field, with integer points
  $t^*\in\mathbb Z^r$. Neither library contains the
  theorem or the notion of a Hilbertian field; the selected gap is the theorem over
  $\mathbb Q$ and over number fields.

## 6. Symmetric polynomials and the relations between roots and coefficients

Mathlib supplies the elementary, complete, power-sum and monomial symmetric polynomials, the fundamental theorem over every commutative ring, Newton's identities, Vieta's formulas, and the evaluation of symmetric polynomials at roots. TauCeti adds the generating functions of the $e_k$ and $h_k$, Newton's identities for the $h_k$, the isobaric form of the fundamental theorem, monomial and Schur bases of each homogeneous component, generation by power sums over $\mathbb Q$-algebras, alternants and the Vandermonde product, and Schur polynomials with the bialternant formula and both Jacobi–Trudi identities. Items 6.3 and 6.5 are covered; items 6.1, 6.2, 6.4, 6.6, 6.7 and 6.8 are partly covered, and of these 6.1, 6.6 and 6.8 lack only short consequences (the product form of $P(t)$ and $P(-t)E(t)=E'(t)$; the ring form of evaluation at roots; the assembly of the degree-wise Schur bases). Missing are generation by $h_1,\ldots,h_n$ in $n$ variables, the freeness of the polynomial ring over the symmetric polynomials, algebraic independence of the power sums, the $z_\lambda$ expansions, Waring's formula, and the structure of alternating polynomials.

Sources: [mathematical synopsis](SYNOPSIS.md#6-symmetric-polynomials-and-the-relations-between-roots-and-coefficients); [coverage inventory](STRUCTURE.md#6-symmetric-polynomials-and-the-relations-between-roots-and-coefficients).

* **6.2. Fundamental theorem on symmetric polynomials.** Let $R$ be a commutative ring. (a)
  $R[x_1,\ldots,x_n]^{S_n}=R[e_1,\ldots,e_n]$ with $e_1,\ldots,e_n$ algebraically independent
  over $R$; if $f$ has total degree $d$, the polynomial $g$ with $f=g(e_1,\ldots,e_n)$ has
  weight at most $d$, and is isobaric of weight $d$ when $f$ is homogeneous of degree $d$. (b)
  The $m_\lambda$ with at most $n$ nonzero parts form a basis of the $R$-module
  $R[x_1,\ldots,x_n]^{S_n}$. (c) $R[x_1,\ldots,x_n]^{S_n}=R[h_1,\ldots,h_n]$ with
  $h_1,\ldots,h_n$ algebraically independent over $R$. (d) $R[x_1,\ldots,x_n]$ is a free module
  of rank $n!$ over $R[x_1,\ldots,x_n]^{S_n}$, with basis the monomials $x_1^{v_1}\cdots
  x_n^{v_n}$ with $0\le v_i\le i-1$. Mathlib proves (a) without the weight claims; TauCeti
  proves the isobaric claim for homogeneous $f$, the monomial basis of each homogeneous
  component, and free generation by the $h_r$ in the ring of symmetric functions in infinitely
  many variables. The selected gap is (c) in $n$ variables and (d), the Artin basis, which needs
  the tower $R[x]^{S_n}\subset R[x_1,\ldots,x_{n-1}]^{S_{n-1}}[x_n]$ and the monic relation
  $\prod_{i=1}^n(x_n-x_i)=0$, of degree $n$ in $x_n$ with coefficients in
  $R[x_1,\ldots,x_n]^{S_n}$.

* **6.4. Power sums.** (a) If $n!$ is invertible in $R$, then
  $R[x_1,\ldots,x_n]^{S_n}=R[p_1,\ldots,p_n]$ with $p_1,\ldots,p_n$ algebraically
  independent over $R$; over $\mathbb Z$ this fails, since
  $e_2=\tfrac12(p_1^2-p_2)\notin\mathbb Z[p_1,p_2]$ for $n=2$. (b) Over a
  $\mathbb Q$-algebra, $e_k=\sum_{|\lambda|=k}\varepsilon_\lambda z_\lambda^{-1}p_\lambda$
  and $h_k=\sum_{|\lambda|=k}z_\lambda^{-1}p_\lambda$ for $k\ge1$, where
  $z_\lambda=\prod_ii^{m_i}m_i!$ with $m_i$ the multiplicity of $i$ in $\lambda$ and
  $\varepsilon_\lambda=(-1)^{k-\ell(\lambda)}$. (c) (Waring) Over any $R$, for $k\ge1$,
  $p_k=\sum(-1)^{k-(r_1+\cdots+r_n)}\frac{k(r_1+\cdots+r_n-1)!}{r_1!\cdots r_n!}
  e_1^{r_1}\cdots e_n^{r_n}$, summed over $r\in\mathbb N^n$ with $\sum_jjr_j=k$, the
  coefficients being integers. (d) Over an integral domain $D$ with $n!\ne0$ in $D$, two
  $n$-tuples with the same $p_1,\ldots,p_n$ are permutations of each other. TauCeti proves
  generation by $p_1,\ldots,p_n$ over $\mathbb Q$-algebras and, for the power sums of a
  multiset, whenever $n!$ is a unit; the power-sum basis of each homogeneous component in
  at least $n$ variables; the existence and uniqueness of the polynomial $s_k$ with
  $s_k(e_1,\ldots,e_n)=p_k$; the identity $n!\,h_n=\sum_{\pi\in S_n}p_{\rho(\pi)}$ in the
  form of an average over colourings; and (d) over fields of characteristic zero. The
  selected gap is the algebraic independence in (a), the two expansions (b), and Waring's
  formula (c) with integrality of its coefficients; (d) follows from (a) through the fraction
  field and the factorization $\prod(x-a_i)$.

* **6.7. Alternating polynomials.** Let $\Delta=\prod_{1\le i<j\le
  n}(x_i-x_j)=\det(x_i^{\,n-j})$. A polynomial $f$ is alternating if $\sigma
  f=\mathop{\mathrm{sgn}}(\sigma)f$ for all $\sigma\in S_n$. If $D$ is an integral domain of
  characteristic $\ne2$, every alternating $f\in D[x_1,\ldots,x_n]$ is $\Delta g$ for a unique
  symmetric $g$. If moreover $2$ is invertible in $D$, every polynomial invariant under $A_n$ is
  $g+h\Delta$ with $g,h$ symmetric, uniquely if $n\ge2$. The square $\Delta^2$ is a polynomial in
  $e_1,\ldots,e_n$ with integer coefficients, equal to $e_1^2-4e_2$ for $n=2$ and to
  $e_1^2e_2^2-4e_2^3-4e_1^3e_3+18e_1e_2e_3-27e_3^2$ for $n=3$. Mathlib and TauCeti prove the
  Vandermonde determinant, TauCeti the identification of $\Delta^2$ with the discriminant of
  $\prod(x-x_i)$, and the library discriminant formulas give the cases $n=2,3$. The selected gap
  is the structure theorem: divisibility of an alternating polynomial by each $x_i-x_j$ (it
  vanishes on $x_i=x_j$ when $2\ne0$), hence by $\Delta$ through successive exact division over
  $D$ by the factors $x_i-x_j$, each monic in $x_i$ (a quotient still vanishes on the remaining
  diagonals because $D[x_1,\ldots,x_n]$ is a domain), and the decomposition $f=\tfrac12(f+\tau
  f)+\tfrac12(f-\tau f)$ of $A_n$-invariants for a transposition $\tau$.

## 7. Real roots: counting and isolation

Mathlib supplies real closed fields with the identification of the nonnegative elements with the squares, sign variations, the inequality $\mathrm{pos}(f)\le\mathrm{Var}(f)$ of Descartes' rule, Cauchy's root bound over normed division rings, and the signed remainder sequence. TauCeti supplies, over every ordered real closed field, the equivalence of real closedness with algebraic closedness of $R[i]$, the intermediate value property, Rolle's theorem, existence of real closures, Sturm's theorem, the Cauchy index with its computation by signed remainder sequences and subresultants, Tarski queries and the Sturm–Tarski theorem on all intervals. Items 7.1, 7.2, 7.3, 7.5 and 7.6 are partly covered: the equivalence (i)$\Leftrightarrow$(ii), the implication to the intermediate value property, Rolle's theorem and existence of real closures; the root bound over $\mathbb R$; the inequality of Descartes' rule; Sturm's theorem and the Sturm–Tarski theorem with evaluated sign variations at finite endpoints and on the whole line, the half-line cases being stated with one-sided variations at the finite endpoint. The missing parts of items 7.2, 7.5 and 7.6 follow by short arguments and are not selected: Cauchy's estimate in $R[i]$ with the sign claims from the intermediate value property, and the evaluated forms at a finite endpoint that is not a root of $P$, since there a vanishing entry of a signed remainder sequence has neighbours of opposite signs. Missing are the remaining characterizations of real closed fields and uniqueness of real closures, the parity and equality parts of Descartes' rule, the Budan–Fourier theorem, Hermite's theorem, Descartes' bound on an interval with the theorem of three circles, and Vincent's theorem.

Sources: [mathematical synopsis](SYNOPSIS.md#7-real-roots-counting-and-isolation); [coverage inventory](STRUCTURE.md#7-real-roots-counting-and-isolation).

* **7.1. Real closed fields.** A field $R$ is real closed if it is ordered, every positive
  element is a square, and every polynomial of odd degree in $R[x]$ has a root in $R$. For a
  field $R$ the following are equivalent: (i) $R$ is real closed; (ii) $-1$ is not a square in
  $R$ and $R[i]=R[t]/(t^2+1)$ is algebraically closed; (iii) $R$ is ordered and has the
  intermediate value property for polynomials; (iv) $-1$ is not a sum of squares in $R$ and no
  proper algebraic extension of $R$ has this property. A real closed field has exactly one
  ordering, whose nonnegative elements are the squares; its monic irreducible polynomials are
  $x-c$ and $(x-c)^2+d^2$ with $d\ne0$; Rolle's theorem and the mean value theorem hold for
  polynomials. Every ordered field $K$ has a real closure, an algebraic extension that is real
  closed and whose ordering extends that of $K$, and two real closures of $K$ are isomorphic
  over $K$ by a unique isomorphism. TauCeti proves (i)$\Leftrightarrow$(ii), (i)$\Rightarrow$(iii),
  the degree bound for irreducibles with the discriminant criterion for quadratics, Rolle's
  theorem, the mean value theorem and the existence of real closures; Mathlib identifies the
  nonnegative elements with the squares for every compatible order. The selected gap is
  (iii)$\Rightarrow$(i), the characterization (iv) of real closed fields as maximal real
  fields, and uniqueness of the real closure up to unique $K$-isomorphism; the last is the
  substantial part and uses the invariance of root counts (Sturm's theorem, present in
  TauCeti) to embed one real closure into another order-preservingly.

* **7.3. Descartes' rule of signs.** Let $R$ be real closed and $f\in R[x]$ nonzero, with
  $\mathrm{pos}(f)$ positive roots counted with multiplicity and $\mathrm{Var}(f)$ the number
  of sign variations of its coefficients. Then $\mathrm{Var}(f)\ge\mathrm{pos}(f)$ and
  $\mathrm{Var}(f)-\mathrm{pos}(f)$ is even; $f$ has no positive root if $\mathrm{Var}(f)=0$
  and exactly one, which is simple, if $\mathrm{Var}(f)=1$; if all roots of $f$ in $R[i]$ lie
  in $R$, then $\mathrm{Var}(f)=\mathrm{pos}(f)$. Mathlib proves the inequality over every
  strictly ordered commutative ring. The selected gap is the parity, the two special cases and
  the equality for real-rooted polynomials. A short argument: dividing by the largest power of
  $x$ dividing $f$, both $\mathrm{Var}(f)$ and $\mathrm{pos}(f)$ have the parity determined by
  whether the leading and lowest coefficients have opposite signs (for $\mathrm{pos}$ by the
  intermediate value property and the sign changes of $f$ at roots of odd multiplicity). If
  $f$ is real-rooted of degree $n$ with $f(0)\ne0$, apply the inequality to $f(x)$ and $f(-x)$:
  $\mathrm{Var}(f)+\mathrm{Var}(f(-x))\le n=\mathrm{pos}(f)+\mathrm{pos}(f(-x))$, which with
  the inequalities forces equality.

* **7.4. Budan–Fourier theorem.** Let $R$ be real closed, $f\in R[x]$ of degree $n\ge0$ and
  $\mathrm{Der}(f)=(f,f',\ldots,f^{(n)})$. For $a<b$ in $R\cup\{\pm\infty\}$ the number
  $\mathrm{Var}(\mathrm{Der}(f);a)-\mathrm{Var}(\mathrm{Der}(f);b)$ is at least the number of
  roots of $f$ in $(a,b]$ counted with multiplicity, the difference is even, and equality holds
  if all roots of $f$ in $R[i]$ lie in $R$. The inequality holds for $f$ over any ordered field,
  counting the roots in that field. The libraries supply sign variations of lists,
  one-sided signs of polynomials at a point and the sign behaviour at roots over real closed
  fields, and Descartes' inequality; the theorem itself is absent.

* **7.7. Hermite's quadratic form.** Let $R$ be real closed, $f\in R[x]$ of degree $n\ge1$ and
  $g\in R[x]$, and let $\mathrm{Her}(f,g)$ be the symmetric $n\times n$ matrix with entries
  $h_{jk}=\sum_\alpha\mu(\alpha)g(\alpha)\alpha^{j+k}$, the sum over the distinct roots
  $\alpha\in R[i]$ of $f$ with multiplicities $\mu(\alpha)$; equivalently $h_{jk}$ is the trace
  of multiplication by $gx^{j+k}$ on $R[x]/(f)$. Then the rank of $\mathrm{Her}(f,g)$ is the
  number of distinct roots $\alpha$ of $f$ with $g(\alpha)\ne0$ and its signature is the Tarski
  query $\mathrm{TaQ}(g,f)$. For $g=1$ (the Hankel matrix of Newton sums) the rank is the number
  of distinct roots in $R[i]$ and the signature the number of distinct real roots; all roots
  are real iff the matrix is positive semidefinite, and $f$ has $n$ distinct real roots iff it
  is positive definite. The libraries supply Tarski queries (TauCeti), the trace form and the
  signature of quadratic forms with Sylvester's law of inertia (Mathlib, the signature over
  ordered fields); Hermite's theorem is absent.

* **7.8. Descartes' bound on an interval; the theorem of three circles.** Let $R$ be real
  closed, $f\in R[x]$ of degree $n\ge1$, $a<b$ in $R$, and $V_{a,b}(f)$ the number of sign
  variations of the coefficients of $(1+x)^nf((a+bx)/(1+x))$, equivalently of $f$ in the
  Bernstein basis of $[a,b]$. Then $V_{a,b}(f)$ is at least the number of roots in $(a,b)$
  counted with multiplicity and the difference is even. For squarefree $f$: if $f$ has no root
  in the closed disc with diameter $[a,b]$ then $V_{a,b}(f)=0$, and if $f(a)f(b)\ne0$ and $f$
  has exactly one root in the union of the two closed discs of radius $(b-a)/\sqrt3$ centred at
  $\frac{a+b}2\pm\frac{b-a}{2\sqrt3}i$ then $V_{a,b}(f)=1$; consequently, if $f(a)f(b)\ne0$ and
  $2(b-a)$ is smaller than the minimal distance between two roots of $f$ in $R[i]$, then
  $V_{a,b}(f)\in\{0,1\}$ equals the number of roots in $(a,b)$; over $\mathbb R$, bisection
  from the Cauchy interval isolates the real roots of a squarefree $f$ in finitely many steps.
  The libraries supply sign variations, Descartes' inequality and the Bernstein polynomials on
  $[0,1]$. The first sentence follows from item 7.3 by the Möbius substitution, but the
  three-circles theorem and the termination of Descartes' method are absent; the selection is
  the theorem of three circles with its consequence for $V_{a,b}$ and the termination statement
  over an archimedean ordered field.

* **7.9. Vincent's theorem.** Let $K$ be an archimedean ordered field and $f\in K[x]$
  squarefree of degree $n\ge1$, let
  $a_0\in K$ and let $a_1,a_2,\ldots$ be a finite or infinite sequence of elements $\ge1$ of
  $K$ (classically integers, with $a_0\ge0$), and let $p_m/q_m$ be the convergents of
  $[a_0;a_1,a_2,\ldots]$ with $p_{-1}=1$, $q_{-1}=0$, continued constantly from the last one if
  the sequence ends. Then for all sufficiently large $m$ the
  polynomial $(q_my+q_{m-1})^nf((p_my+p_{m-1})/(q_my+q_{m-1}))$ has at most one sign variation,
  so the open interval between $p_{m-1}/q_{m-1}$ and $p_m/q_m$ contains at most one root of
  $f$, as item 7.3 decides. Mathlib supplies continued-fraction convergents and Descartes'
  inequality. The selected gap is the theorem itself, which underlies the continued-fraction
  method of real root isolation; the quantitative bound of Uspensky and Akritas on $m$ is not
  part of the selection.

## 8. Cyclotomic polynomials

Mathlib supplies the cyclotomic polynomials over every ring with the product and Möbius formulas, the degree $\varphi(n)$, the roots as the primitive $n$-th roots of unity, irreducibility over $\mathbb Z$ and $\mathbb Q$, the minimal-polynomial property and $[\mathbb Q(\zeta_n):\mathbb Q]=\varphi(n)$, the index rules for $\Phi_{pn}$, the values at $0$ and $1$, positivity on the reals for $n\ge3$, the factor degrees modulo $p$, the field discriminant of $\mathbb Q(\zeta_n)$, the discriminant of the power basis of $\zeta_{p^k}$, and infinitely many primes $\equiv1\pmod n$. TauCeti adds palindromy, the prime divisors of $\Phi_n(a)$ through multiplicative orders, and a verified computation of the coefficients. Items 8.1 and 8.2 are covered. Items 8.3, 8.4, 8.5, 8.7 and 8.8 are partly covered: the rule $\Phi_{pn}$, the special values at $0$ and $1$ and palindromy, the prime-power discriminant, the order characterization of prime divisors with infinitely many primes $\equiv1\pmod n$, and the factor degrees modulo $p$. The remaining parts of items 8.3, 8.4, 8.7 and 8.8 follow by short arguments from these results and are not selected: the radical rule by induction from $\Phi_{pn}(x)=\Phi_n(x^p)$, the rule $\Phi_{2n}(x)=\Phi_n(-x)$ for odd $n>1$ from $\Phi_{2n}(x)\Phi_n(x)=\Phi_n(x^2)=\Phi_n(x)\Phi_n(-x)$, the values at $-1$ from these rules and the values at $1$, the converse of item 8.7 by lifting a primitive $n$-th root of unity of $\mathbb F_p$, and reducibility modulo every prime from the factor degrees. The selected gaps are the discriminant and resultants of cyclotomic polynomials and the theorems on their coefficients.

Sources: [mathematical synopsis](SYNOPSIS.md#8-cyclotomic-polynomials); [coverage inventory](STRUCTURE.md#8-cyclotomic-polynomials).

* **8.5. Discriminant and resultants.** For monic $f$ with roots $\alpha_1,\ldots,\alpha_n$ put
  $\mathrm{Res}(f,g)=\prod_ig(\alpha_i)$ and
  $\mathrm{Disc}(f)=\prod_{i<j}(\alpha_i-\alpha_j)^2$. (a) For $n\ge3$,
  $\mathrm{Disc}(\Phi_n)=(-1)^{\varphi(n)/2}\,n^{\varphi(n)}/\prod_{p\mid
  n}p^{\varphi(n)/(p-1)}$, the product over the primes dividing $n$. (b) For $1\le n<m$,
  $\mathrm{Res}(\Phi_n,\Phi_m)=p^{\varphi(n)}$ if $m/n$ is a power of a prime $p$, and
  $\mathrm{Res}(\Phi_n,\Phi_m)=1$ otherwise. Mathlib proves (a) for $n=p^k$ in the form of the
  discriminant of the power basis of a primitive $p^k$-th root of unity, and computes the
  absolute discriminant of the $n$-th cyclotomic field for every $n$; the polynomial
  discriminant of $\Phi_n$ for general $n$ and all resultants of cyclotomic polynomials are
  absent. The libraries supply the root-product formulas for the resultant and the discriminant
  of a monic polynomial. Part (a) for general $n$ follows from the field discriminant, since
  Mathlib identifies $\mathbb Z[\zeta_n]$ with the ring of integers for every $n$ and the
  discriminant of a power basis with the product of the squared root differences, or directly
  from $\mathrm{Disc}(\Phi_n)=(-1)^{\varphi(n)/2}\prod_\zeta\Phi_n'(\zeta)$ and
  $x^n-1=\Phi_n\prod_{d\mid n,d<n}\Phi_d$; part (b) needs the evaluation of
  $\prod_{\zeta}\Phi_m(\zeta)$ over primitive $n$-th roots $\zeta$ through the Möbius formula
  and the values $\Phi_k(1)$.

* **8.6. Coefficients.** (a) (Migotti) If $p\ne q$ are primes, every coefficient of
  $\Phi_{pq}$ lies in $\{-1,0,1\}$; consequently the same holds for $\Phi_n$ whenever $n$ has
  at most two odd prime factors. (b) For $n<105$ all coefficients of $\Phi_n$ lie in
  $\{-1,0,1\}$; $\Phi_{105}$, of degree $48$, has the coefficient $-2$ at $x^7$ and at
  $x^{41}$, and all its other coefficients lie in $\{-1,0,1\}$. (c) (Schur) If $t\ge3$ is odd
  and $p_1<\cdots<p_t$ are primes with $p_1+p_2>p_t$, then the coefficient of $x^{p_t}$ in
  $\Phi_{p_1\cdots p_t}$ is $1-t$; such primes exist for every $t$, so the coefficients of the
  cyclotomic polynomials are unbounded, and every integer is a coefficient of some $\Phi_n$
  (Suzuki). Neither library states any bound or value for the coefficients. TauCeti computes
  the coefficient list of $\Phi_n$ in the kernel and proves the computation correct, so part
  (b) is a finite verification by evaluation; Mathlib supplies the change-of-index rules that
  reduce part (a) for general $n$ to $\Phi_{pq}$. Migotti's theorem, Schur's construction with
  the existence of the required primes, and Suzuki's theorem are the substantial gaps.

## 9. Polynomials over finite fields

Mathlib supplies the existence, uniqueness and structure of finite fields, the cyclic unit group and Galois group, the embedding criterion $d\mid n$, the criterion $f\mid x^{q^n}-x\iff\deg f\mid n$ for irreducible $f$, separability of irreducible polynomials, the degrees and number of irreducible factors of $\Phi_n$ modulo $p$, the unique reduced representative of each function $\mathbb F_q^n\to\mathbb F_q$, explicit and surjective trace and norm, and Warning's first theorem $p\mid N$. TauCeti adds the roots of an irreducible polynomial as a Frobenius orbit, irreducible polynomials of every degree, and the additive polynomial of a finite additive subgroup. Item 9.1 is covered. Items 9.2, 9.3, 9.4, 9.6, 9.9 and 9.10 are partly covered: the divisibility criterion and the Frobenius orbit of roots, the existence of irreducible polynomials of every degree, the factor degrees of $\Phi_n$, reduced representatives, the trace and norm formulas, and Warning's first theorem. The missing parts of items 9.4, 9.6 and 9.9 follow by short arguments and are not selected: the irreducibility criterion for $\Phi_n$ from the factor degrees and the generation of $\mathbb F_{q^d}$ by a primitive $n$-th root of unity from the degree of its minimal polynomial, the ideal $(x_i^q-x_i)$ from the Combinatorial Nullstellensatz with $S_i=\mathbb F_q$, and the kernel of the trace by counting the image of $\beta\mapsto\beta^q-\beta$ against the surjectivity of the trace, with the functionals from nondegeneracy of the trace form. Items 9.5, 9.7 and 9.8 are not covered.

Sources: [mathematical synopsis](SYNOPSIS.md#9-polynomials-over-finite-fields); [coverage inventory](STRUCTURE.md#9-polynomials-over-finite-fields).

* **9.2. Irreducible polynomials and $x^{q^n}-x$.** Let $f\in\mathbb F_q[x]$ be irreducible of
  degree $m\ge1$. Then $f$ has a root $\alpha\in\mathbb F_{q^m}$, its roots are the $m$
  distinct elements $\alpha,\alpha^q,\ldots,\alpha^{q^{m-1}}$, and $\mathbb F_{q^m}$ is a
  splitting field of $f$; in particular $f$ has no multiple roots. For $n\ge1$, $f$ divides
  $x^{q^n}-x$ if and only if $m\mid n$, and $x^{q^n}-x$ is the product of all monic irreducible
  $g\in\mathbb F_q[x]$ with $\deg g\mid n$. Over $\mathbb F_{q^k}$, $k\ge1$, $f$ factors into
  $\gcd(k,m)$ irreducible polynomials, each of degree $m/\gcd(k,m)$; so $f$ stays irreducible
  over $\mathbb F_{q^k}$ if and only if $\gcd(k,m)=1$. Mathlib proves the divisibility
  criterion and separability, and TauCeti the description of the roots as a Frobenius orbit
  and the splitting of minimal polynomials. The selected gap is the product formula and the
  factorization over $\mathbb F_{q^k}$. A short argument for the product formula: $x^{q^n}-x$
  is monic with derivative $-1$, hence squarefree, so it is the product of its distinct monic
  irreducible factors, which by the divisibility criterion are exactly the $g$ with
  $\deg g\mid n$. The factorization over $\mathbb F_{q^k}$ follows from the orbit description:
  the roots of $f$ form one orbit of length $m$ under $a\mapsto a^q$, and the orbits under
  $a\mapsto a^{q^k}$ have length $m/\gcd(k,m)$.

* **9.3. Number of irreducible polynomials (Gauss's formula).** Let $N_q(n)$ be the number of
  monic irreducible polynomials of degree $n\ge1$ in $\mathbb F_q[x]$. Then
  $\sum_{d\mid n}d\,N_q(d)=q^n$, and $N_q(n)=\frac1n\sum_{d\mid n}\mu(d)q^{n/d}$. Moreover
  $N_q(n)\ge1$ for every $n\ge1$, so $\mathbb F_q$ has an extension of every degree, and
  $(q^n-2q^{n/2})/n\le N_q(n)\le q^n/n$, so that $N_q(n)\sim q^n/n$ as $q^n\to\infty$.
  TauCeti proves $N_q(n)\ge1$, and Mathlib constructs extensions of every degree and
  supplies Möbius inversion. The counting formula and the bounds are absent. A short argument
  given item 9.2: comparing degrees in the product formula gives
  $\sum_{d\mid n}dN_q(d)=q^n$, Möbius inversion gives the formula, and the bounds follow from
  $nN_q(n)\le q^n$ and $q^n-nN_q(n)=\sum_{d\mid n,d<n}dN_q(d)\le\sum_{j\le n/2}q^j$.

* **9.5. Order of a polynomial; primitive polynomials.** Let $f\in\mathbb F_q[x]$ have degree
  $m\ge1$ and $f(0)\ne0$. There is a positive integer $e\le q^m-1$ with $f\mid x^e-1$; the
  least such $e$ is the order $\mathop{\mathrm{ord}}(f)$, and $f\mid x^c-1$ if and only if
  $\mathop{\mathrm{ord}}(f)\mid c$. If $f$ is irreducible, $\mathop{\mathrm{ord}}(f)$ equals the
  multiplicative order of any root of $f$ in $\mathbb F_{q^m}^\times$; hence it divides
  $q^m-1$, and $m=\mathop{\mathrm{ord}}_e(q)$ for $e=\mathop{\mathrm{ord}}(f)$. For $e\ge1$
  with $\gcd(e,q)=1$ the number of monic irreducible $f$ with $f(0)\ne0$, degree $m$ and order
  $e$ is $\varphi(e)/m$ if $m=\mathop{\mathrm{ord}}_e(q)$ and $0$ otherwise. A primitive
  polynomial of degree $m$ is the minimal polynomial over $\mathbb F_q$ of a primitive element
  of $\mathbb F_{q^m}$; a polynomial of degree $m\ge1$ is primitive if and only if it is monic,
  $f(0)\ne0$ and $\mathop{\mathrm{ord}}(f)=q^m-1$, and there are $\varphi(q^m-1)/m$ primitive
  polynomials of degree $m$. The libraries supply multiplicative orders, minimal polynomials,
  the cyclic unit group and the factor degrees of $\Phi_e$ over $\mathbb F_q$, but no notion
  of the order of a polynomial. The count of irreducibles of order $e$ follows from the
  identification of such polynomials with the irreducible factors of $\Phi_e$; the order, its
  divisibility property and the characterization and count of primitive polynomials are the
  gap.

* **9.7. Permutation polynomials.** A polynomial $f\in\mathbb F_q[x]$, $q=p^r$, is a
  permutation polynomial of $\mathbb F_q$ if $c\mapsto f(c)$ is a bijection of $\mathbb F_q$;
  compositions of permutation polynomials are permutation polynomials. (a) (Hermite) $f$ is a
  permutation polynomial if and only if $f$ has exactly one root in $\mathbb F_q$ and, for
  each integer $t$ with $1\le t\le q-2$ and $p\nmid t$, the remainder of $f^t$ on division by
  $x^q-x$ has degree at most $q-2$; in particular, if $d>1$ divides $q-1$ there is no
  permutation polynomial of degree $d$. (b) Every polynomial of degree $1$ is a permutation
  polynomial, and for $k\ge1$ the monomial $x^k$ is one if and only if $\gcd(k,q-1)=1$.
  (c) For $k\ge1$ and $a\in\mathbb F_q^\times$, the Dickson polynomial $D_k(x,a)$, defined by
  $D_k(y+a/y,a)=y^k+(a/y)^k$, is a permutation polynomial of $\mathbb F_q$ if and only if
  $\gcd(k,q^2-1)=1$. Mathlib supplies the power sums $\sum_{c}c^i$ over $\mathbb F_q$, the
  bijectivity of $x\mapsto x^k$ on a group of order prime to $k$, and the Dickson polynomials;
  no notion of permutation polynomial is present. Hermite's criterion and the Dickson
  criterion are the gap; part (b) follows from cyclicity of $\mathbb F_q^\times$.

* **9.8. Linearized polynomials.** Let $m\ge1$. A $q$-polynomial over $\mathbb F_{q^m}$ is a
  polynomial $L(x)=\sum_{i=0}^na_ix^{q^i}$ with $a_i\in\mathbb F_{q^m}$. On every extension
  field $F$ of $\mathbb F_{q^m}$ the map $\beta\mapsto L(\beta)$ is $\mathbb F_q$-linear. If
  $L\ne0$, then in a splitting field the roots of $L$ form an $\mathbb F_q$-linear subspace,
  and all roots have the same multiplicity, which is $1$ if $a_0\ne0$ and otherwise a power of
  $q$. Conversely, for every $\mathbb F_q$-linear subspace $U$ of $\mathbb F_{q^m}$ the
  polynomial $\prod_{\beta\in U}(x-\beta)$ is a $q$-polynomial over $\mathbb F_{q^m}$. A
  $q$-polynomial over $\mathbb F_{q^m}$ is a permutation polynomial of $\mathbb F_{q^m}$ if and
  only if $0$ is its only root in $\mathbb F_{q^m}$. TauCeti proves that
  $\prod_{c\in V}(x-c)$ is additive for every finite additive subgroup $V$ of a field and
  identifies its roots; Mathlib supplies the Frobenius endomorphism. The $q$-polynomial
  structure of subspace polynomials, the multiplicity statement and the permutation criterion
  are absent.

* **9.10. Chevalley–Warning theorem.** Let $f_1,\ldots,f_r\in\mathbb F_q[x_1,\ldots,x_n]$, $q$ a
  power of the prime $p$, be nonzero with $d=\deg f_1+\cdots+\deg f_r<n$ (total degrees), and
  let $N$ be the number of common zeros in $\mathbb F_q^n$. Then $p\mid N$ (Warning). If all
  $f_i$ vanish at $0$, they have a common zero other than $0$ (Chevalley). If $N\ge1$, then
  $N\ge q^{n-d}$ (Warning's second theorem). The bound $d<n$ cannot be weakened to $d\le n$.
  Mathlib proves Warning's first theorem without the nonvanishing hypothesis. Chevalley's
  corollary follows at once ($N\ge1$ and $p\mid N$ give $N\ge2$); the selected gap is Warning's
  second theorem, together with the sharpness example: the norm form of $\mathbb F_{q^n}$ over
  $\mathbb F_q$ in a basis is homogeneous of degree $n$ in $n$ variables with only the zero
  $0$, so $N=1$ when $d=n$.

## 10. Factorization algorithms

Neither library states what a factorization algorithm computes. Mathlib supplies an irreducibility criterion over finite fields that contains the forward direction of Rabin's test, the coefficient bound $|b_j|\le\binom mjM(g)$ with Landau's inequality and the Mignotte form for complex polynomials, the root-product formula for resultants, Henselian rings, the Chinese remainder theorem, Gram–Schmidt orthogonalization, $\mathbb Z$-lattices and Lagrange interpolation. TauCeti lifts coprime monic factorizations uniquely along Henselian pairs, identifies the norm on $R[y]/(g)$ with a resultant, and computes the degree $2^k$ of $\mathbb Q(\sqrt{p_1},\ldots,\sqrt{p_k})$. Items 10.2, 10.6, 10.9 and 10.10 are partly covered: the forward direction of Rabin's test, the first Landau–Mignotte inequality, the reduction of irreducibility of a monic polynomial to divisors of degree at most $n/2$, and the norm as a resultant. The converse of Rabin's test follows by a short argument (every proper divisor $m$ of $n$ divides some $n/r$, and $x^{q^m}-x$ divides $x^{q^{n/r}}-x$), and item 10.9 is a routine consequence of Lagrange interpolation and the finiteness of divisor sets in $\mathbb Z$, whose algorithmic content has no verified counterpart; neither is selected. Running-time claims in the selected items require a cost model that the libraries do not have; the selected gaps are the mathematical statements on which the algorithms rest, with the complexity claims recorded as part of the statement.

Sources: [mathematical synopsis](SYNOPSIS.md#10-factorization-algorithms); [coverage inventory](STRUCTURE.md#10-factorization-algorithms).

* **10.1. Distinct-degree factorization.** Let $f\in\mathbb F_q[x]$ be monic and squarefree of
  degree $n\ge1$. Put $f_0=f$ and, for $i\ge1$, $g_i=\gcd(x^{q^i}-x,f_{i-1})$ and
  $f_i=f_{i-1}/g_i$. Then $g_i$ is the product of all monic irreducible factors of $f$ of
  degree $i$, and $f_i=1$ as soon as $i$ is at least the largest degree of an irreducible
  factor of $f$; in particular the number of distinct roots of $f$ in $\mathbb F_q$ is
  $\deg\gcd(x^q-x,f)$. Computing $x^{q^i}\bmod f$ by repeated squaring, $(g_i)$ is obtained
  with $O(n^3\log(nq))$ operations in $\mathbb F_q$, and with fast arithmetic with
  $O^\sim(n^2\log q)$. The libraries supply the criterion $g\mid x^{q^i}-x\iff\deg g\mid i$
  for irreducible $g$ and the roots of $x^q-x$. The identification of the $g_i$ and the root
  count are the mathematical gap, by induction on $i$ from that criterion and the
  squarefreeness of $f$; the operation counts need a cost model.

* **10.3. Berlekamp's algorithm.** Let $f\in\mathbb F_q[x]$ be monic of degree $n\ge1$ and
  $R=\mathbb F_q[x]/(f)$. (a) If $h\in\mathbb F_q[x]$ satisfies $h^q\equiv h\pmod f$, then
  $f=\prod_{c\in\mathbb F_q}\gcd(f,h-c)$, and this factorization is nontrivial when
  $1\le\deg h<n$. (b) Suppose $f=f_1\cdots f_r$ with distinct monic irreducible $f_i$. The
  Berlekamp subalgebra $B=\{h\in R:h^q=h\}$, the kernel of the $\mathbb F_q$-linear map
  $h\mapsto h^q-h$, corresponds under $R\cong\prod_i\mathbb F_q[x]/(f_i)$ to
  $\mathbb F_q^r$; hence $\dim B=r=n-\mathop{\mathrm{rank}}(Q-I)$ with $Q$ the matrix of
  $h\mapsto h^q$ in the basis $1,x,\ldots,x^{n-1}$, $f$ is irreducible if and only if
  $\mathop{\mathrm{rank}}(Q-I)=n-1$, and for any two distinct $f_i,f_j$ some element of a basis
  of $B$ is congruent to different constants modulo $f_i$ and $f_j$. Using (a) on a basis of
  $B$, $f$ is factored completely by a deterministic algorithm whose running time is
  polynomial in $n$ and $q$. The libraries supply $x^q-x=\prod_c(x-c)$, the Chinese
  remainder theorem and the fixed field of the Frobenius. Part (a) follows by a short
  argument from $h^q-h=\prod_c(h-c)$ with pairwise coprime factors; the structure of $B$, the
  rank formula and the separation property are the main gap.

* **10.4. Equal-degree splitting (Cantor–Zassenhaus).** Let $q$ be odd and
  $f=f_1\cdots f_r\in\mathbb F_q[x]$ a product of $r\ge2$ distinct monic irreducible
  polynomials of the same degree $d$. For $a\in\mathbb F_q[x]$ coprime to $f$ put
  $\varepsilon_i\equiv a^{(q^d-1)/2}\pmod{f_i}$; then $\varepsilon_i\in\{1,-1\}$ and
  $\gcd(a^{(q^d-1)/2}-1,f)=\prod_{\varepsilon_i=1}f_i$. As $a$ runs over the residue classes
  modulo $f$ coprime to $f$, $(\varepsilon_1,\ldots,\varepsilon_r)$ takes each value in
  $\{\pm1\}^r$ equally often, so the gcd is a proper factor of $f$ for exactly a proportion
  $1-2^{1-r}\ge\frac12$ of them. Combining squarefree factorization, item 10.1 and this step, a
  polynomial of degree $n$ over $\mathbb F_q$, $q$ odd, is factored completely by a
  probabilistic algorithm using an expected $O^\sim(n^2\log q)$ operations, polynomial in $n$
  and $\log q$, and in $O^\sim(n^2+n\log q)$ with the iterated Frobenius algorithm of von zur
  Gathen and Shoup. The libraries supply $a^{(Q-1)/2}=\pm1$ in a finite field of odd order $Q$,
  Euler's criterion and the Chinese remainder theorem. The gcd identity and the
  equidistribution of the sign vector are the mathematical gap (through
  $(\mathbb F_q[x]/(f))^\times\cong\prod_i\mathbb F_{q^d}^\times$, each factor cyclic of even
  order); the expected running time needs a probabilistic cost model.

* **10.5. Hensel lifting.** Let $R$ be a commutative ring, $m\in R$, and $f,g,h,s,t\in R[x]$
  with $f\equiv gh$, $sg+th\equiv1\pmod m$, $h$ monic, $\deg f=\deg g+\deg h$,
  $\mathop{\mathrm{lc}}(f)$ not a zero divisor modulo $m$, $\deg s<\deg h$ and
  $\deg t<\deg g$. Then there are $g^*,h^*,s^*,t^*\in R[x]$ with $f\equiv g^*h^*$,
  $s^*g^*+t^*h^*\equiv1\pmod{m^2}$, $g^*\equiv g$, $h^*\equiv h$, $s^*\equiv s$,
  $t^*\equiv t\pmod m$, $h^*$ monic, $\deg g^*=\deg g$ and $\deg h^*=\deg h$, given by
  explicit formulas. In particular, if $f,g,h\in\mathbb Z[x]$ and $p$ is a prime with
  $p\nmid\mathop{\mathrm{lc}}(f)$, $f\equiv gh\pmod p$, $h$ monic, $\deg f=\deg g+\deg h$ and
  $g,h$ coprime in $\mathbb F_p[x]$, then for every $k\ge1$ there are $g_k,h_k\in\mathbb Z[x]$
  with $f\equiv g_kh_k\pmod{p^k}$, $g_k\equiv g$, $h_k\equiv h\pmod p$, $h_k$ monic and
  $\deg h_k=\deg h$, unique modulo $p^k$. TauCeti lifts factorizations of a monic polynomial
  into coprime monic factors uniquely along every Henselian pair, which after a translation to
  $(\mathbb Z/p^k)[x]$ gives the monic case of the second statement. The quadratic lifting
  step with Bézout cofactors over an arbitrary ring, and Hensel's lemma for non-monic $f$ with
  $p\nmid\mathop{\mathrm{lc}}(f)$, are absent.

* **10.6. Landau–Mignotte factor bound.** Let $f\in\mathbb Z[x]$ be nonzero, and let
  $g=\sum_{j=0}^mb_jx^j\in\mathbb Z[x]$ of degree $m$ divide $f$ in $\mathbb Z[x]$. Then for
  $0\le j\le m$,
  $|b_j|\le\binom mjM(g)\le\binom mj|\mathop{\mathrm{lc}}(g)/\mathop{\mathrm{lc}}(f)|\,\|f\|_2$,
  so $H(g)\le\binom m{\lfloor m/2\rfloor}\|f\|_2$ and $L(g)\le2^m\|f\|_2$; more generally, if
  $g_1\cdots g_k$ divides $f$ in $\mathbb Z[x]$, then
  $L(g_1)\cdots L(g_k)\le2^{\deg g_1+\cdots+\deg g_k}\|f\|_2$. A factor can have larger
  coefficients than $f$: $\Phi_{105}$ divides $x^{105}-1$ and has the coefficient $-2$. Mathlib
  proves the first inequality for complex polynomials, Landau's inequality $M(f)\le\|f\|_2$,
  multiplicativity of $M$, $|\mathop{\mathrm{lc}}(h)|\le M(h)$, and $M(h)\ge1$ for nonzero
  integer $h$. A short argument: if $f=gh$, then
  $M(g)=M(f)/M(h)\le M(f)/|\mathop{\mathrm{lc}}(h)|$
  $=|\mathop{\mathrm{lc}}(g)/\mathop{\mathrm{lc}}(f)|\,M(f)$
  and $M(f)\le\|f\|_2$; summing $|b_j|\le\binom mjM(g)$ gives $L(g)\le2^mM(g)$, and for the
  product $L(g_1)\cdots L(g_k)\le2^{\sum\deg g_i}M(g_1\cdots g_k)\le2^{\sum\deg g_i}M(f)$, since
  the cofactor has Mahler measure at least $1$. The $\Phi_{105}$ example is a finite
  computation with TauCeti's coefficient list.

* **10.7. The Zassenhaus method and Swinnerton-Dyer polynomials.** Let $f\in\mathbb Z[x]$ be
  primitive and squarefree, and let $p$ be a prime not dividing
  $\mathop{\mathrm{lc}}(f)\mathrm{Disc}(f)$. The irreducible factors of $f$ in $\mathbb Z[x]$
  are found by factoring $f$ modulo $p$, lifting the factors to a modulus $p^l$ larger than
  twice $|\mathop{\mathrm{lc}}(f)|$ times the coefficient bound of item 10.6, and testing, for
  subsets of the lifted factors, whether $\mathop{\mathrm{lc}}(f)$ times their product, reduced
  to coefficients of absolute value less than $p^l/2$, gives a factor of $f$ after removal of
  its content. If $p_1,\ldots,p_k$ are the first $k$ primes, the Swinnerton-Dyer polynomial
  $S_k=\prod_{\epsilon\in\{\pm1\}^k}(x+\epsilon_1\sqrt{p_1}+\cdots+\epsilon_k\sqrt{p_k})$ lies
  in $\mathbb Z[x]$, is monic of degree $2^k$ and irreducible over $\mathbb Q$, and for every
  prime $p$ its image in $\mathbb F_p[x]$ is a product of irreducible factors of degree at most
  $2$, hence of at least $2^{k-1}$ factors. TauCeti proves $[\mathbb
  Q(\sqrt{p_1},\ldots,\sqrt{p_k}):\mathbb Q]=2^k$ for distinct primes. The correctness of the
  recombination step (every true factor is recovered from a subset of the lifted factors) and
  the properties of $S_k$ are absent. For $S_k$: integrality and irreducibility follow from the
  Galois action on the multiquadratic field of degree $2^k$, and the factorization modulo $p$
  from the fact that every element of $\mathbb F_p$ has a square root in $\mathbb F_{p^2}$, so
  that $S_k$ splits over $\mathbb F_{p^2}$.

* **10.8. Lattice reduction and the LLL algorithm.** Let $b_1,\ldots,b_n$ be a basis of a
  lattice $L\subset\mathbb R^n$ with Gram–Schmidt orthogonalization $b_1^*,\ldots,b_n^*$ and
  $\mu_{ij}=\langle b_i,b_j^*\rangle/\langle b_j^*,b_j^*\rangle$. The basis is LLL-reduced if
  $|\mu_{ij}|\le\frac12$ for $1\le j<i\le n$ and
  $\|b_i^*+\mu_{i,i-1}b_{i-1}^*\|^2\ge\frac34\|b_{i-1}^*\|^2$ for $1<i\le n$. Then
  $\|b_j\|^2\le2^{i-1}\|b_i^*\|^2$ for $j\le i$, and $\|b_1\|\le2^{(n-1)/2}\|x\|$ for every
  $x\in L\setminus\{0\}$. From any basis of a lattice $L\subset\mathbb Z^n$ with $\|b_i\|\le A$
  an LLL-reduced basis is computed with $O(n^4\log A)$ arithmetic operations on integers of
  binary length $O(n\log A)$, and every primitive $f\in\mathbb Z[x]$ of degree $n$ is factored
  in $\mathbb Z[x]$ by a deterministic algorithm using $O(n^6+n^5\log\|f\|_2)$ operations on
  integers of binary length $O(n^3+n^2\log\|f\|_2)$. Mathlib supplies Gram–Schmidt
  orthogonalization and discrete $\mathbb Z$-lattices; LLL-reduced bases are not defined. The
  inequalities for LLL-reduced bases are the precise mathematical gap; the existence of
  LLL-reduced bases, which follows from the termination of the reduction, is a further
  mathematical statement, and the running-time bounds of the reduction and of the factorization
  algorithm need a cost model.

* **10.10. Factoring over algebraic number fields (norm method).** Let $K$ be a field of
  characteristic $0$, $\alpha$ algebraic over $K$ with minimal polynomial $P$ of degree $n$ and
  conjugates $\alpha_1,\ldots,\alpha_n$, and write $f\in K(\alpha)[x]$ as $f=F(x,\alpha)$ with
  $F\in K[x,y]$ of degree less than $n$ in $y$. The norm $N(f)=\prod_iF(x,\alpha_i)\in K[x]$
  equals $\mathrm{Res}_y(P,F)$ and is multiplicative. If $f$ is irreducible over $K(\alpha)$,
  $N(f)$ is a power of an irreducible polynomial of $K[x]$. If $f$ is squarefree,
  $N(f(x-s\alpha))$ is squarefree for all but finitely many $s\in K$. If $N(f)$ is squarefree
  with irreducible factorization $N(f)=G_1\cdots G_k$ in $K[x]$, then
  $f=\prod_i\gcd(f,G_i)$, the gcds taken in $K(\alpha)[x]$, is the factorization of $f$ into
  irreducible polynomials over $K(\alpha)$, up to a constant factor. Mathlib and TauCeti prove
  that the norm is the resultant, through the root-product formula for resultants and the
  norm on $R[y]/(g)$. Multiplicativity follows from that of the algebraic norm; the
  irreducible-power property, the squarefree shift and the gcd factorization are the gap.

## 11. Galois theory of polynomial equations

Mathlib supplies splitting fields with their embedding property and uniqueness over the base field, the Galois group of a polynomial with its faithful action on the roots, the fundamental theorem of Galois theory, Kummer theory for irreducible $x^n-a$ and the characterization of cyclic extensions, the direction "solvable by radicals implies solvable Galois group", the simplicity of $A_n$ and the non-solvability of $S_n$ for $n\ge5$, the prime-degree criterion for $S_p$ over $\mathbb Q$, Frobenius generators for finite fields, and the Galois group of cyclotomic extensions. TauCeti supplies the orbit and stabilizer dictionary, $|\mathop{\mathrm{Gal}}(f/F)|\mid n!$, the square root of the discriminant and the discriminant test for $A_n$, the classification of cubics and quartics by discriminant and resolvent cubic, cyclic radical extensions and the degree of Kummer fields, the cycle type of the Frobenius, Dedekind's theorem on reduction modulo $p$, and the Chebotarev density theorem for splitting types. Items 11.2 and 11.3 are covered. Items 11.1, 11.4, 11.5, 11.6, 11.7, 11.8, 11.9 and 11.10 are partly covered: existence and uniqueness of splitting fields, the cubic and quartic Galois groups, Kummer extensions and the degree of Kummer fields, one direction of Galois's theorem, the prime-degree criterion, Dedekind's theorem and Chebotarev density for prime ideals, and the cyclotomic Galois group are present. Missing are the extension of isomorphisms to splitting fields and $[E:F]\mid n!$ in general, the formulas of Cardano and Ferrari, Lagrange resolvents and the Kummer correspondence, the converse direction of Galois's theorem, the general polynomial and the Abel–Ruffini theorem, the Frobenius density theorem for factorizations modulo $p$, and the Gauss–Wantzel theorem.

Sources: [mathematical synopsis](SYNOPSIS.md#11-galois-theory-of-polynomial-equations); [coverage inventory](STRUCTURE.md#11-galois-theory-of-polynomial-equations).

* **11.1. Splitting fields.** Let $f\in F[x]$ have degree $n\ge1$. A splitting field
  $E=F(\alpha_1,\ldots,\alpha_n)$ of $f$, with
  $f=\mathop{\mathrm{lc}}(f)(x-\alpha_1)\cdots(x-\alpha_n)$ in $E[x]$, exists. If
  $\sigma\colon F\to F'$ is a field isomorphism and $E$, $E'$ are splitting fields of $f$ over
  $F$ and of $\sigma(f)$ over $F'$, then $\sigma$ extends to an isomorphism $E\to E'$; any two
  splitting fields of $f$ over $F$ are isomorphic over $F$. The degree $[E:F]$ divides $n!$.
  Mathlib proves existence, uniqueness over $F$ and the embedding of a splitting field into any
  extension over which $f$ splits; TauCeti proves that the order of the Galois group divides
  $n!$, which is $[E:F]\mid n!$ for separable $f$. The selected gap is the extension of
  $\sigma$ to an isomorphism and $[E:F]\mid n!$ without separability. A short argument: view
  $F'$ and $E'$ as $F$-algebras through $\sigma$; then $E'$ is a splitting field of $f$ over
  $F$, Mathlib's embedding gives an $F$-algebra map $E\to E'$, and it is onto because its image
  contains the roots of $\sigma(f)$, which generate $E'$. For the degree, argue by induction on
  $n$ over all fields: if $f$ is irreducible, adjoin a root $\alpha$, so $[F(\alpha):F]=n$ and
  $E$ is a splitting field of $f/(x-\alpha)$ over $F(\alpha)$; if $f=gh$ with
  $\deg g=k$, $0<k<n$, then $E$ contains a splitting field $E_g$ of $g$ and is a splitting field
  of $h$ over $E_g$, and $k!\,(n-k)!$ divides $n!$.

* **11.4. Cubic equations.** Let $\mathop{\mathrm{char}}F\ne2,3$. The substitution
  $x\mapsto x-a/3$ turns $x^3+ax^2+bx+c$ into $f=x^3+px+q$ with the same splitting field, and
  the discriminant of $f$ is $-4p^3-27q^2$. In an extension containing a primitive cube root of
  unity $\omega$, choose $u,v$ with $u^3+v^3=-q$ and $uv=-p/3$; then the roots of $f$ are
  $u+v$, $\omega u+\omega^2v$ and $\omega^2u+\omega v$ (Cardano). If $f$ is irreducible, then
  $\mathop{\mathrm{Gal}}(f/F)$ is $A_3\cong C_3$ when $-4p^3-27q^2$ is a square in $F$ and
  $S_3$ otherwise; over $\mathbb Q$ the group of $x^3-3x+1$ is $A_3$ and that of $x^3-x+1$ is
  $S_3$. Mathlib has the cubic discriminant formula; TauCeti proves that the shift preserves
  the splitting field and the Galois group, and decides between $A_3$ and $S_3$ by the
  discriminant away from characteristic $2$, with the examples $x^3-3x-1$ and $x^3-2$. The
  selected gap is Cardano's formula, with the two synopsis examples. A short argument: with
  $u,v$ as stated, $(u+v)^3=u^3+v^3+3uv(u+v)=-q-p(u+v)$, and the same computation applies to
  $\omega u+\omega^2v$ and $\omega^2u+\omega v$ because $(\omega u)(\omega^2v)=uv$ and
  $(\omega u)^3=u^3$; the three values are the three roots because their sum is $0$, their
  pairwise products sum to $-3uv=p$ and their product is $u^3+v^3=-q$. For the examples,
  compute the discriminants $81$ and $-23$ and check irreducibility by the rational root test.

* **11.5. Quartic equations and the resolvent cubic.** Let $\mathop{\mathrm{char}}F\ne2$ and let
  $f=x^4+ax^3+bx^2+cx+d\in F[x]$ have roots $\alpha_1,\ldots,\alpha_4$ in a splitting field,
  with resolvent cubic $R=\prod_{j=1}^3(x-\theta_j)$,
  $\theta_1=\alpha_1\alpha_2+\alpha_3\alpha_4$, $\theta_2=\alpha_1\alpha_3+\alpha_2\alpha_4$,
  $\theta_3=\alpha_1\alpha_4+\alpha_2\alpha_3$. (a) (Ferrari) If $a=0$, then the numbers
  $\beta_j^2$ with $\beta_j=\alpha_1+\alpha_j$ ($j=2,3,4$) are the roots of
  $x^3+2bx^2+(b^2-4d)x-c^2$, $\beta_2\beta_3\beta_4=-c$ and
  $\alpha_1=\frac12(\beta_2+\beta_3+\beta_4)$, and similarly for the other roots. TauCeti proves
  the formula $R=x^3-bx^2+(ac-4d)x-(a^2d-4bd+c^2)$, the equality of the discriminants of $f$ and
  $R$, and the classification (b) of the Galois group into $S_4$, $A_4$, $V_4$, $D_4$, $C_4$ by
  the discriminant, the roots of $R$ and irreducibility over $F(\delta)$, with examples. The
  selected gap is Ferrari's reduction (a), together with the example $x^4-10x^2+1$ (group
  $V_4$). A short argument: with $a=0$, $\sum\alpha_i=0$ gives
  $\beta_2=\alpha_1+\alpha_2=-(\alpha_3+\alpha_4)$, so $\beta_2^2=-(\alpha_1+\alpha_2)
  (\alpha_3+\alpha_4)=\theta_1-b$, and similarly $\beta_3^2=\theta_2-b$, $\beta_4^2=\theta_3-b$;
  substituting $x\mapsto x+b$ in $R$ gives the stated cubic. The product $\beta_2\beta_3\beta_4$
  and the sum $\beta_2+\beta_3+\beta_4=3\alpha_1+(\alpha_2+\alpha_3+ \alpha_4)=2\alpha_1$ are
  polynomial identities in the roots, checked by Vieta's formulas.

* **11.6. Cyclic extensions, Lagrange resolvents and Kummer theory.** Let $n\ge1$ and let $F$
  contain a primitive $n$-th root of unity $\zeta$, $\mu_n=\langle\zeta\rangle$. (c) If $\sigma$
  generates $\mathop{\mathrm{Gal}}(E/F)$, cyclic of order $n$, then for $y\in E$ and
  $\eta\in\mu_n$ the resolvent $(\eta,y)=\sum_{k=0}^{n-1}\eta^k\sigma^k(y)$ satisfies
  $\sigma((\eta,y))=\eta^{-1}(\eta,y)$, so $(\eta,y)^n\in F$, and
  $y=\frac1n\sum_{\eta\in\mu_n}(\eta,y)$. (d) In a fixed algebraic closure, $B\mapsto
  F(B^{1/n})$ is an inclusion-preserving bijection from the subgroups $B$ with $F^{\times
  n}\subseteq B\subseteq F^\times$ onto the abelian extensions of $F$ whose Galois group has
  exponent dividing $n$; when $B/F^{\times n}$ is finite,
  $\mathop{\mathrm{Gal}}(F(B^{1/n})/F)\cong\mathop{\mathrm{Hom}}(B/F^{\times n},\mu_n)$ and
  $[F(B^{1/n}):F]=|B/F^{\times n}|$. TauCeti proves (a), the radical extension $F(\alpha)$,
  $\alpha^n=a$, as a cyclic Galois splitting field of degree $d\mid n$ with $\alpha^d\in F$;
  Mathlib proves (b), that a cyclic extension of degree $n$ is generated by an $n$-th root; and
  TauCeti proves that $F(B^{1/n})$ is abelian of exponent dividing $n$ with degree $[B:F^{\times
  n}]$. The selected gap is the Lagrange resolvent identities (c) and the Kummer correspondence
  (d) as a bijection with the isomorphism
  $\mathop{\mathrm{Gal}}(F(B^{1/n})/F)\cong\mathop{\mathrm{Hom}}(B/F^{\times n},\mu_n)$. A short
  argument for (c): $\sigma$ shifts the summands, $\sigma^n=1$ and $\eta^n=1$; the identity for
  $y$ is the orthogonality $\sum_{\eta\in\mu_n}\eta^k=0$ for $n\nmid k$. For (d) the Kummer
  pairing $\langle\tau,b\rangle=\tau(\beta)/\beta$, $\beta^n=b$, which TauCeti already uses for
  the degree, gives the injection of the Galois group into the characters; the degree equality
  makes it bijective, and injectivity of $B\mapsto F(B^{1/n})$ needs the converse that $b\in
  F^\times$ with $F(b^{1/n})\subseteq F(B^{1/n})$ lies in $B$, which is the main step;
  surjectivity needs that every abelian extension of exponent dividing $n$ is generated by
  $n$-th roots of elements of $F$, which follows from item 11.6(b) applied to its finite cyclic
  subextensions.

* **11.7. Solvability by radicals.** Let $\mathop{\mathrm{char}}F=0$. An extension $E/F$ is
  radical if there is a tower $F=F_0\subseteq\cdots\subseteq F_r=E$ with
  $F_i=F_{i-1}(\beta_i)$ and $\beta_i^{n_i}\in F_{i-1}$, and a nonzero $f\in F[x]$ is solvable
  by radicals if a splitting field of $f$ is contained in a radical extension of $F$. Then $f$
  is solvable by radicals over $F$ if and only if $\mathop{\mathrm{Gal}}(f/F)$ is solvable.
  The groups $S_n$ with $n\le4$ are solvable, so every polynomial of degree at most $4$ is
  solvable by radicals; for $n\ge5$, $A_n$ is simple and $S_n$ is not solvable. Mathlib defines
  the field of elements solvable by radicals as a closure under $n$-th roots and proves that
  an irreducible polynomial with a root in it has a solvable Galois group; it proves the group
  statements for $n\ge5$, and TauCeti proves that the Galois group of a polynomial of degree at
  most $4$ is solvable. The selected gap is the converse direction, that a polynomial with
  solvable Galois group in characteristic $0$ is solvable by radicals, with its consequence for
  degree at most $4$, and the comparison of radical towers with Mathlib's closure formulation.
  It needs the adjunction of roots of unity, a composition series of the Galois group with
  cyclic factors, and item 11.6(b) for each cyclic step.

* **11.8. The general polynomial and the theorem of Abel and Ruffini.** Let
  $t_1,\ldots,t_n$ be independent indeterminates over $F$ and $s_1,\ldots,s_n$ their
  elementary symmetric polynomials. Then $s_1,\ldots,s_n$ are algebraically independent over
  $F$, the extension $F(t_1,\ldots,t_n)/F(s_1,\ldots,s_n)$ is Galois with group $S_n$ acting by
  permuting the $t_i$, and $\prod_i(x-t_i)$ is irreducible over $F(s_1,\ldots,s_n)$ with Galois
  group $S_n$; equivalently $x^n+a_1x^{n-1}+\cdots+a_n$ has Galois group $S_n$ over
  $F(a_1,\ldots,a_n)$. If $\mathop{\mathrm{char}}F=0$ and $n\ge5$, the general polynomial of
  degree $n$ is not solvable by radicals over $F(a_1,\ldots,a_n)$. If $f\in\mathbb Q[x]$ is
  irreducible of prime degree $p$ with exactly two nonreal roots, then
  $\mathop{\mathrm{Gal}}(f/\mathbb Q)\cong S_p$; thus $x^5-4x+2$, $x^5-6x+3$ and $x^5-10x+5$
  have Galois group $S_5$ and are not solvable by radicals. TauCeti proves the algebraic
  independence, and Mathlib proves the prime-degree criterion and the non-solvability of $S_n$
  for $n\ge5$. The selected gap is the Galois group $S_n$ of the general polynomial and the
  Abel–Ruffini theorem for it, together with the three quintic examples. The Galois statement
  needs Artin's theorem for the action of $S_n$ on $F(t_1,\ldots,t_n)$ and the identification
  of its fixed field with $F(s_1,\ldots,s_n)$; the Abel–Ruffini theorem then follows from
  Mathlib's direction of Galois's theorem and the non-solvability of $S_n$. The examples follow
  from Eisenstein's criterion, a count of real roots by sign changes and the prime-degree
  criterion.

* **11.9. Finite fields and reduction modulo a prime.** (a) If $f\in\mathbb F_q[x]$ is separable
  with irreducible factors of degrees $d_1,\ldots,d_r$, then $\mathop{\mathrm{Gal}}(f/\mathbb
  F_q)$ is cyclic of order $\mathop{\mathrm{lcm}}(d_1,\ldots, d_r)$, generated by the Frobenius
  $y\mapsto y^q$, which permutes the roots with cycle type $(d_1,\ldots,d_r)$. (b) Let
  $f\in\mathbb Z[x]$ be monic of degree $n$ and $p$ a prime with $\bar f\in\mathbb F_p[x]$
  separable and a product of distinct irreducible factors of degrees $d_1,\ldots,d_r$. Then
  $\mathop{\mathrm{Gal}}(f/\mathbb Q)$ contains an element of cycle type $(d_1,\ldots,d_r)$;
  more precisely, under a suitable bijection between the roots of $f$ and those of $\bar f$,
  $\mathop{\mathrm{Gal}}(\bar f/\mathbb F_p)$ is a subgroup of $\mathop{\mathrm{Gal}}(f/\mathbb
  Q)$. (c) If $f$ is separable over $\mathbb Q$, then for each cycle type $\lambda$ the
  proportion of primes $p\le X$ for which $\bar f$ is separable with factorization pattern
  $\lambda$ tends to the proportion of elements of $\mathop{\mathrm{Gal}}(f/\mathbb Q)$ of cycle
  type $\lambda$. Mathlib proves that the Frobenius generates the cyclic Galois group of a
  finite extension of finite fields; TauCeti proves the cycle-type statement of (a), Dedekind's
  theorem (b) in the form of an element of the given cycle type, attached to a Frobenius
  element, and the Chebotarev density theorem in natural density for Frobenius classes and for
  splitting types of prime ideals. The selected gap is the order $\mathop{\mathrm{lcm}}(d_i)$ in
  (a), the subgroup statement in (b) and the density statement (c) for factorization patterns. A
  short argument: in (a) the Galois group is generated by the Frobenius, and the order of a
  permutation is the least common multiple of its cycle lengths. In (b) the decomposition group
  at a prime above $p$ is generated by a Frobenius element whose action on the roots matches the
  Frobenius of $\mathbb F_p$ under reduction. For (c), apply TauCeti's Chebotarev theorem over
  $\mathbb Q$ to the splitting field of $f$: by Dedekind's theorem the primes
  $p\nmid\mathop{\mathrm{disc}}f$ with pattern $\lambda$ are the union of the Frobenius fibres
  of the conjugacy classes of cycle type $\lambda$, finitely many primes do not change the
  density, and prime ideals of $\mathbb Z$ counted by norm are the primes $p\le X$.

* **11.10. Cyclotomic extensions and regular polygons.** (b) (Gauss–Wantzel) For $n\ge3$ the
  regular $n$-gon can be constructed with ruler and compass if and only if $\varphi(n)$ is a
  power of $2$, if and only if $n=2^kp_1\cdots p_r$ with $k\ge0$ and distinct Fermat primes
  $p_i=2^{2^m}+1$. Mathlib proves part (a): $F(\zeta)$ is the splitting field of $x^n-1$, its
  Galois group embeds in $(\mathbb Z/n\mathbb Z)^\times$, and over $\mathbb Q$ this is an
  isomorphism with $[\mathbb Q(\zeta):\mathbb Q]=\varphi(n)$; it also has Fermat numbers. The
  selected gap is (b). It needs a definition of constructible numbers, for instance the smallest
  subfield of $\mathbb C$ closed under square roots, the characterization of constructible $z$
  as lying in a tower of quadratic extensions, and the fact that a Galois extension of degree
  $2^m$ is such a tower because $2$-groups have normal series with factors of order $2$; the
  number-theoretic equivalence follows from the multiplicativity of $\varphi$,
  $\varphi(p^e)=p^{e-1}(p-1)$ and the fact, proved in Mathlib, that a prime $2^j+1$ has $j$ a
  power of $2$; the direction from constructibility to $\varphi(n)$ a power of $2$ uses that an
  element of a tower of quadratic extensions of $\mathbb Q$ has degree a power of $2$.

## 12. Polynomials in several variables: monomial orders and Gröbner bases

Mathlib supplies the Hilbert basis theorem, monomial orders with lex and grlex, the leading data of a polynomial with $\mathop{\mathrm{lm}}(fg)=\mathop{\mathrm{lm}}(f)\mathop{\mathrm{lm}}(g)$, Dickson's lemma as the well-quasi-ordering of $\mathbb N^n$, membership in monomial ideals, and division with remainder. TauCeti supplies grevlex and a theory of Gröbner bases over commutative rings: generation, unique normal forms, ideal membership, finite existence, the basis of standard monomials, Buchberger's criterion, termination and correctness of S-polynomial completion for every choice of pairs, existence and uniqueness of reduced Gröbner bases, the elimination theorem, and the equality of the Hilbert functions of a homogeneous ideal and of its ideal of leading terms. Items 12.1 and 12.3 are covered. Items 12.2, 12.4, 12.5, 12.6, 12.7 and 12.8 are partly covered. Missing are Buchberger's first criterion, the extension theorem, the Hilbert polynomial and its geometric meaning, and the degree bounds.

Sources: [mathematical synopsis](SYNOPSIS.md#12-polynomials-in-several-variables-monomial-orders-and-gröbner-bases); [coverage inventory](STRUCTURE.md#12-polynomials-in-several-variables-monomial-orders-and-gröbner-bases).

* **12.5. Buchberger's first criterion.** Let $F$ be a field and fix a monomial order on
  $F[x_1,\ldots,x_n]$. If $g,h$ are nonzero and $\mathop{\mathrm{lm}}(g)$ and
  $\mathop{\mathrm{lm}}(h)$ are coprime, then $S(g,h)$ reduces to $0$ modulo $\{g,h\}$: it has
  remainder $0$ on division by $\{g,h\}$. TauCeti proves Buchberger's criterion in both
  directions and the termination and correctness of S-polynomial completion for every choice
  of pairs and remainders, which together are the rest of item 12.5. The selected gap is the
  first criterion, which justifies skipping pairs in the algorithm. A short argument: with
  monic $g=x^\alpha+g'$, $h=x^\beta+h'$ and $\gcd(x^\alpha,x^\beta)=1$, one has
  $S(g,h)=x^\beta g-x^\alpha h=g'h-h'g$ after cancellation, and the leading monomials of
  $h'g$ and $g'h$ cannot coincide, so $g'h-h'g$ is a standard representation with respect to
  $\{g,h\}$, that is, $0$ is a remainder in TauCeti's sense.

* **12.7. Extension theorem.** Let $F$ be algebraically closed, let
  $I=\langle f_1,\ldots,f_s\rangle\subseteq F[x_1,\ldots,x_n]$, and write
  $f_i=c_i(x_2,\ldots,x_n)\,x_1^{N_i}+(\text{terms of lower degree in }x_1)$ with $c_i\ne0$.
  If $(a_2,\ldots,a_n)$ is a common zero of $I_1=I\cap F[x_2,\ldots,x_n]$ and not a common
  zero of $c_1,\ldots,c_s$, then there is $a_1\in F$ with $(a_1,a_2,\ldots,a_n)$ a common zero
  of $I$. TauCeti proves the elimination theorem for lex, the other half of item 12.7, and
  Mathlib supplies resultants. The extension theorem itself, with its proof by resultants of
  $f_1$ and $\sum_{i\ge2}u_if_i$ in an auxiliary indeterminate, is absent.

* **12.8. Hilbert polynomial.** Let $F$ be a field, $S=F[x_0,\ldots,x_n]$ and $I\subseteq S$
  a homogeneous ideal, with Hilbert function $\mathrm{HF}_I(s)=\dim_F(S/I)_s$. There is a
  polynomial $\mathrm{HP}_I\in\mathbb Q[s]$ of degree at most $n$ with
  $\mathrm{HF}_I(s)=\mathrm{HP}_I(s)$ for all sufficiently large $s$. If $F$ is algebraically
  closed and the projective zero set $V(I)\subseteq\mathbb P^n(F)$ is nonempty, then
  $\deg\mathrm{HP}_I=\dim V(I)$; and $V(I)=\varnothing$ if and only if $\mathrm{HP}_I=0$.
  TauCeti proves that $I$ and $\langle\mathop{\mathrm{lt}}(I)\rangle$ have the same Hilbert
  function and that it counts the standard monomials of each degree, for every monomial
  order. The existence of the Hilbert polynomial is then a statement about monomial ideals,
  proved by induction on the number of generators or on $n$; the dimension statements need a
  notion of dimension of projective varieties and are the substantial part of the gap.

* **12.9. Degree bounds.** Let $F$ be a field and $I=\langle f_1,\ldots,f_s\rangle\subseteq
  F[x_1,\ldots,x_n]$ with $\deg f_i\le d$. Then the polynomials of the reduced Gröbner basis of
  $I$, for any monomial order, have degrees bounded by a function of $n$ and $d$ alone, and each
  $f\in I$ can be written $f=\sum_iq_if_i$ with $\deg q_i\le\deg f+B$ for a bound $B$ depending
  on $n$ and $d$ alone; both bounds are independent of $s$ and of the coefficients and doubly
  exponential in $n$. Doubly exponential growth occurs (Mayr–Meyer). The libraries supply
  Gröbner bases and division but no degree bound. The selected gap is the upper bound, in the
  form of Hermann's bound for cofactors and a doubly exponential bound for reduced Gröbner
  bases; the Mayr–Meyer construction is part of the entry but is a complexity lower bound of a
  different character.

## 13. The Nullstellensatz, Bézout's theorem and the polynomial method

Mathlib supplies the strong Nullstellensatz over an algebraically closed extension, the Galois connection between ideals and point sets, the maximal ideals of $K[x]$ as vanishing ideals of points, the Schwartz–Zippel lemma over integral domains and Alon's Combinatorial Nullstellensatz; TauCeti supplies the weak Nullstellensatz and local intersection multiplicities as lengths of quotients by two equations. Items 13.8 and 13.9 are covered; items 13.1 and 13.2 are partly covered (the weak and strong Nullstellensatz are present; the description of maximal ideals by generators, the Gröbner decision and the bijection between radical ideals and varieties are not stated). Missing are the Rabinowitsch trick, the finiteness theorem, multiplicities of zeros and Stickelberger's theorem, and Bézout's theorem.

Sources: [mathematical synopsis](SYNOPSIS.md#13-the-nullstellensatz-bézouts-theorem-and-the-polynomial-method); [coverage inventory](STRUCTURE.md#13-the-nullstellensatz-bézouts-theorem-and-the-polynomial-method).

* **13.3. Radical membership.** For any field $F$ and $f,f_1,\ldots,f_s\in
  F[x_1,\ldots,x_n]$, $f\in\sqrt{\langle f_1,\ldots,f_s\rangle}$ if and only if
  $1\in\langle f_1,\ldots,f_s,1-yf\rangle\subseteq F[x_1,\ldots,x_n,y]$. Mathlib supplies the
  strong Nullstellensatz and the presentation of the localization $A_f$ as $A[y]/(fy-1)$.
  A short argument: with $A=F[x]/\langle f_1,\ldots,f_s\rangle$, the quotient
  $F[x,y]/\langle f_1,\ldots,f_s,1-yf\rangle$ is $A[y]/(1-y\bar f)\cong A_{\bar f}$, which is
  the zero ring exactly when $\bar f$ is nilpotent in $A$, that is, when $f$ lies in the
  radical. The statement holds over every commutative ring and needs no Nullstellensatz; the
  decision of radical membership by a Gröbner basis computation in $n+1$ variables, also
  asserted by the synopsis, then follows from the membership test of item 12.4.

* **13.4. Finiteness theorem.** Let $F$ be a field, $I\subseteq F[x_1,\ldots,x_n]$ an ideal
  and fix a monomial order. The following are equivalent: (i) for each $i$ some power
  $x_i^{m_i}$ lies in $\langle\mathop{\mathrm{lt}}(I)\rangle$; (ii) there are only finitely
  many standard monomials; (iii) $F[x]/I$ is finite-dimensional over $F$; (iv) for each $i$,
  $I$ contains a nonzero polynomial in $x_i$ alone; (v) $V_{\overline F}(I)$ is finite. If
  they hold, then $\#V_{\overline F}(I)\le\dim_FF[x]/I$, and if $F$ is algebraically closed,
  equality holds if and only if $I$ is radical. TauCeti supplies the basis of $F[x]/I$ by
  standard monomials, which gives (i)$\Leftrightarrow$(ii)$\Leftrightarrow$(iii), and Mathlib
  supplies the Nullstellensatz, quasi-finite algebras and the splitting of reduced Artinian
  rings into fields. The equivalence with (iv) and (v), the inequality and the radical
  criterion for equality are absent.

* **13.5. Multiplicities of zeros.** Let $F$ be algebraically closed and $I\subseteq
  F[x_1,\ldots,x_n]$ an ideal with $F[x]/I$ finite-dimensional and $V(I)=\{p_1,\ldots,p_m\}$.
  With $\mathcal O_p$ the local ring at $p$ and $m(p)=\dim_F\mathcal O_p/I\mathcal O_p$, one
  has $F[x]/I\cong\prod_i\mathcal O_{p_i}/I\mathcal O_{p_i}$, so
  $\dim_FF[x]/I=\sum_im(p_i)$, and for $h\in F[x]$ the multiplication map $m_h$ on $F[x]/I$
  has characteristic polynomial $\prod_i(u-h(p_i))^{m(p_i)}$ (Stickelberger). The libraries
  supply Artinian rings, localization and TauCeti's lengths of quotients by two equations;
  the decomposition, the multiplicity count and Stickelberger's theorem are absent.

* **13.6. Bézout's theorem for plane curves.** Let $F$ be algebraically closed and
  $f,g\in F[x,y,z]$ homogeneous of degrees $m,n\ge1$ with no common factor of positive
  degree. Then $f$ and $g$ have finitely many common zeros in $\mathbb P^2(F)$ and
  $\sum_pI_p(f,g)=mn$, where $I_p(f,g)\ge1$ is the multiplicity of item 13.5 of the ideal
  $\langle f,g\rangle$ in an affine chart containing $p$. For any field $F$, nonzero
  $f,g\in F[x,y]$ without common factor of positive degree have at most $\deg f\cdot\deg g$
  common zeros in $\overline F^{\,2}$. TauCeti supplies local intersection multiplicities as
  lengths, with symmetry, positivity and additivity, and the fact that two projective plane
  curves meet; Mathlib supplies resultants. Neither form of the theorem is present.

* **13.7. Bézout's theorem for $n$ equations.** Let $F$ be algebraically closed and
  $f_1,\ldots,f_n\in F[x_1,\ldots,x_n]$ of total degrees $d_1,\ldots,d_n\ge1$ whose leading
  forms have no common zero in $F^n$ other than $0$. Then
  $\dim_FF[x]/\langle f_1,\ldots,f_n\rangle=d_1\cdots d_n$, so the system has exactly
  $d_1\cdots d_n$ solutions counted with multiplicity and at most $d_1\cdots d_n$ distinct
  ones. TauCeti supplies the Hilbert series of a quotient by a homogeneous regular sequence,
  $\prod_i(1-t^{d_i})/(1-t)^n$; the regularity of the leading forms under the hypothesis, the
  passage from the leading forms to $f_1,\ldots,f_n$, and the count are absent.

## 14. Invariants of finite groups

TauCeti, building on Mathlib's integrality of a ring over its invariants, supplies the Reynolds operator, Noether's finiteness theorem in every characteristic, Noether's degree bound in characteristic $0$, Molien's formula whenever $|G|$ is invertible, separation of orbits by invariants, the Chevalley–Shephard–Todd theorem with freeness and uniqueness of degrees whenever $|G|$ is invertible, and its converse and the degree formulas in characteristic $0$; it also proves the Hilbert–Nagata finiteness theorem for linearly reductive groups and the linear reductivity of $SL_n$ in characteristic $0$. Item 14.2 is covered. Items 14.1, 14.3, 14.4, 14.5 and 14.6 are partly covered; for 14.1, 14.4 and 14.5 the missing parts (spanning by symmetrized monomials and $n$ algebraically independent invariants, the expansion of the Molien series at $t=1$, surjectivity of the orbit map onto the variety of relations) are short consequences of library results. Missing are the Fleischmann–Fogarty bound, the converse and the degree formulas in positive characteristic, the Cohen–Macaulay property, and the classical invariants of binary forms.

Sources: [mathematical synopsis](SYNOPSIS.md#14-invariants-of-finite-groups); [coverage inventory](STRUCTURE.md#14-invariants-of-finite-groups).

* **14.3. Noether's degree bound (Fleischmann–Fogarty).** Let $K$ be a field and
  $G\subseteq GL_n(K)$ finite with $|G|$ invertible in $K$. Then $K[x]^G$ is generated as a
  $K$-algebra by homogeneous invariants of degree at most $|G|$. TauCeti proves this over
  $\mathbb Q$-algebras, with generators the orbit sums of the monomials of degree at most
  $|G|$, by Noether's argument through Newton's identities. The selected gap is the case of
  positive characteristic not dividing $|G|$; Noether's argument extends to characteristic
  greater than $|G|$, and in general the proof of Fleischmann and Fogarty works with the ideal
  generated by invariants of positive degree.

* **14.6. Chevalley–Shephard–Todd theorem.** Let $K$ be a field and $G\subseteq GL_n(K)$
  finite with $|G|$ invertible in $K$. Then $K[x]^G=K[f_1,\ldots,f_n]$ for algebraically
  independent homogeneous invariants if and only if $G$ is generated by pseudoreflections;
  then $K[x]$ is a free $K[x]^G$-module, the degrees $d_i=\deg f_i$ are determined by $G$,
  $d_1\cdots d_n=|G|$, and $\sum_i(d_i-1)$ is the number of pseudoreflections in $G$; in
  characteristic $0$, $H_G(t)=\prod_i(1-t^{d_i})^{-1}$. TauCeti proves the forward direction,
  freeness, determinacy of the degrees and the form of the Hilbert series whenever $|G|$ is
  invertible, and the converse and the two degree formulas in characteristic $0$, the latter by
  comparing expansions of Molien's formula. The selected gap is the converse and the two
  degree formulas in positive characteristic not dividing $|G|$. A short argument for the
  product: TauCeti shows that for a faithful action the coinvariant algebra has dimension
  $|G|$, and that the basic invariants form a homogeneous regular sequence, so the Hilbert
  series of the coinvariant algebra is $\prod_i(1-t^{d_i})/(1-t)^n$ and its value at $t=1$
  is $\prod_id_i$. The converse (Serre) and the sum formula need separate arguments.

* **14.7. Cohen–Macaulay property and Hironaka decomposition (Hochster–Eagon).** Let $K$ be
  a field and $G\subseteq GL_n(K)$ finite with $|G|$ invertible in $K$. Homogeneous primary
  invariants $\theta_1,\ldots,\theta_n$, over whose subalgebra $K[\theta]$ the ring $K[x]^G$
  is a finitely generated module, exist and are algebraically independent, and $K[x]^G$ is a
  free $K[\theta]$-module, $K[x]^G=\bigoplus_{j=1}^sK[\theta]\eta_j$ with homogeneous
  secondary invariants $\eta_1=1,\ldots,\eta_s$. In characteristic $0$, with
  $d_i=\deg\theta_i$, $s=d_1\cdots d_n/|G|$ and
  $\sum_jt^{\deg\eta_j}=H_G(t)\prod_i(1-t^{d_i})$. The libraries supply the Reynolds operator,
  Noether finiteness, Molien's formula, Hilbert series of quotients by regular sequences and
  Noether normalization; the existence of homogeneous primary invariants and the freeness
  over $K[\theta]$ are absent.

* **14.8. Invariants of binary forms (Gordan, Hilbert, Cayley–Sylvester).** Let
  $SL_n(\mathbb C)$ act on the forms of degree $d$ in $n$ variables by linear substitution,
  and hence on polynomials in their coefficients. The algebra of invariants is finitely
  generated. For $n=2$ the number of linearly independent invariants of degree $k$ is
  $p(k,d;dk/2)-p(k,d;dk/2-1)$, where $p(k,d;N)$ is the number of partitions of $N$ into at most
  $k$ parts each at most $d$ (and $0$ when $dk$ is odd); this number is symmetric in $d$ and $k$
  (Hermite reciprocity). The invariant algebra is $\mathbb C[\Delta]$ with $\Delta$ the
  discriminant, of degree
  $2$ for $d=2$, $\mathbb C[\Delta]$ with $\Delta$ of degree $4$ for $d=3$, and $\mathbb C[i,j]$
  with $i,j$ algebraically independent of degrees $2$ and $3$ for $d=4$. TauCeti proves
  Hilbert's finiteness theorem for comodule algebras over a linearly reductive Hopf algebra and
  the linear reductivity of $SL_n$ in characteristic $0$. The selected gap is the
  Cayley–Sylvester formula, Hermite reciprocity and the three invariant algebras; finite
  generation follows by a short argument: the coefficients of forms of degree $d$ form a
  finite-dimensional $SL_n$-comodule, TauCeti's theorem applies to its symmetric algebra, and
  over the infinite field $\mathbb C$ the coinvariants are the invariants of the group
  $SL_n(\mathbb C)$, since $SL_n$ is reduced and its $\mathbb C$-points are dense.

## 15. Positive polynomials and sums of squares

Mathlib supplies sums of squares, semireal and formally real rings, preorderings and orderings of rings, and the two- and four-square identities. TauCeti supplies the extension of field preorderings to orderings, orderings of semireal fields, Pfister forms with roundness of the one- and two-fold forms, the univariate sign behaviour at roots over real closed fields, and quantifier elimination over $\mathbb R$. No item of the section is covered or partly covered. Missing are the univariate theorem, Hilbert's theorem on psd forms and its counterexamples, Artin's theorem, Pfister's theorem, the Positivstellensatz, the Artin–Lang theorem and the real Nullstellensatz, and the theorems of Schmüdgen, Putinar and Pólya.

Sources: [mathematical synopsis](SYNOPSIS.md#15-positive-polynomials-and-sums-of-squares); [coverage inventory](STRUCTURE.md#15-positive-polynomials-and-sums-of-squares).

* **15.1. One variable.** Let $R$ be real closed. For $f\in R[x]$ the following are
  equivalent: (i) $f(a)\ge0$ for all $a\in R$; (ii) $f=0$, or $\mathop{\mathrm{lc}}(f)>0$ and
  every real root of $f$ has even multiplicity; (iii) $f=g^2+h^2$ for some $g,h\in R[x]$. In
  particular every sum of squares in $R[x]$, and in $R(x)$, is a sum of two squares. TauCeti
  supplies the sign change at roots of odd multiplicity, the degree bound for irreducible
  polynomials and the constant sign of irreducible quadratics; Mathlib supplies the two-square
  identity. A short argument: (i)$\Rightarrow$(ii) by the sign change at a root of odd
  multiplicity and the sign at $+\infty$; (ii)$\Rightarrow$(iii) by factoring $f$ as
  $\mathop{\mathrm{lc}}(f)$ times squares of linear factors times monic irreducible quadratics
  $(x-c)^2+d^2$, each a sum of two squares, and multiplying with the two-square identity;
  (iii)$\Rightarrow$(i) is immediate. For $R(x)$, clear denominators by $q^2$.

* **15.2. Hilbert's theorem on psd forms.** Let $R$ be real closed, $n\ge1$ and $d\ge2$ even,
  $P_{n,d}$ the psd forms of degree $d$ in $n$ variables and $\Sigma_{n,d}\subseteq P_{n,d}$ the
  sums of squares (equivalently sums of squares of forms of degree $d/2$). Then
  $P_{n,d}=\Sigma_{n,d}$ if and only if $n\le2$, or $d=2$, or $(n,d)=(3,4)$; over $\mathbb R$
  every psd ternary quartic is a sum of three squares of quadratic forms. A polynomial of even
  degree at most $d$ in $n-1$ variables is psd, respectively sos, iff its homogenization is, so
  every psd polynomial in one variable, every psd quadratic polynomial and every psd polynomial
  of degree at most $4$ in two variables is a sum of squares, and for every other number of
  variables and even degree some psd polynomial is not a sum of squares. The libraries supply
  only the notion of a sum of squares and, over $\mathbb R$, the diagonalization of quadratic
  forms, an ingredient of the case $d=2$; the theorem, including the binary and quadratic cases,
  is absent. The ternary quartic case is the hardest part.

* **15.3. Psd polynomials that are not sums of squares.** Let $R$ be real closed. The Motzkin
  polynomial $M(x,y)=1+x^4y^2+x^2y^4-3x^2y^2$ is psd on $R^2$, vanishes at $(\pm1,\pm1)$, is not
  a sum of squares in $R[x,y]$, its homogenization lies in $P_{3,6}\setminus\Sigma_{3,6}$, and
  it equals the stated sum of four squares of rational functions; Robinson's form lies in
  $P_{3,6}\setminus\Sigma_{3,6}$, the Choi–Lam form in $P_{4,4}\setminus\Sigma_{4,4}$, and
  multiplying by even powers of a variable gives elements of $P_{n,d}\setminus\Sigma_{n,d}$ for
  all $n\ge3$, $d\ge6$ and all $n\ge4$, $d\ge4$. Nothing beyond sums of squares is present. A
  short argument for the Motzkin polynomial: psd by the arithmetic–geometric mean inequality
  for $1,x^4y^2,x^2y^4$; in a representation $\sum g_i^2$ the Newton polytope restricts each
  $g_i$ to the monomials $1,xy,x^2y,xy^2$, and comparing the coefficient of $x^2y^2$ gives
  $-3=\sum(\text{coefficient of }xy\text{ in }g_i)^2\ge0$. The four-square identity is a
  polynomial identity.

* **15.4. Artin's theorem (Hilbert's 17th problem).** Let $R$ be real closed. Every psd
  $f\in R[x_1,\ldots,x_n]$ is a sum of squares in $R(x_1,\ldots,x_n)$. More generally, if
  $K\subseteq R$ is a subfield with the induced ordering and $f\in K[x]$ is psd on $R^n$, then
  $f=\sum_ic_ir_i^2$ with $c_i\in K$ positive and $r_i\in K(x)$; for $R=\mathbb R$ it suffices
  that $f\ge0$ on $K^n$. Every $f\in\mathbb Q(x)$ nonnegative wherever defined on $\mathbb Q^n$
  is a sum of squares in $\mathbb Q(x)$. TauCeti supplies the extension of a field preordering to
  an ordering keeping a prescribed element nonnegative; the Artin–Lang theorem (item 15.7),
  which completes Artin's argument, is absent.

* **15.5. Pfister's theorem.** Let $R$ be real closed. Every sum of squares in
  $R(x_1,\ldots,x_n)$ is a sum of $2^n$ squares, so every psd polynomial is a sum of $2^n$
  squares of rational functions. In every field of characteristic $\ne2$ the nonzero sums of
  $2^m$ squares form a multiplicative group. For a real field $F$, $1+x_1^2+\cdots+x_n^2$ is not
  a sum of $n$ squares in $F(x_1,\ldots,x_n)$, so the Pythagoras number $p$ of
  $R(x_1,\ldots,x_n)$ satisfies $n+1\le p\le2^n$. Mathlib has the two- and four-square identities
  and TauCeti the Pfister forms with roundness of the one- and two-fold forms; the general
  multiplicativity (roundness of all Pfister forms), the bound $2^n$ (which needs Tsen–Lang
  type results for $R(i)(x_1,\ldots,x_n)$) and the lower bound are absent.

* **15.6. Positivstellensatz (Krivine 1964, Stengle 1974).** Let $R$ be real closed,
  $S=\{g_1,\ldots,g_s\}\subset R[x_1,\ldots,x_n]$ finite, $K_S=\{a\in
  R^n:g_1(a)\ge0,\ldots,g_s(a)\ge0\}$, $T_S$ the set of sums
  $\sum_{e\in\{0,1\}^s}\sigma_eg_1^{e_1}\cdots g_s^{e_s}$ with sums of squares $\sigma_e\in
  R[x]$, and $f\in R[x]$. Then $f>0$ on $K_S$ iff $pf=1+q$ for some $p,q\in T_S$; $f\ge0$ on
  $K_S$ iff $pf=f^{2m}+q$ for some $m\ge0$, $p,q\in T_S$; $f=0$ on $K_S$ iff $-f^{2m}\in T_S$
  for some $m\ge0$; $K_S=\varnothing$ iff $-1\in T_S$. In general form, for finite families
  $(f_j)$, $(g_k)$, $(h_l)$ the set $\{a:f_j(a)\ge0,\ g_k(a)\ne0,\ h_l(a)=0\}$ is empty iff
  $p+g^2+h=0$ with $p$ in the preordering generated by the $f_j$, $g$ in the monoid generated by
  the $g_k$, $h$ in the ideal generated by the $h_l$. The libraries supply preorderings and the
  extension of field preorderings to orderings; the theorem is absent.

* **15.7. Artin–Lang theorem and real Nullstellensatz.** Let $R$ be real closed. If a finitely
  generated $R$-algebra $A$ has an $R$-algebra homomorphism to a real closed field containing
  $R$, then it has one to $R$; equivalently a finite system of polynomial equations,
  inequalities and strict inequalities over $R$ solvable in a real closed extension of $R$ is
  solvable in $R^n$. For an ideal $I$ of $R[x_1,\ldots,x_n]$, the ideal of polynomials vanishing
  on the real zero set $Z(I)$ is the real radical
  $\{f:f^{2m}+q_1^2+\cdots+q_k^2\in I\text{ for some }m\ge0,\ q_i\in R[x]\}$, the smallest real
  ideal containing $I$; in particular $I=\mathcal I(Z(I))$ iff $I$ is real. TauCeti supplies
  quantifier elimination over $\mathbb R$ and the transfer of univariate roots along
  homomorphisms of real closed fields; the multivariate transfer and the real Nullstellensatz
  are absent. The formalization proves quantifier elimination for the theory of real closed
  fields uniformly in the field (Bochnak–Coste–Roy, Theorem 1.4.2; Basu–Pollack–Roy, Theorem
  2.77; Marker, Theorem 3.3.15), with the projection theorem over every ordered real closed
  field, the transfer principle along embeddings of real closed fields and the multivariate
  transfer of polynomial sign conditions (Basu–Pollack–Roy, Theorem 2.80), and the completeness
  of the theory (Basu–Pollack–Roy, Theorem 2.81; Marker, Corollary 3.3.16)
  ([Semialgebraic](POLY/Semialgebraic.lean)).

* **15.8. Schmüdgen's theorem.** Let $S\subset\mathbb R[x_1,\ldots,x_n]$ be finite with $K_S$
  compact, with $K_S$ and $T_S$ as in item 15.6. If $f>0$ on $K_S$ then $f\in T_S$. Moreover
  $K_S$ is compact iff $T_S$ is archimedean (for every $h$ there is an integer $N$ with $N-h\in
  T_S$), and if $f\ge0$ on $K_S$ then $f+\varepsilon\in T_S$ for every real $\varepsilon>0$.
  Only preorderings are present.

* **15.9. Putinar's theorem.** Let $S=\{g_1,\ldots,g_s\}\subset\mathbb R[x_1,\ldots,x_n]$ with
  the quadratic module $M_S=\{\sigma_0+\sigma_1g_1+\cdots+\sigma_sg_s:\sigma_j\text{ sums of
  squares}\}$ archimedean, that is, for every $h$ there is an integer $N$ with $N-h\in M_S$
  (equivalently $N-(x_1^2+\cdots+x_n^2)\in M_S$ for some integer $N$). If $f>0$ on $K_S$ then
  $f=\sigma_0+\sigma_1g_1+\cdots+\sigma_sg_s$ with sums of squares $\sigma_j$. If $M_S$ is
  archimedean then $K_S$ is compact, but compactness of $K_S$ alone does not make $M_S$
  archimedean. Quadratic modules are not defined in either library.

* **15.10. Pólya's theorem.** Let $n\ge1$ and let $f\in\mathbb R[x_1,\ldots,x_n]$ be a form of
  degree $d$ with $f>0$ on the simplex $\{a:a_i\ge0,\ \sum a_i=1\}$, equivalently on $\mathbb
  R_{\ge0}^n\setminus\{0\}$. Then for some $N\ge0$ every monomial of degree $d+N$ has a positive
  coefficient in $(x_1+\cdots+x_n)^Nf$. Nothing specific is present; the theorem is a precise
  statement with an elementary but substantial proof (the Bernstein-type expansion converging to $f$
  on the simplex), and is selected for that reason.

## 16. Arithmetic of integer polynomials

Mathlib supplies the Mahler measure of complex polynomials as the Jensen integral with the root formula, multiplicativity, the bounds $|a_d|\le M(f)$ and $M(f)\ge1$ on $\mathbb Z[x]$, Landau's inequality and the coefficient bounds between $H$, $M$ and $L$, Northcott's theorem, and Kronecker's theorem for algebraic integers and for roots of integer polynomials of measure $1$. TauCeti adds the Mahler measure of algebraic numbers with Kronecker's criterion, $H(f)\le2^dM(f)$, the $\ell^1$ norm, the binomial basis of $\mathbb Q[x]$ with its free integral span and integral interpolation, and Pisot numbers. Items 16.3, 16.4 and 16.5 are partly covered: the definition, root formula and multiplicativity of $M$; the coefficient bounds and Landau's inequality; Kronecker's theorem. Missing are Pólya's theorem on integer-valued polynomials, Schur's theorem, $M(f^*)=M(f)$, the bound $L\le2^dM$ and the refined Landau inequality, the classification of integer polynomials of measure $1$ and of totally real algebraic integers in $[-2,2]$, Dobrowolski's and Smyth's theorems, and the Mahler measure in several variables.

Sources: [mathematical synopsis](SYNOPSIS.md#16-arithmetic-of-integer-polynomials); [coverage inventory](STRUCTURE.md#16-arithmetic-of-integer-polynomials).

* **16.1. Integer-valued polynomials (Pólya).** A polynomial $f\in\mathbb Q[x]$ is
  integer-valued if $f(n)\in\mathbb Z$ for all $n\in\mathbb Z$. Each $\binom xk$ is
  integer-valued. For $f\in\mathbb Q[x]$ of degree $m\ge0$ the following are equivalent: (i) $f$
  is integer-valued; (ii) $f(n)\in\mathbb Z$ for $m+1$ consecutive integers $n$; (iii)
  $f=\sum_{k=0}^mc_k\binom xk$ with $c_k\in\mathbb Z$. Then $c_k=(\Delta^kf)(0)$, the
  integer-valued polynomials form a free $\mathbb Z$-module with basis $\binom xk$, and
  $m!\,f\in\mathbb Z[x]$ when $f$ is integer-valued. A rational function in $\mathbb Q(x)$ with
  integer values at all integers is an integer-valued polynomial. For nonzero integer-valued
  $f$, the fixed divisor $\gcd_{n\in\mathbb Z}f(n)$ equals $\gcd(c_0,\ldots,c_m)$, and for
  primitive $f\in\mathbb Z[x]$ of degree $m$ it divides $m!$. Mathlib supplies Newton's
  forward-difference formula and the vanishing of high differences of polynomials; TauCeti
  supplies the binomial basis of $\mathbb Q[x]$, the freeness of its integral span and integral
  interpolation at $0,\ldots,N$. A short argument for (i)–(iii): expand $f$ in the binomial
  basis, so that $c_k=(\Delta^kf)(0)$ is an integer combination of $f(0),\ldots,f(k)$; after a
  shift, (ii) makes all $c_k$ integers, and integrality of $\binom nk$ gives (i). The
  rational-function statement and the fixed-divisor statement need separate arguments
  (polynomial division and the vanishing of $\Delta^{m+1}$; the gcd of the $c_k$ divides each
  value, and conversely each $c_k$ is an integer combination of values).

* **16.2. Prime divisors of values (Schur).** A prime $p$ is a prime divisor of an
  integer-valued $f$ if $p\mid f(n)$ for some $n\in\mathbb Z$ with $f(n)\ne0$. Every nonconstant
  integer-valued polynomial has infinitely many prime divisors; for nonconstant
  $f_1,\ldots,f_k\in\mathbb Z[x]$ infinitely many primes are prime divisors of every $f_i$; if
  $f\in\mathbb Z[x]$ is nonzero with a rational root then all but finitely many primes are prime
  divisors of $f$, and every prime is a prime divisor of $(x^2-2)(x^2-3)(x^2-6)$. Mathlib
  proves, by Schur's argument applied to $\Phi_n$, that there are infinitely many primes
  $p\equiv1\pmod n$; TauCeti proves Chebotarev's density theorem. A short argument for one
  polynomial: clearing denominators reduces to $f\in\mathbb Z[x]$ with $f(0)=a\ne0$ (if $f(0)=0$
  every prime divides some value); if $p_1,\ldots,p_r$ were all prime divisors, $f(a\,p_1\cdots
  p_rx)=a\,g(x)$ with $g\equiv1\bmod p_1\cdots p_r$, and a value $g(x)\ne\pm1$ has a new prime
  factor. The several-polynomial form applies this to a primitive element of the compositum of
  the splitting fields (a prime dividing a value of the minimal polynomial $h$ of $\theta$ with
  $f_i(\theta_i)=0$, $\theta_i\in\mathbb Z[\theta]/c$, gives roots of each $f_i$ mod $p$ for
  $p\nmid c\cdot\mathrm{disc}$); the converse counterexample is a finite check with quadratic
  reciprocity.

* **16.5. Kronecker's theorem.** If $\alpha$ is a nonzero algebraic integer all of whose
  conjugates lie in the closed unit disc, then $\alpha$ is a root of unity; equivalently a monic
  $f\in\mathbb Z[x]$ with $f(0)\ne0$ and all roots of absolute value at most $1$ is a product
  of cyclotomic polynomials. A nonzero $f\in\mathbb Z[x]$ has $M(f)=1$ iff $f=\pm x^kg$ with
  $k\in\mathbb N$ and $g$ a product of cyclotomic polynomials. If $\beta$ is an algebraic
  integer whose conjugates are all real and lie in $[-2,2]$, then $\beta=2\cos(r\pi)$ for some
  $r\in\mathbb Q$. Mathlib proves the first sentence for algebraic integers of number fields,
  that the nonzero roots of an integer polynomial with $M=1$ are roots of unity and that such a
  polynomial is divisible by some $\Phi_n$, and $M(\Phi_n)=1$; TauCeti proves $M(\alpha)=1$ iff
  $\alpha$ is $0$ or a root of unity. The selected gap is the factorization into cyclotomic
  polynomials and the $2\cos(r\pi)$ statement. A short argument: the irreducible factors of
  such $f$ in $\mathbb Z[x]$ are, up to sign, minimal polynomials of roots of unity, hence
  cyclotomic ($\Phi_n$ is the minimal polynomial of a primitive $n$-th root of unity), and the
  leading coefficient is $\pm1$. For $\beta$, every conjugate $\beta'$ gives the roots $z,1/z$
  of $z^2-\beta'z+1$ on the unit circle; $z$ is an algebraic integer all of whose conjugates lie
  on the unit circle, hence a root of unity $e^{ir\pi}$, and $\beta=z+\bar z=2\cos(r\pi)$.

* **16.6. Lehmer's problem; Dobrowolski's bound.** For each $d\ge1$ there is $\mu_d>1$ with
  $M(f)\ge\mu_d$ for every non-cyclotomic irreducible monic $f\in\mathbb Z[x]$ of degree $d$,
  $f\ne x$. Lehmer's polynomial $x^{10}+x^9-x^7-x^6-x^5-x^4-x^3+x+1$ is irreducible and
  reciprocal with $M=1.17628081\ldots$. There is an absolute constant $c_0>0$ such that every
  algebraic number $\alpha$ of degree $d\ge3$ that is not a root of unity satisfies
  $\log M(\alpha)\ge c_0(\log\log d/\log d)^3$. (Lehmer's question itself is open and is not a
  statement to formalize.) The libraries supply Northcott's theorem, Kronecker's theorem and
  TauCeti's height gap at bounded degree. The existence of $\mu_d$ follows by a short argument:
  by Northcott only finitely many monic $f$ of degree $d$ have $M(f)\le2$, and by Kronecker
  those with $M(f)=1$ are cyclotomic or $x$; take the minimum over the rest. The selected gap is
  principally Dobrowolski's theorem; the irreducibility and value of Lehmer's polynomial are a
  finite computation.

* **16.7. Smyth's theorem.** Let $\theta_0=1.32471795\ldots$ be the real root of $x^3-x-1$. If
  $f\in\mathbb Z[x]$ is irreducible, not reciprocal, and $f(0)f(1)\ne0$, then $M(f)\ge\theta_0$;
  more generally $M(f)\ge\theta_0$ for every $f\in\mathbb Z[x]$ with $f(0)\ne0$ and $f^*\ne\pm
  f$, and $f=x^3-x-1$ attains the bound. The libraries supply the Mahler measure and the notion
  of a Pisot number (that $\theta_0$ is the smallest one is not proved); the theorem is absent.

* **16.8. Mahler measure in several variables.** For nonzero $P\in\mathbb C[x_1,\ldots,x_k]$
  the integral $m(P)=\int_{[0,1]^k}\log|P(e^{2\pi it_1},\ldots,e^{2\pi it_k})|\,dt$ converges,
  $M(P)=e^{m(P)}$ is multiplicative, and for $k=1$ it is the Mahler measure of item 16.3.
  Mathlib supplies only the one-variable Mahler measure, defined by the circle average. The
  selected gap is the definition with the integrability of $\log|P|$ on the torus (by Jensen's
  formula in one variable and Fubini, which is the substantial step), multiplicativity, and the
  agreement with the one-variable measure.

## 17. Composition and decomposition of polynomials

Mathlib supplies composition with associativity and the degree and leading-coefficient
formulas, Lüroth's theorem with the degree formula for $F(t)/F(u)$, the Chebyshev polynomials
with their degrees, parity, trigonometric evaluation and composition law, and the Dickson
polynomials with the composition law for parameter $1$. TauCeti supplies the uniqueness of
normalized right components in characteristic zero, the identity $D_n(x+y,xy)=x^n+y^n$, and the
morphisms between the polynomial extensions $F(x)/F(q(x))$. Items 17.1, 17.2, 17.5, 17.6 and
17.9 are partly covered; items 17.3, 17.4, 17.7 and 17.8 are not covered. Missing are the
notion of indecomposability with complete decompositions, the polynomial form of Lüroth's
theorem and the correspondence between decompositions and intermediate fields, Ritt's two
theorems and Engstrom's theorem, the composition law of Dickson polynomials for general
parameter, the classification of commuting polynomials, Fried's theorem on the separated
difference, and the decomposition algorithm.

Sources: [mathematical synopsis](SYNOPSIS.md#17-composition-and-decomposition-of-polynomials);
[coverage inventory](STRUCTURE.md#17-composition-and-decomposition-of-polynomials).

* **17.2. Lüroth's theorem and intermediate fields.** Let $t$ be an indeterminate over $F$.
  (b) Every field $K$ with $F\subsetneq K\subseteq F(t)$ is $F(u)$ for some
  $u\in F(t)\setminus F$, and if $K$ contains a nonconstant polynomial, $u$ can be chosen to be
  a polynomial. (c) Let $f\in F[t]$ be nonconstant. A polynomial lying in $F(f)$ has the form
  $g\circ f$ with $g\in F[x]$. The fields $K$ with $F(f)\subseteq K\subseteq F(t)$ are exactly
  the fields $F(h)$ with $h\in F[t]$ and $f=g\circ h$ for some $g\in F[x]$, and $F(h)=F(h')$ for
  polynomials $h,h'$ if and only if $h'=\lambda\circ h$ with $\lambda$ linear. Hence
  decompositions of $f$ up to linear normalization correspond to intermediate fields of
  $F(t)/F(f)$, and $f$ is indecomposable over $F$ if and only if no field lies strictly between
  $F(f)$ and $F(t)$. Mathlib proves the degree formula (a) and the first sentence of (b);
  TauCeti proves that a rational function $r$ with $q(r)$ a polynomial is a polynomial and
  describes the morphisms between the extensions defined by two polynomials. The selected gap
  is the polynomial generator in (b) and the correspondence (c). The polynomial case uses the
  valuation at infinity: if $K=F(u)$ contains a nonconstant polynomial, a Möbius change of $u$
  makes the pole of $u$ lie at $\infty$ only, and then $u$ is a polynomial.

* **17.3. Ritt's first theorem.** Let $f\in F[x]$ with $\deg f\ge2$ and
  $\mathop{\mathrm{char}}F\nmid\deg f$. (a) If $f=g_1\circ\cdots\circ g_r=h_1\circ\cdots\circ
  h_s$ with all $g_i$, $h_j$ indecomposable over $F$, then $r=s$, the degree sequences agree up
  to permutation, and the second decomposition is reached from the first by finitely many
  steps, each replacing adjacent factors $(g_i,g_{i+1})$ by
  $(g_i\circ\lambda,\lambda^{-1}\circ g_{i+1})$ with $\lambda$ linear, or replacing adjacent
  factors $(a,b)$ by $(c,d)$ with $a\circ b=c\circ d$, $\deg a=\deg d$, $\deg b=\deg c$ and
  $\gcd(\deg a,\deg b)=1$. (b) If $f$ is indecomposable over $F$, it is indecomposable over every
  extension field. (c) (Engstrom) If $G,H\in F[x]$ and $F(G)\cap F(H)$ contains a
  nonconstant polynomial of degree prime to $\mathop{\mathrm{char}}F$, then
  $F(G)\cap F(H)=F(A)$ and $F(G,H)=F(B)$ with $\deg A=\mathop{\mathrm{lcm}}(\deg G,\deg H)$ and
  $\deg B=\gcd(\deg G,\deg H)$; the degree hypothesis cannot be dropped, as the decompositions
  of $x^{p+1}\circ(x^p+x)\circ(x^p-x)$ over $\mathbb F_2$ and $x^4+x^2+x$ over $\mathbb F_8$
  show. Neither library defines indecomposability; Lüroth's theorem and its degree formula are
  the available ingredients. The selected gap is the whole statement, built on item 17.2(c):
  Engstrom's theorem gives the lattice of intermediate fields of $F(x)/F(f)$ the
  Jordan–Hölder-type property from which (a) follows.

* **17.4. Ritt's second theorem.** Let $m>n>1$ be coprime integers and $G,A,H,B\in F[x]$ with $\deg
  G=\deg B=m$, $\deg A=\deg H=n$ and $G'\ne0\ne H'$. Then $G\circ A=H\circ B$ if and only if there
  are linear $\ell_1,\ell_2,\mu,\nu$ with $G=\ell_1\circ G_0\circ\mu$, $A=\mu^{-1}\circ
  A_0\circ\ell_2$, $H=\ell_1\circ H_0\circ\nu$, $B=\nu^{-1}\circ B_0\circ\ell_2$, where either
  $G_0=x^rP(x)^n$, $A_0=x^n$, $H_0=x^n$, $B_0=x^rP(x^n)$ for some $P\in F[x]$ with $r=m-n\deg
  P\ge0$, or $G_0=D_m(x,a^n)$, $A_0=D_n(x,a)$, $H_0=D_n(x,a^m)$, $B_0=D_m(x,a)$ for some $a\in F$;
  the hypothesis $G'H'\ne0$ cannot be dropped, since in characteristic $p\ge5$ the identity
  $x^p\circ(x^{p-1}+x)=(x^{p-1}+x)\circ x^p$ fits neither normal form. Mathlib has the Dickson and
  Chebyshev composition laws for parameter $1$; nothing else is present. The selected gap is the
  whole statement. The "if" direction is the identity $x^n\circ x^rP(x^n)=x^rP(x)^n\circ x^n$ and
  the Dickson composition law of item 17.6(c); the converse is the substance.

* **17.6. Dickson polynomials.** Let $a\in R$ and $n\ge1$. (a)
  $D_n(x,a)=\sum_{i=0}^{\lfloor n/2\rfloor}\frac{n}{n-i}\binom{n-i}{i}(-a)^ix^{n-2i}$, where the
  coefficients $\frac n{n-i}\binom{n-i}i$ are integers; $D_n(x,0)=x^n$ and $D_n(2x,1)=2T_n(x)$.
  (c) $D_{mn}(x,a)=D_m(D_n(x,a),a^n)$ for all $m,n\ge1$. Mathlib proves the composition law for
  $a=1$ and the relation with the Chebyshev polynomials, and TauCeti proves
  $D_n(y+ay^{-1},a)=y^n+a^ny^{-n}$ in $R[y,y^{-1}]$. The selected gap is the explicit formula (a)
  and the composition law (c) for general $a$, which is used in Ritt's second theorem. A short
  argument for (c): work over $\mathbb Z[a]$ with $a$ an indeterminate and map to $R$. By
  TauCeti's identity both sides take the value $y^{mn}+a^{mn}y^{-mn}$ at $y+ay^{-1}$ in
  $\mathbb Z[a][y,y^{-1}]$, because $D_n(y+ay^{-1},a)=y^n+a^ny^{-n}$ with $y^n\cdot a^ny^{-n}=a^n$;
  and evaluation at $y+ay^{-1}$ is injective on $\mathbb Z[a][x]$, since the top degree in $y$
  of $p(y+ay^{-1})$ is $\deg p$. For (a), check the recurrence
  $D_n=xD_{n-1}-aD_{n-2}$ on the sum by Pascal's rule.

* **17.7. Commuting polynomials.** Two polynomials commute if $f\circ g=g\circ f$; for linear
  $\lambda$ the pair $(\lambda^{-1}\circ f\circ\lambda,\lambda^{-1}\circ g\circ\lambda)$ is
  conjugate to $(f,g)$. Let $K$ be a field of characteristic $0$. (a) Let $n\ge2$ and $k\ge1$.
  The polynomials of degree $k$ in $K[x]$ that commute with $x^n$ are $\varepsilon x^k$ with $\varepsilon^{n-1}=1$; those
  that commute with $T_n$ are $T_k$ if $n$ is even and $\pm T_k$ if $n$ is odd. (b) If
  $(p_j)_{j\ge1}$ are pairwise commuting polynomials in $K[x]$ with $\deg p_j=j$, then
  for some linear $\lambda$ either $p_j=\lambda^{-1}\circ x^j\circ\lambda$ for all $j$ or
  $p_j=\lambda^{-1}\circ T_j\circ\lambda$ for all $j$. (c) (Ritt) If $K$ is
  algebraically closed and $f,g\in K[x]$ commute, with $\deg f=m\ge2$ and $\deg g=n\ge2$, then $(f,g)$ is conjugate to
  $(x^m,\varepsilon x^n)$ with $\varepsilon^{m-1}=1$, to $(\sigma T_m,\tau T_n)$ with
  $\sigma,\tau\in\{\pm1\}$ and $\sigma^{n-1}=\tau^{m-1}$, or to
  $(\varepsilon_1R^{\circ k},\varepsilon_2R^{\circ l})$ with $R=xP(x^q)$, $P\in K[x]$,
  $q\ge1$ and $\varepsilon_1^q=\varepsilon_2^q=1$; conversely all such pairs commute. Mathlib
  has $T_m\circ T_n=T_{mn}$, which gives the commutation of Chebyshev polynomials. The selected
  gap is the whole statement. Parts (a) and (b) are algebraic: the coefficients of a polynomial
  commuting with $x^n$ or $T_n$ are determined recursively from the top coefficient. Part (c)
  is a deep theorem whose classical proofs use either Ritt's decomposition theory or the
  dynamics of Julia sets.

* **17.8. Indecomposability and the separated difference (Fried).** Let $f\in F[x]$ have degree
  $n\ge2$, with $\mathop{\mathrm{char}}F=0$ or $\mathop{\mathrm{char}}F>n$. The following are
  equivalent: (i) $(f(x)-f(y))/(x-y)$ is irreducible in $\overline F[x,y]$; (ii) it is
  irreducible in $F(\zeta_n)[x,y]$; (iii) $f$ is indecomposable over $F$, and if $n$ is an odd
  prime then $f$ is not of the form $\alpha D_n(x+b,a)+c$ with $\alpha,a,b,c\in F$,
  $\alpha\ne0$, and $a=0$ when $n=3$. Neither library treats this. The selected gap is the whole
  statement. The proof identifies the factors of the separated difference with the orbits of a
  point stabilizer in the monodromy group of $f$, and uses the classification of primitive
  permutation groups containing an $n$-cycle: such a group is doubly transitive unless $n$ is a
  prime $p$ and the group lies in $\mathrm{AGL}(1,p)$ (Schur's theorem for composite $n$,
  Burnside's for prime $n$).

* **17.9. Computing decompositions.** Let $R$ be a commutative ring, $f\in R[x]$ monic of
  degree $n$, and $r$ a divisor of $n$ that is a unit in $R$; put $s=n/r$. There is at most one
  decomposition $f=g\circ h$ with $g,h$ monic, $\deg g=r$ and $h(0)=0$. If it exists,
  $h^*=x^sh(x^{-1})$ is the unique polynomial of degree less than $s$ with $h^*(0)=1$ and
  $(h^*)^r\equiv x^nf(x^{-1})\pmod{x^s}$, and $g$ is read off from the $h$-adic expansion
  $f=\sum_ig_ih^i$, which must have constant coefficients $g_i$; this yields an algorithm that
  finds the decomposition or proves that none exists with $O(\mathsf M(n)\log r)$ operations in
  $R$. TauCeti proves the uniqueness of $h$ over integral domains of characteristic zero. The
  selected gap is the uniqueness over commutative rings with $r$ a unit, the characterization
  of $h^*$ by the congruence, and the recovery of $g$ from the $h$-adic expansion; the operation
  count is an algorithmic claim and is selected only in the form of a correctness statement
  for a definable procedure. A short argument for the characterization: reversing
  $f=h^r+\sum_{i<r}g_ih^i$ gives $x^nf(x^{-1})=(h^*)^r+\sum_{i<r}g_ix^{(r-i)s}(h^*)^i$, so
  $(h^*)^r\equiv x^nf(x^{-1})\pmod{x^s}$; an $r$-th root of a power series with constant term
  $1$ is unique when $r$ is a unit, which gives uniqueness of $h^*$ modulo $x^s$ and hence of
  $h$, and the $h$-adic expansion is unique because $h$ is monic.
