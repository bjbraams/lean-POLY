module -- shake: keep-all

public import POLY.Semialgebraic.Realizable
public import POLY.Semialgebraic.Uniform
public import POLY.Semialgebraic.UniformTarskiQuery
public import POLY.Semialgebraic.Projection
public import POLY.Semialgebraic.UniformQE
public import POLY.Semialgebraic.QuantifierElimination

/-!
# Semialgebraic sets over real closed fields

Realizability of sign conditions on the whole line by Tarski queries (Basu–Pollack–Roy,
Lemma 2.75); uniformly semialgebraic families, given by sign conditions on integer polynomials in
every ordered real closed field; the Tarski–Seidenberg projection theorem uniformly in the field
and over every ordered real closed field (Basu–Pollack–Roy, Theorem 2.76; Bochnak–Coste–Roy,
Theorems 1.4.2 and 2.2.1), with the instance `TauCeti.HasSemialgebraicProjections R`; quantifier
elimination for the theory of real closed fields, the transfer principle and completeness
(Basu–Pollack–Roy, Theorems 2.77, 2.80, 2.81); and the characterization of semialgebraic sets as
definable sets.
-/
