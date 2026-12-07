module -- shake: keep-all

public import POLY.Semialgebraic.Realizable
public import POLY.Semialgebraic.Projection
public import POLY.Semialgebraic.QuantifierElimination

/-!
# Semialgebraic sets over real closed fields

Realizability of sign conditions on the whole line by Tarski queries (Basu–Pollack–Roy,
Lemma 2.75), the Tarski–Seidenberg projection theorem over every ordered real closed field
(Basu–Pollack–Roy, Theorem 2.76; Bochnak–Coste–Roy, Theorem 2.2.1) as the instance
`TauCeti.HasSemialgebraicProjections R`, and the resulting quantifier elimination and
characterization of semialgebraic sets as definable sets.
-/
