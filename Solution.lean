module

public import Hexagon.Results.Quantitative
public import Hexagon.Uniqueness.EndpointUniqueness

/-!
# Proved Solution Module for Comparator and Palomar Registry

Imports the verified proofs of `Hexagon.theorem11`, `Hexagon.theorem12`,
`Hexagon.proposition13`, and `Hexagon.proposition42` from the main `Hexagon`
formalization library so that `lake comparator` can verify them directly
against `Challenge.lean`.
-/
