import Mathlib

/-!
# The rank of Hom between ordinary elliptic curves
Source: https://mathoverflow.net/questions/236540
Credit: @xddddddp (Rads)

We use geometric homomorphisms over the algebraic closure of the prime field,
where the question's rank-two premise holds. A. Pacetti gave the dual-isogeny
argument in the comments on 25 April 2016.
-/

namespace OMA.S_mo_236540

open Classical

/-- An ordinary elliptic curve in characteristic p has p geometric p-torsion points. -/
def Ordinary {K : Type*} [Field K] (E : WeierstrassCurve K) (p : ℕ) : Prop :=
  Nat.card {P : E.toAffine.Point // p • P = 0} = p

/-- Over smooth projective elliptic curves, a point over the source function field
represents a morphism. Quotienting by constants selects maps up to translation.
Each class has a unique representative taking the origin to the origin. -/
noncomputable abbrev GeometricHom {K : Type*} [Field K] (E F : WeierstrassCurve K) :=
  let L := E.toAffine.FunctionField
  (F.baseChange L).toAffine.Point ⧸ (WeierstrassCurve.Affine.Point.baseChange (W' := F.toAffine) K L).range

theorem main (p : ℕ) [Fact p.Prime] (E F : WeierstrassCurve (AlgebraicClosure (ZMod p)))
    [E.IsElliptic] [F.IsElliptic] (_hE : Ordinary E p) (_hF : Ordinary F p) :
    Module.rank ℤ (GeometricHom E F) = if Nontrivial (GeometricHom E F) then 2 else 0 := by
  sorry

end OMA.S_mo_236540
