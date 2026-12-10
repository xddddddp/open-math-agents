import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Subsingleton
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.DegreeOneReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Add
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Ordinary
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Endomorphism.Descent

/-!
# The rank of Hom between ordinary elliptic curves over the algebraic closure of a finite field
Source: https://mathoverflow.net/questions/236540
Formalization: Rads (@xddddddp). A. Pacetti gave the dual-isogeny argument on 25 April 2016.
-/

namespace OMA.S_mo_236540
open Classical WeierstrassCurve.Affine TauCeti.Isogeny
def Ordinary {K : Type*} [Field K] (E : WeierstrassCurve K) (p : ℕ) : Prop :=
  Nat.card {P : E.toAffine.Point // p • P = 0} = p

noncomputable abbrev GeometricHom {K : Type*} [Field K] (E F : WeierstrassCurve K) :=
  let L := E.toAffine.FunctionField
  (F.baseChange L).toAffine.Point ⧸ (WeierstrassCurve.Affine.Point.baseChange (W' := F.toAffine) K L).range

/-- Normalize by subtracting the section evaluated at the retraction. -/
def splitQuotientEquivKernel {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (i : A →+ B) (r : B →+ A) (h : Function.LeftInverse r i) :
    (B ⧸ i.range) ≃+ r.ker := by
  let π : B →+ r.ker := (AddMonoidHom.id B - i.comp r).codRestrict r.ker fun b => by
    change r (b - i (r b)) = 0
    rw [map_sub, h, sub_self]
  have hk : i.range = π.ker := by
    ext b
    change (∃ a, i a = b) ↔ (⟨b - i (r b), _⟩ : r.ker) = 0
    rw [Subtype.ext_iff]
    change (∃ a, i a = b) ↔ b - i (r b) = 0
    rw [sub_eq_zero]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ by rw [h], fun e => ⟨_, e.symm⟩⟩
  refine (QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfRightInverse π Subtype.val ?_)
  intro ⟨b, hb⟩
  apply Subtype.ext
  change b - i (r b) = b
  rw [show r b = 0 from hb, map_zero, sub_zero]

/-- Subtracting the value at the source origin gives the unique pointed morphism
in each translation class. Its function-field point reduces to zero at infinity. -/
noncomputable def geometricHomEquiv {K : Type*} [Field K] (E F : WeierstrassCurve K)
    [E.IsElliptic] [F.IsElliptic] :
    GeometricHom E F ≃+ TauCeti.Isogeny.Hom E.toAffine F.toAffine := by
  classical
  let i := Point.baseChange (W' := F.toAffine) K E.toAffine.FunctionField
  let hw := TauCeti.Place.degree_infinity (W := E.toAffine)
  let r := reductionOfDegreeEqOne F.toAffine hw
  have hi : Function.LeftInverse r i := reductionOfDegreeEqOne_baseChange F.toAffine hw
  refine (splitQuotientEquivKernel i r hi).trans ?_
  dsimp only [r]
  rw [ker_reductionOfDegreeEqOne]
  exact TauCeti.Isogeny.Hom.polePointsAddEquiv.symm

private theorem finite_field_containing (k : Type*) [Field k] [Finite k]
    {K : Type*} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (s : Finset K) : ∃ L : IntermediateField k K, Finite L ∧ (s : Set K) ⊆ L := by
  have : FiniteDimensional k (IntermediateField.adjoin k (s : Set K)) :=
    IntermediateField.finiteDimensional_adjoin (K := k) (L := K) (S := (s : Set K))
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral)
  exact ⟨IntermediateField.adjoin k (s : Set K), Module.finite_of_finite k,
    IntermediateField.subset_adjoin k (s : Set K)⟩

theorem exists_finite_model (k : Type*) [Field k] [Finite k] {K : Type*} [Field K]
    [Algebra k K] [Algebra.IsAlgebraic k K] (E : WeierstrassCurve K) :
    ∃ L : IntermediateField k K, Finite L ∧
      ∃ E₀ : WeierstrassCurve L, E₀.baseChange K = E := by
  classical
  let c : Fin 5 → K := ![E.a₁, E.a₂, E.a₃, E.a₄, E.a₆]
  obtain ⟨L, hL, hm⟩ := finite_field_containing k (Finset.univ.image c)
  let a (i : Fin 5) : L := ⟨c i, hm (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
  exact ⟨L, hL, ⟨a 0, a 1, a 2, a 3, a 4⟩, rfl⟩

/-- The cardinal definition of ordinary agrees in this direction with Tau Ceti's torsion test. -/
theorem isOrdinary_of_card {K : Type*} [Field K] [IsAlgClosed K] (E : WeierstrassCurve K)
    [E.IsElliptic] (p : ℕ) [Fact p.Prime] (hE : Ordinary E p) : E.IsOrdinary p := by
  classical
  intro hs
  change Nat.card {P : E.toAffine.Point // p • P = 0} = p at hE
  have hbot := (E.isSupersingular_iff_of_isAlgClosed (p := p) K).mp hs
  rw [E.toAffine.baseChange_self] at hbot
  have hz : ∀ P : E.toAffine.Point, p • P = 0 → P = 0 := by
    simpa only [AddSubgroup.eq_bot_iff_forall, AddSubgroup.torsionBy.nsmul_iff] using hbot
  have : Subsingleton {P : E.toAffine.Point // p • P = 0} :=
    ⟨fun x y => Subtype.ext ((hz _ x.2).trans (hz _ y.2).symm)⟩
  exact (Fact.out : p.Prime).ne_one (hE.symm.trans
    (Nat.card_of_subsingleton (⟨0, by simp⟩ : {P : E.toAffine.Point // p • P = 0})))

theorem rank_end_of_ordinary_algClosure (p : ℕ) [Fact p.Prime]
    (E : WeierstrassCurve (AlgebraicClosure (ZMod p))) [E.IsElliptic] (hE : E.IsOrdinary p) :
    Module.rank ℤ (Hom E.toAffine E.toAffine) = 2 := by
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨L, hL, W, rfl⟩ := exists_finite_model (ZMod p) E
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  have : W.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr fun h => (W.baseChange K).isUnit_Δ.ne_zero ?_⟩
    change (W.map (algebraMap L K)).Δ = 0
    rw [WeierstrassCurve.map_Δ, h, map_zero]
  have hW : W.IsOrdinary p := (WeierstrassCurve.isOrdinary_baseChange_iff K).mp hE
  apply (Module.rank_eq_ofNat_iff_finrank_eq_ofNat 2).mpr
  exact (W.baseChangeEndEquivOfIsOrdinary K hW).toAddEquiv.toIntLinearEquiv.finrank_eq.symm.trans
    (WeierstrassCurve.finrank_hom_of_isOrdinary hW)

variable {k : Type*} [Field k]
private theorem injective_postcomp {A B C : WeierstrassCurve.Affine k}
    [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] {a : Hom B C} (ha : a ≠ 0) :
    Function.Injective (Hom.compLeftHom (W₁ := A) a) := by
  intro x y h
  apply sub_eq_zero.mp
  have hz : a.comp (x - y) = 0 := by
    rw [Hom.comp_sub]
    exact sub_eq_zero.mpr h
  exact (Hom.comp_eq_zero_iff.mp hz).resolve_left ha

/-- A nonzero morphism identifies the two ranks via injections in both directions. -/
theorem homRankFromEndCardinal (E F : WeierstrassCurve.Affine k) [E.IsElliptic] [F.IsElliptic] :
    Module.rank ℤ (Hom E F) = if Nontrivial (Hom E F) then Module.rank ℤ (Hom E E) else 0 := by
  by_cases h : Nontrivial (Hom E F)
  · letI := h
    obtain ⟨a, ha⟩ := exists_ne (0 : Hom E F)
    let f := (Hom.compLeftHom (W₁ := E) a).toIntLinearMap
    let g := (Hom.compLeftHom (W₁ := E) a.dual).toIntLinearMap
    have hf : Function.Injective f := injective_postcomp ha
    have hg : Function.Injective g := injective_postcomp (mt Hom.dual_eq_zero_iff.mp ha)
    rw [if_pos h]
    exact le_antisymm (g.rank_le_of_injective hg) (f.rank_le_of_injective hf)
  · have : Subsingleton (Hom E F) := not_nontrivial_iff_subsingleton.mp h
    simp [h]

theorem main (p : ℕ) [Fact p.Prime] (E F : WeierstrassCurve (AlgebraicClosure (ZMod p)))
    [E.IsElliptic] [F.IsElliptic] (_hE : Ordinary E p) (_hF : Ordinary F p) :
    Module.rank ℤ (GeometricHom E F) = if Nontrivial (GeometricHom E F) then 2 else 0 := by
  let e := geometricHomEquiv E F
  rw [e.toIntLinearEquiv.rank_eq, e.toEquiv.nontrivial_congr,
    homRankFromEndCardinal E.toAffine F.toAffine,
    rank_end_of_ordinary_algClosure p E (isOrdinary_of_card E p _hE)]
end OMA.S_mo_236540
