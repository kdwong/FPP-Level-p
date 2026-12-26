import ClassicalFPP.SectionFiveQuaternionicContentAdjointCoefficients
import ClassicalFPP.MatrixCentralizerHopfIdeal
import ClassicalFPP.CompactRestrictionFunctor
import ClassicalFPP.ProductCoordinateTangent

/-! The actual compact centralizer of any original quaternionic Lie element. -/

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "Coord" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "Idx" => (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "P" => originalQuaternionicSymplecticCartanPair p q

private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The matrix centralizer of an arbitrary element in the actual compact product. -/
def quaternionicLieCentralizerHopfIdeal (X : G) : TauCeti.HopfIdeal ℂ Coord := by
  letI := quaternionicCompactProductDefining p q
  exact coefficientMatrixCentralizerHopfIdeal (A := Coord) (I := Idx) ((E) X).val

theorem quaternionicLieCentralizerHopfIdeal_toIdeal (X : G) :
    (quaternionicLieCentralizerHopfIdeal p q X).toIdeal =
      matrixCentralizerIdeal (quaternionicCompactProductMatrix p q) ((E) X).val := by
  unfold quaternionicLieCentralizerHopfIdeal
  letI := quaternionicCompactProductDefining p q
  have hM : TauCeti.Comodule.coefficientMatrix (C := Coord) (Pi.basisFun ℂ Idx) =
      quaternionicCompactProductMatrix p q :=
    quaternionicCompactProductDefining_coefficients p q
  have h := coefficientMatrixCentralizerHopfIdeal_toIdeal_eq (A := Coord) (I := Idx) ((E) X).val
  exact h.trans (congrArg (fun M ↦ matrixCentralizerIdeal M ((E) X).val) hM)

/-- The coordinate Hopf algebra of the actual compact Lie-element centralizer. -/
abbrev quaternionicLieCentralizerCoordinateAlgebra (X : G) : CommHopfAlgCat ℂ :=
  CommHopfAlgCat.quotient (CommHopfAlgCat.of ℂ Coord) (quaternionicLieCentralizerHopfIdeal p q X)

/-- Restriction of the original compact group to its Lie-element centralizer. -/
def quaternionicLieCentralizerRestriction (X : G) :
    CommHopfAlgCat.of ℂ Coord ⟶ quaternionicLieCentralizerCoordinateAlgebra p q X :=
  CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of ℂ Coord) (quaternionicLieCentralizerHopfIdeal p q X)

theorem quaternionicLieCentralizerRestriction_surjective (X : G) :
    Function.Surjective (quaternionicLieCentralizerRestriction p q X).hom :=
  CommHopfAlgCat.mkQuotient_surjective (CommHopfAlgCat.of ℂ Coord)
    (quaternionicLieCentralizerHopfIdeal p q X)

theorem quaternionicLieCentralizer_stabilizer_le_ker_iff
    {S : Type} [CommRing S] [Algebra ℂ S] (X : G) (r : Coord →ₐ[ℂ] S) :
    rationalStabilizerIdeal (P).adjoint.coact X ≤ RingHom.ker r.toRingHom ↔
      (quaternionicLieCentralizerHopfIdeal p q X).toIdeal ≤ RingHom.ker r.toRingHom := by
  rw [rationalStabilizerIdeal_le_ker_iff, originalQuaternionicAdjoint_specialize_fixed_iff,
    quaternionicLieCentralizerHopfIdeal_toIdeal]
  exact (matrixCentralizerIdeal_le_ker_iff (quaternionicCompactProductMatrix p q) ((E) X).val r).symm

/-- Matrix centralizer equations are exactly the original adjoint stabilizer equations. -/
theorem quaternionicLieCentralizer_stabilizerIdeal (X : G) :
    rationalStabilizerIdeal (P).adjoint.coact X =
      (quaternionicLieCentralizerHopfIdeal p q X).toIdeal := by
  let I := rationalStabilizerIdeal (P).adjoint.coact X
  let J := (quaternionicLieCentralizerHopfIdeal p q X).toIdeal
  apply le_antisymm
  · let r := Ideal.Quotient.mkₐ ℂ J
    have hJ : J ≤ RingHom.ker r.toRingHom := by
      intro x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hI := (quaternionicLieCentralizer_stabilizer_le_ker_iff p q X r).mpr hJ
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hI hx)
  · let r := Ideal.Quotient.mkₐ ℂ I
    have hI : I ≤ RingHom.ker r.toRingHom := by
      intro x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hJ := (quaternionicLieCentralizer_stabilizer_le_ker_iff p q X r).mp hI
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hJ hx)

theorem quaternionicLieCentralizerRestriction_kernel (X : G) :
    RingHom.ker (quaternionicLieCentralizerRestriction p q X).hom.toAlgHom.toRingHom =
      rationalStabilizerIdeal (P).adjoint.coact X :=
  (CommHopfAlgCat.mkQuotient_ker (CommHopfAlgCat.of ℂ Coord)
    (quaternionicLieCentralizerHopfIdeal p q X)).trans
      (quaternionicLieCentralizer_stabilizerIdeal p q X).symm

theorem quaternionicLieCentralizerRestriction_fixes (X : G) :
    TensorProduct.map LinearMap.id (quaternionicLieCentralizerRestriction p q X).hom.toAlgHom.toLinearMap
      ((P).adjoint.coact X) = X ⊗ₜ[ℂ] (1 : quaternionicLieCentralizerCoordinateAlgebra p q X) := by
  apply (rationalStabilizerIdeal_le_ker_iff (P).adjoint.coact X
    (quaternionicLieCentralizerRestriction p q X).hom.toAlgHom).mp
  exact (quaternionicLieCentralizerRestriction_kernel p q X).symm.le

/-- The original ambient Lie algebra with the rational action of the actual centralizer. -/
def quaternionicLieCentralizerAmbientPair (X : G) :
    PairCoordinates (quaternionicLieCentralizerCoordinateAlgebra p q X) G where
  inclusion := (P).inclusion.comp (coordinateTangentMap (quaternionicLieCentralizerRestriction p q X).hom)
  adjoint := letI := (P).adjoint
    Corestrict (M := G) (quaternionicLieCentralizerRestriction p q X).hom.toCoalgHom

def quaternionicLieCentralizerRestrictionPair (X : G) :
    PairCoordinates.CompactRestriction (P).pairCoordinates (quaternionicLieCentralizerAmbientPair p q X) where
  coordinate := (quaternionicLieCentralizerRestriction p q X).hom
  tangent := coordinateTangentMap (quaternionicLieCentralizerRestriction p q X).hom
  inclusion_eq := rfl
  tangent_eq D := (coordinateTangentMap_functional (quaternionicLieCentralizerRestriction p q X).hom D).symm
  adjoint_eq := rfl

theorem quaternionicLieCentralizerAmbientPair_fixes (X : G) :
    (quaternionicLieCentralizerAmbientPair p q X).adjoint.coact X =
      X ⊗ₜ[ℂ] (1 : quaternionicLieCentralizerCoordinateAlgebra p q X) :=
  quaternionicLieCentralizerRestriction_fixes p q X

end ClassicalFPP.SectionFive
