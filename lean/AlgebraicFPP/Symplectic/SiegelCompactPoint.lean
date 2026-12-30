import ClassicalFPP.SectionFiveQuaternionicSiegelHermitianComparison
import ClassicalFPP.SectionFiveQuaternionicUniversalProductInverse
import ClassicalFPP.SectionFiveQuaternionicProductInverseConjugation
import SharedGK.RationalRepresentations.Points

/-! Restriction of the compact real involution to the upper Siegel block. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
private local instance siegelCompactPointOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
local notation "U" => originalQuaternionicSiegelPair p q
local notation "φ" => quaternionicSiegelCompactHopfEquiv p q

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : LieRing (quaternionicSiegelComplexLie p q) := inferInstance
private local instance : LieAlgebra ℂ (quaternionicSiegelComplexLie p q) := inferInstance

local notation "Idx" => Fin p ⊕ Fin q
local notation "Coord" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "γ₀" => CoordinateConjugation.complexification (quaternionicCompactProductCoordinateAlgebra p q)
local notation "r" => quaternionicSiegelCompactLeviRestriction p q
local notation "S" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q
local notation "V" => compactUnitaryFactorUniversal p q
local notation "M" => quaternionicCompactProductPoints p q

private def siegelHom : (Coord) →ₐc[ℂ] (S) := (φ).toBialgHom.comp (r).hom
private def siegelPoint : WithConv ((S) →ₐ[ℂ] ℂ) →* WithConv ((Coord) →ₐ[ℂ] ℂ) :=
  pointPullback (k := ℂ) (C := Coord) (D := S) (F := ℂ) (siegelHom p q)

private theorem siegelPoint_entry (k : WithConv ((S) →ₐ[ℂ] ℂ)) (i j : Fin (p + q)) :
    ((M) (siegelPoint p q k)).val (.inl (finSumFinEquiv.symm i)) (.inl (finSumFinEquiv.symm j)) =
      k.ofConv ((V).val i j) := by
  have h := congrArg (fun X : Matrix (Idx ⊕ Idx) (Idx ⊕ Idx) ℂ ↦
    X (.inl (finSumFinEquiv.symm i)) (.inl (finSumFinEquiv.symm j)))
      (quaternionicCompactProductUniversal_map_point p q (siegelPoint p q k).ofConv)
  exact h.symm.trans (congrArg k.ofConv (quaternionicSiegelCompactHopfEquiv_upper p q i j))

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "Γ" => (Q).leviPairConjugation (originalQuaternionicSymplecticCartanPair_real p q)
local notation "γu" => quaternionicSiegelUnitaryConjugation p q α β hα hβ i₀

private theorem siegelHom_real (x : Coord) :
    (γu).coordinate.equiv (siegelHom p q x) = siegelHom p q ((γ₀).equiv x) := by
  change (CoordinateConjugation.transport (φ) (Γ).coordinate).equiv ((φ) ((Q).restriction x)) =
    (φ) ((Q).restriction ((γ₀).equiv x))
  rw [← CoordinateConjugation.transport_intertwines]
  exact congrArg (φ) ((Q).compactLeviCoordinateConjugation_apply
    (originalQuaternionicSymplecticCartanPair_real p q) x)

private theorem siegelPoint_real (k : WithConv ((S) →ₐ[ℂ] ℂ)) :
    (γ₀).point (siegelPoint p q k) = siegelPoint p q ((γu).coordinate.point k) := by
  apply WithConv.ext
  apply AlgHom.ext
  intro x
  exact congrArg (fun z : S ↦ conj (k.ofConv z))
    (siegelHom_real p q α β hα hβ i₀ x).symm

theorem siegelPoint_conjugate_matrix (k : WithConv ((S) →ₐ[ℂ] ℂ)) :
    (V).val.map ((γu).coordinate.point k).ofConv =
      ((V).val.map (k⁻¹).ofConv).conjTranspose := by
  have h := quaternionicCompactProductPoints_conjugation p q (siegelPoint p q k)
  rw [siegelPoint_real p q α β hα hβ i₀, ← map_inv] at h
  ext i j
  have he := congrArg (fun X : Matrix (Idx ⊕ Idx) (Idx ⊕ Idx) ℂ ↦
    X (.inl (finSumFinEquiv.symm i)) (.inl (finSumFinEquiv.symm j))) h
  dsimp only at he
  rw [Matrix.conjTranspose_apply, siegelPoint_entry, siegelPoint_entry] at he
  exact he

end ClassicalFPP.SectionFive
