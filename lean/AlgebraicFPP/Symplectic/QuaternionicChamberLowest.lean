import AlgebraicFPP.Symplectic.QuaternionicIdentityConstituent
import AlgebraicFPP.Symplectic.QuaternionicChamberCompact
import AlgebraicFPP.Symplectic.NeutralRank
import ClassicalFPP.RationalFirstLevelTransport

/-! Lowest types and their multiplicities in the associated chambers of (12). -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicResidualOrdinaryStandardModule

private local instance (s m : ℕ) :
    IsKilling ℝ (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (s m : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie
      (signaturePlaneSign (Fin (s + m)) (Fin s))) := isKilling_complexification
private local instance (s m : ℕ) :
    IsKilling ℂ (originalQuaternionicSymplecticCartanPair (s + m) s).k :=
  originalQuaternionicCompact_isKilling (s + m) s


open CategoryTheory
variable (s m : ℕ) (k : Weight s) (x : Fin s → ℝ)
local notation "P" => originalQuaternionicSymplecticCartanPair (s+m) s
local notation "D" => originalQuaternionicCompactWeightData (s+m) s
local notation "S" => quaternionicResidualOrdinaryStandardModule s m k x


abbrev LowestOnce (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (Y : Representations.{0} (P).pairCoordinates) : Prop :=
  letI := δ.action
  letI := Y.coaction
  (D).IsLowest Y.coaction δ ∧
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
      (Fin δ.dim → ℂ) Y.V) = 1

/-- Every ordering and choice of signs has the same lowest type with
multiplicity one, even at singular real parameters. -/
theorem chamber_lowest_once (hKS : QuaternionicStandardIntertwinersStatement.{0})
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (h : LowestOnce s m δ (S)) (a : QuaternionicOrdinaryChamber s) :
    LowestOnce s m δ (quaternionicChamberStandardModule s m k x a) := by
  let e := quaternionicIdentityChamber s
  let T := quaternionicChamberStandardModule s m k x
  have h₀ : LowestOnce s m δ (T e) :=
    (congrArg (LowestOnce s m δ) (identity_chamber_standard s m k x)).mpr h
  letI := δ.action
  letI := (T e).coaction
  letI := (T a).coaction
  obtain ⟨j,hj⟩ := quaternionic_chamber_compact_equiv s m hKS k (fun _ : Unit ↦ x) () e a
  exact ⟨(isLowest_iff_of_bijectiveRationalHom (D) (T e).coaction (T a).coaction j hj δ).mp h₀.1,
    (QuaternionicRay.multiplicity_of_equiv (X := (T e).V) (Y := (T a).V) (W := Fin δ.dim → ℂ)
      (quaternionicCompact_isLinearlyReductive (s+m) s) j hj).trans h₀.2⟩

end ClassicalFPP.SectionFive
