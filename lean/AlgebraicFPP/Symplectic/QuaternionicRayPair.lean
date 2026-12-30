import AlgebraicFPP.Symplectic.LeviRestrictionSquare
import ClassicalFPP.SectionFiveQuaternionicOrdinaryLevi

/-! Identification of the two compact restrictions of the Levi pair. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 720000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive.QuaternionicRay

attribute [local instance 100] LieRing.ofAssociativeRing

variable (s m : ℕ)
local notation "A₀" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "H" d:arg => ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d)

local notation "R" d:arg => quaternionicLieCentralizerRestriction (s + m) s (H d)
local notation "K" d:arg => quaternionicLieCentralizerCoordinateAlgebra (s + m) s (H d)
local notation "L" d:arg => quaternionicResidualOrdinaryLevi s m d
local notation "Q" d:arg => quaternionicResidualOrdinaryLeviPair s m d

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

private local instance (v : Fin s → ℝ) : CommRing (quaternionicResidualOrdinaryCompactCoordinates s m v) := inferInstance
private local instance (v : Fin s → ℝ) : Algebra ℂ (quaternionicResidualOrdinaryCompactCoordinates s m v) := inferInstance
private local instance (v : Fin s → ℝ) : Module ℂ (quaternionicResidualOrdinaryCompactCoordinates s m v) := Algebra.toModule
private local instance (v : Fin s → ℝ) : HopfAlgebra ℂ (quaternionicResidualOrdinaryCompactCoordinates s m v) := inferInstance

local notation "B" d:arg => quaternionicResidualOrdinaryCompactCoordinates s m d

theorem levi_compatibility (c d : Fin s → ℝ)
    (φ : (B c) →ₐc[ℂ] (B d)) (i : (L d) →ₗ⁅ℂ⁆ (L c))
    (hφ : φ.comp (R c).hom = (R d).hom) (hi : ∀ x : (L d), (i x).val = x.val) :
    i.comp (Q d).inclusion = (coordinateRestrictedPair (Q c) φ).inclusion ∧
    (i.toLinearMap.rTensor (B d)).comp (Q d).adjoint.coact =
      (coordinateRestrictedPair (Q c) φ).adjoint.coact.comp i.toLinearMap :=
  restrict_to_levi (originalQuaternionicSymplecticCartanPair (s + m) s).pairCoordinates
    (Q c) (Q d) (R c).hom (R d).hom φ hφ i hi
    (quaternionicResidualOrdinaryLeviPair_inclusion s m c)
    (quaternionicResidualOrdinaryLeviPair_inclusion s m d)
    (quaternionicResidualOrdinaryLeviPair_adjoint s m c)
    (quaternionicResidualOrdinaryLeviPair_adjoint s m d)

theorem compact_square (c d : Fin s → ℝ) (e : (K c) ≅ (K d))
    (he : (R c) ≫ e.hom = (R d)) :
    e.hom.hom.comp (R c).hom = (R d).hom ∧ e.inv.hom.comp (R d).hom = (R c).hom ∧
      e.inv.hom.comp e.hom.hom = BialgHom.id ℂ (B c) ∧
      e.hom.hom.comp e.inv.hom = BialgHom.id ℂ (B d) := by
  have hinv : (R d) ≫ e.inv = (R c) := by rw [← he,Category.assoc,e.hom_inv_id,Category.comp_id]
  let A := CommHopfAlgCat.of ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
  refine ⟨?_,?_,?_,?_⟩
  · ext x
    exact congrArg (fun f : A ⟶ (K d) ↦ f.hom x) he
  · ext x
    exact congrArg (fun f : A ⟶ (K c) ↦ f.hom x) hinv
  · ext x
    exact congrArg (fun f : (K c) ⟶ (K c) ↦ f.hom x) e.hom_inv_id
  · ext x
    exact congrArg (fun f : (K d) ⟶ (K d) ↦ f.hom x) e.inv_hom_id


end ClassicalFPP.SectionFive.QuaternionicRay
