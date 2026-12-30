import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.QuaternionicRaySquare

/-! Existence of a compatible Lie identification over a fixed compact identification. -/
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

private theorem same_subalgebra_equiv {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {T₁ T₂ : LieSubalgebra ℂ g} (he : T₁ = T₂) :
    ∃ v : T₁ ≃ₗ⁅ℂ⁆ T₂, ∀ x : T₁, (v x).val = x.val := by
  subst T₂
  exact ⟨LieEquiv.refl, fun _ ↦ rfl⟩

theorem exists_pair_identification (c d : Fin s → ℝ) (e : (K c) ≅ (K d))
    (he : (R c) ≫ e.hom = (R d)) (hL : (L c) = (L d)) :
    ∃ v : (L c) ≃ₗ⁅ℂ⁆ (L d), (∀ x : (L c), (v x).val = x.val) ∧
    let φ : (B c) →ₐc[ℂ] (B d) := e.hom.hom
    let ψ : (B d) →ₐc[ℂ] (B c) := e.inv.hom
    let i := v.symm.toLieHom
    let j := v.toLieHom
    (φ.comp (R c).hom = (R d).hom ∧ ψ.comp (R d).hom = (R c).hom ∧
      ψ.comp φ = BialgHom.id ℂ (B c) ∧ φ.comp ψ = BialgHom.id ℂ (B d)) ∧
    (i.comp (Q d).inclusion = (coordinateRestrictedPair (Q c) φ).inclusion ∧
      (i.toLinearMap.rTensor (B d)).comp (Q d).adjoint.coact =
        (coordinateRestrictedPair (Q c) φ).adjoint.coact.comp i.toLinearMap) ∧
    (j.comp (Q c).inclusion = (coordinateRestrictedPair (Q d) ψ).inclusion ∧
      (j.toLinearMap.rTensor (B c)).comp (Q c).adjoint.coact =
        (coordinateRestrictedPair (Q d) ψ).adjoint.coact.comp j.toLinearMap) :=
  (same_subalgebra_equiv hL).elim fun v hv ↦ ⟨v, hv, pair_square s m c d e he v hv⟩

end ClassicalFPP.SectionFive.QuaternionicRay
