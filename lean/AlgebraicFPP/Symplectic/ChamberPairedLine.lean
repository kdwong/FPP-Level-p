import AlgebraicFPP.Symplectic.ChamberEndLine
import ClassicalFPP.SectionFiveQuaternionicEndFrobeniusTypes
import ClassicalFPP.SectionFiveExchangeSignedDegree

/-! Restriction to the diagonal first line in the end-wall calculation. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing


theorem intertwines_first_line {m r k : ℕ}
    (φ : ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ[ℂ]
      Sym[ℂ]^k (ℂ × ℂ))
    (hφ : ∀ (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) w,
      φ (TensorProduct.map (minusculeDefiningLieHom
            (minusculeLineLieHom (0 : Fin (m + 1)) X)) LinearMap.id w +
          TensorProduct.map LinearMap.id (quaternionicCompactLineSymmetricLieAction r X) w) =
        quaternionicCompactLineSymmetricLieAction k X (φ w)) :
    let f := φ.comp (TensorProduct.map (endDefiningLine m) LinearMap.id)
    ∀ (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) z,
      f (TensorProduct.map (quaternionicCompactLineDefiningLieAction X) LinearMap.id z +
        TensorProduct.map LinearMap.id (quaternionicCompactLineSymmetricLieAction r X) z) =
        quaternionicCompactLineSymmetricLieAction k X (f z) := by
  intro f X z
  have he : f.comp
      (TensorProduct.map (quaternionicCompactLineDefiningLieAction X) LinearMap.id +
        TensorProduct.map LinearMap.id (quaternionicCompactLineSymmetricLieAction r X)) =
      (quaternionicCompactLineSymmetricLieAction k X).comp f := by
    apply TensorProduct.ext'
    intro v w
    have h := congrArg
      (fun y ↦ φ (y ⊗ₜ[ℂ] w + endDefiningLine m v ⊗ₜ[ℂ]
        quaternionicCompactLineSymmetricLieAction r X w)) (hEndDefiningLineAction (m := m) X v)
    change φ ((TensorProduct.map (endDefiningLine m) LinearMap.id)
      (quaternionicCompactLineDefiningLieAction X v ⊗ₜ[ℂ] w +
       v ⊗ₜ[ℂ] quaternionicCompactLineSymmetricLieAction r X w)) = _
    rw [map_add]
    exact h.trans (hφ X (endDefiningLine m v ⊗ₜ[ℂ] w))
  exact LinearMap.congr_fun he z

theorem small_frobenius_types {s k : ℕ} (σ : Fin s ⊕ Fin s) (hk : k ≤ 1)
    (hσ : k = 1 → minusculeShiftDegree σ = -1) (r : ℕ)
    (hdegree : (r : ℤ) ≤
      (k : ℤ) +
        minusculeShiftDegree σ)
    (f : ((ℂ × ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ[ℂ]
      Sym[ℂ]^k (ℂ × ℂ))
    (hf : f ≠ 0)
    (hline : ∀ (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) v,
      f (TensorProduct.map (quaternionicCompactLineDefiningLieAction X) LinearMap.id v +
        TensorProduct.map LinearMap.id (quaternionicCompactLineSymmetricLieAction r X) v) =
        quaternionicCompactLineSymmetricLieAction
          (k) X (f v)) :
    (k = 0 ∧
      minusculeShiftDegree σ = 1 ∧ r = 1) ∨
      (k = 1 ∧ r = 0) := by
  let a := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
  letI : LieRingModule a (ℂ × ℂ) :=
    LieRingModule.compLieHom _ quaternionicCompactLineDefiningLieAction
  letI : LieModule ℂ a (ℂ × ℂ) :=
    LieModule.compLieHom _ quaternionicCompactLineDefiningLieAction
  letI endSymmetricRing (d : ℕ) : LieRingModule a (Sym[ℂ]^d (ℂ × ℂ)) :=
    LieRingModule.compLieHom _ (quaternionicCompactLineSymmetricLieAction d)
  letI endSymmetricModule (d : ℕ) : LieModule ℂ a (Sym[ℂ]^d (ℂ × ℂ)) :=
    LieModule.compLieHom _ (quaternionicCompactLineSymmetricLieAction d)
  let φ : ((ℂ × ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ⁅ℂ,a⁆ Sym[ℂ]^k (ℂ × ℂ) :=
    { f with map_lie' := fun {X v} ↦ hline X v }
  have hφ : φ ≠ 0 := by
    intro hzero
    exact hf (congrArg LieModuleHom.toLinearMap hzero)
  apply quaternionicCompactLineEnd_additional_types r k (minusculeShiftDegree σ)
    (hk) (by cases σ <;> simp [minusculeShiftDegree])
    (hσ)
    hdegree φ hφ
end ClassicalFPP.SectionFive.Chamber
