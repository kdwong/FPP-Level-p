import ClassicalFPP.SectionFiveQuaternionicCompactCartan
import ClassicalFPP.ProductRationalTensorDifferential

/-! Infinitesimal action of the original quaternionic compact product. -/

noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.RationalComodule TauCeti.Comodule ClassicalFPP.SectionSix
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε

private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- The infinitesimal action of a rational external tensor product on
the original compact Lie algebra is the sum of its two factor actions. -/
theorem originalQuaternionic_productTensor_differential
    (τ : CompactType (quaternionicCompactCoordinateAlgebra p))
    (η : CompactType (quaternionicCompactCoordinateAlgebra q))
    (Y : (P).k) (u : Fin τ.dim → ℂ) (v : Fin η.dim → ℂ) :
    letI := τ.action
    letI := η.action
    letI := productRationalTensor τ.action η.action
    compactRationalLieAction P (productRationalTensor τ.action η.action) Y
      (u ⊗ₜ[ℂ] v) =
      (lieAction (Fin τ.dim → ℂ)
        ((quaternionicCompactDefiningLieEquiv p).symm
          (originalQuaternionicCompactLieEquiv p q Y).1) u) ⊗ₜ[ℂ] v +
      u ⊗ₜ[ℂ] (lieAction (Fin η.dim → ℂ)
        ((quaternionicCompactDefiningLieEquiv q).symm
          (originalQuaternionicCompactLieEquiv p q Y).2) v) := by
  letI := τ.action
  letI := η.action
  letI := productRationalTensor τ.action η.action
  let T := (compactTangentEquiv P).symm Y
  have hY : Y = compactTangentEquiv P T := by
    exact ((compactTangentEquiv P).apply_symm_apply Y).symm
  have h₁ : (originalQuaternionicCompactLieEquiv p q Y).1 =
      quaternionicCompactDefiningLieEquiv p
        (coordinateTangentMap
          (productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
            (quaternionicCompactCoordinateAlgebra q)) T) := by
    rw [hY]
    simp only [originalQuaternionicCompactLieEquiv, LieEquiv.trans_apply,
      LieEquiv.symm_apply_apply, quaternionicCompactProductDefiningLieEquiv]
    change (((quaternionicCompactDefiningLieEquiv p).toLinearEquiv.prodCongr
      (quaternionicCompactDefiningLieEquiv q).toLinearEquiv)
        (productCoordinateTangentEquiv
          (quaternionicCompactCoordinateAlgebra p)
          (quaternionicCompactCoordinateAlgebra q) T)).1 = _
    simp only [LinearEquiv.prodCongr_apply, productCoordinateTangentEquiv_fst]
    rfl
  have h₂ : (originalQuaternionicCompactLieEquiv p q Y).2 =
      quaternionicCompactDefiningLieEquiv q
        (coordinateTangentMap
          (productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
            (quaternionicCompactCoordinateAlgebra q)) T) := by
    rw [hY]
    simp only [originalQuaternionicCompactLieEquiv, LieEquiv.trans_apply,
      LieEquiv.symm_apply_apply, quaternionicCompactProductDefiningLieEquiv]
    change (((quaternionicCompactDefiningLieEquiv p).toLinearEquiv.prodCongr
      (quaternionicCompactDefiningLieEquiv q).toLinearEquiv)
        (productCoordinateTangentEquiv
          (quaternionicCompactCoordinateAlgebra p)
          (quaternionicCompactCoordinateAlgebra q) T)).2 = _
    simp only [LinearEquiv.prodCongr_apply, productCoordinateTangentEquiv_snd]
    rfl
  rw [h₁, h₂, LieEquiv.symm_apply_apply, LieEquiv.symm_apply_apply]
  rw [hY, compactRationalLieAction_tangent P
    (productRationalTensor τ.action η.action) T]
  simp only [lieAction_apply]
  exact pushed_tensor_differential τ.action η.action
    (productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
      (quaternionicCompactCoordinateAlgebra q))
    (productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
      (quaternionicCompactCoordinateAlgebra q)) T u v

end ClassicalFPP.SectionFive
