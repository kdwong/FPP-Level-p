import ClassicalFPP.SectionFourOriginalCompactHighestCriterion
import ClassicalFPP.CorestrictionTensor

/-! Highest vectors transported along an injective compact coordinate map. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (n : ℕ) {B₀ : Type} [CommRing B₀] [HopfAlgebra ℝ B₀]
  (φ : (ℂ ⊗[ℝ] B₀) →ₐc[ℂ] (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n))
  (hφ : Function.Injective φ)
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "B" => ℂ ⊗[ℝ] B₀
local notation "P" => originalSymplecticCartanPair n
local notation "Kmat" => originalNativeCompactLieEquiv n

private theorem corestrict_compact_matrix_action (σ : CompactType B₀) (T : (P).k)
    (v : Fin σ.dim → ℂ) :
    originalCompactMatrixAction n (corestrictCompactType φ.toCoalgHom hφ σ).action ((Kmat) T) v =
      (letI := σ.action; coactComponent (tangentFunctional B
        (coordinateTangentMap φ (originalCompactTangentEquiv n T))) v) := by
  simp only [originalCompactMatrixAction, LieHom.comp_apply, LieEquiv.trans_apply,
    LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply]
  change (letI : TauCeti.Comodule ℂ A (Fin σ.dim → ℂ) :=
      corestrictRationalComodule φ.toCoalgHom σ.action;
      coactComponent (tangentFunctional A (originalCompactTangentEquiv n T)) v) = _
  rw [corestrict_coactComponent]
  exact congrArg (fun ℓ : B →ₗ[ℂ] ℂ ↦ letI := σ.action; coactComponent ℓ v)
    (coordinateTangentMap_functional φ (originalCompactTangentEquiv n T)).symm

/-- Under the actual tangent-matrix comparison, diagonal and positive-root
equations on the source compact type give the original compact highest
weight after transport, using the same nonzero vector. -/
theorem originalCompactType_highest_of_corestrict
    (m : AlgebraicGroupLieAlgebra ℂ B → Matrix (Fin n) (Fin n) ℂ)
    (hm : ∀ T : (P).k,
      m (coordinateTangentMap φ (originalCompactTangentEquiv n T)) = (Kmat) T)
    (σ : CompactType B₀) (α : Fin n → ℂ) (v : Fin σ.dim → ℂ) (hv : v ≠ 0)
    (hdiag : ∀ (Y : AlgebraicGroupLieAlgebra ℂ B) (a : Fin n → ℂ), m Y = Matrix.diagonal a →
      (letI := σ.action; coactComponent (tangentFunctional B Y) v) = (∑ i, α i * a i) • v)
    (hupper : ∀ Y : AlgebraicGroupLieAlgebra ℂ B,
      (∀ i j : Fin n, j ≤ i → m Y i j = 0) →
      (letI := σ.action; coactComponent (tangentFunctional B Y) v) = 0) :
    (originalNativeCompactWeightData n).IsHighestWeight
      (corestrictCompactType φ.toCoalgHom hφ σ) (originalNativeCompactWeight n α) := by
  apply originalCompactType_highest_of_matrix_equations n
    (corestrictCompactType φ.toCoalgHom hφ σ) α v hv
  · intro a
    let T := (Kmat).symm (Matrix.diagonal a)
    have he : (Kmat) T = Matrix.diagonal a := (Kmat).apply_symm_apply _
    calc
      _ = originalCompactMatrixAction n (corestrictCompactType φ.toCoalgHom hφ σ).action ((Kmat) T) v :=
        congrArg (fun X ↦ originalCompactMatrixAction n
          (corestrictCompactType φ.toCoalgHom hφ σ).action X v) he.symm
      _ = (letI := σ.action; coactComponent (tangentFunctional B
          (coordinateTangentMap φ (originalCompactTangentEquiv n T))) v) :=
        corestrict_compact_matrix_action n φ hφ σ T v
      _ = _ := hdiag _ a ((hm T).trans he)
  · intro X hX
    let T := (Kmat).symm X
    have he : (Kmat) T = X := (Kmat).apply_symm_apply _
    calc
      _ = originalCompactMatrixAction n (corestrictCompactType φ.toCoalgHom hφ σ).action ((Kmat) T) v :=
        congrArg (fun Y ↦ originalCompactMatrixAction n
          (corestrictCompactType φ.toCoalgHom hφ σ).action Y v) he.symm
      _ = (letI := σ.action; coactComponent (tangentFunctional B
          (coordinateTangentMap φ (originalCompactTangentEquiv n T))) v) :=
        corestrict_compact_matrix_action n φ hφ σ T v
      _ = 0 := hupper _ (by rw [hm T, he]; exact hX)

end ClassicalFPP.SectionFour
