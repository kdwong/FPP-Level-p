import AlgebraicFPP.MatrixFactorCharacter
import ClassicalFPP.SectionFourNativeFactorCartanOrder
import ClassicalFPP.SectionFourMatrixCharacterReindex

/-! Restriction of a Levi parameter without an ordering hypothesis. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 840000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} (Q : ProperThetaStableParabolic P B)
  {S : Type} [LieRing S] [LieAlgebra ℂ S] (n : ℕ)
  (e : (Matrix (Fin n) (Fin n) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
  (r : Q.C.h →ₗ⁅ℂ⁆ matrixDiagonalLie n)
  (hr : (matrixDiagonalLie n).incl.comp r =
    ((LieHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) S).comp e.symm.toLieHom).comp
      (LieSubalgebra.inclusion Q.cartan_le_levi))

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "ι₀" => e.toLieHom.comp (LieHom.inl ℂ (M) S)
local notation "pr" => (LieHom.fst ℂ (M) S).comp e.symm.toLieHom
local notation "I₀" => productMatrixCartanInclusion Q n e r hr
local notation "H₀" => r Q.C.positiveElement
local notation "v₀" => (fun i : Fin n ↦ ((H₀).val i i).re)
include hr

open Langlands.HarishChandra
variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

/-- The character of a general linear summand, in any prescribed order
of its axes. Both the diagonal parameter and the enveloping algebra
action are expressed in the original coordinates. -/
theorem matrixFactor_character
    (Z : Representations.{0} Q.leviPair) (η : Module.Dual ℂ Q.C.h)
    (hz : Q.HasLeviInfinitesimalCharacter Z η) :
    HasInfinitesimalCharacter (Z.action.comp (ι₀))
      (matrixShiftedCartanCharacter n (lowerCartanProjection n)
        (productMatrixParameterRow Q n e r hr η)) := by
  obtain ⟨σ,hσ⟩ := exists_heightOrderPermutation (v₀) (matrixFactor_distinct Q n e r hr)
  let L : (M) ≃ₗ⁅ℂ⁆ (M) := Matrix.reindexLieEquiv σ
  let D := matrixDiagonalReindexLieEquiv n σ
  let Pσ : ((M) × S) ≃ₗ⁅ℂ⁆ ((M) × S) :=
    { __ := L.toLinearEquiv.prodCongr (LinearEquiv.refl ℂ S)
      map_lie' := fun {x y} ↦ Prod.ext (L.map_lie x.1 y.1) rfl }
  let E := Pσ.trans e
  let R := D.symm.toLieHom.comp r
  have hR : (matrixDiagonalLie n).incl.comp R =
      ((LieHom.fst ℂ (M) S).comp E.symm.toLieHom).comp (J) := by
    apply LieHom.ext
    intro H
    exact congrArg L.symm (DFunLike.congr_fun hr H)
  have hh := matrixFactor_character_ordered Q n E R hR hσ Z η hz
  have hu (i : Fin n) : L (matrixDiagonalUnit n i).val = (matrixDiagonalUnit n (σ i)).val := by
    simp only [matrixDiagonalUnit_coe,L,Matrix.reindexLieEquiv_apply,Matrix.reindex_apply,
      Matrix.submatrix_single_equiv,Equiv.symm_symm]
  have hrow : productMatrixParameterRow Q n E R hR η =
      productMatrixParameterRow Q n e r hr η ∘ σ := by
    funext i
    change η (productMatrixCartanInclusion Q n E R hR (matrixDiagonalUnit n i)) =
      η ((I₀) (matrixDiagonalUnit n (σ i)))
    apply congrArg η
    apply Subtype.ext
    change (e (L (matrixDiagonalUnit n i).val,0)).val =
      (e ((matrixDiagonalUnit n (σ i)).val,0)).val
    rw [hu]
  rw [hrow,← matrixShiftedCartanCharacter_permutation n _
    (lowerCartanProjection_spec n)] at hh
  have hm := matrix_hasInfinitesimalCharacter_reindex _ _ hh σ.symm
  have hact : (Z.action.comp (E.toLieHom.comp (LieHom.inl ℂ (M) S))).comp
      (Matrix.reindexLieEquiv σ.symm).toLieHom = Z.action.comp (ι₀) := by
    apply LieHom.ext
    intro x
    change Z.action (e (L (L.symm x),0)) = Z.action (e (x,0))
    rw [L.apply_symm_apply]
  rwa [hact] at hm

end SectionFour

end ClassicalFPP
