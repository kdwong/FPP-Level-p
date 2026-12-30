import AlgebraicFPP.MatrixFactorRestriction
import AlgebraicFPP.MatrixSummandCartan

/-! Restriction of a Levi parameter to a single fibre of a matrix ideal. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace PolarRestriction.Fibre.Realization
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (V : BottomLayerCartan D Q)
  {S L : Type} [LieRing S] [LieAlgebra ℂ S] [LieRing L] [LieAlgebra ℂ L]
  {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ}
  (M : Realization L w) (E : (L × S) ≃ₗ⁅ℂ⁆ Q.l)
  (a : I → D.h)
  (ha : ∀ i, ∃ X : L, M.matrix X = single i i 1 ∧
    LieSubalgebra.inclusion Q.cartan_le_levi (V.includeCompact (a i)) = E (X,0))

local notation "j₀" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "j₁" => (j₀).toLinearMap.comp V.includeCompact
local notation "f₁" => (LieHom.fst ℂ L S).comp E.symm.toLieHom
local notation "f₂" => (LieHom.snd ℂ L S).comp E.symm.toLieHom
local notation "p₁" => M.matrix.comp (f₁)
variable [IsLieAbelian Q.C.h]
include ha

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]
  {x : ℝ} {n : ℕ} (b : Fin n ≃ {i // w i = x})

local notation "𝔪" => Matrix (Fin n) (Fin n) ℂ
local notation "ι₁" => E.toLieHom.comp (LieHom.inl ℂ L S)

/-- Each fibre of the specified summand inherits the restriction
of the Levi parameter to its diagonal axes, with no contribution
from the complement. -/
theorem summand_character (X : Representations.{0} Q.leviPair)
    (η : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter X η) :
    HasInfinitesimalCharacter (X.action.comp ((ι₁).comp (M.inclusion b)))
      (matrixShiftedCartanCharacter n (lowerCartanProjection n)
        (fun i ↦ η (V.includeCompact (a (b i).val)))) := by
  let f := (M.project b).comp (f₁)
  let l := (ι₁).comp (M.inclusion b)
  have hf (Z : 𝔪) : f (l Z) = Z := by
    change M.project b (E.symm (E (M.inclusion b Z,0))).1 = _
    rw [E.symm_apply_apply,M.project_inclusion]
  have hc (Z : 𝔪) (Y : Q.l) (hy : f Y = 0) : ⁅l Z,Y⁆ = 0 := by
    apply E.symm.injective
    change E.symm ⁅E (M.inclusion b Z,0),Y⁆ = E.symm 0
    rw [E.symm.map_lie,E.symm_apply_apply,map_zero]
    exact Prod.ext (M.commuting b Z (E.symm Y).1 hy) (zero_lie _)
  let e := productOfSection f l hf hc
  let r : Q.C.h →ₗ⁅ℂ⁆ matrixDiagonalLie n :=
    { toFun := fun H ↦ ⟨f ((j₀) H),by
        intro i k hik
        exact M.summand_diagonal V E a ha H (show (b i).val ≠ (b k).val from
          fun h ↦ hik (b.injective (Subtype.ext h)))⟩
      map_add' := fun _ _ ↦ Subtype.ext ((f.comp (j₀)).map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext ((f.comp (j₀)).map_smul _ _)
      map_lie' := fun {_ _} ↦ Subtype.ext ((f.comp (j₀)).map_lie _ _) }
  have hr : (matrixDiagonalLie n).incl.comp r =
      ((LieHom.fst ℂ (𝔪) f.ker).comp e.symm.toLieHom).comp (j₀) := by
    apply LieHom.ext
    intro H
    rfl
  have he : e.toLieHom.comp (LieHom.inl ℂ (𝔪) f.ker) = l :=
    LieHom.ext (fun Z ↦ productOfSection_axis f l hf hc Z)
  have hrow : productMatrixParameterRow Q n e r hr η =
      fun i ↦ η (V.includeCompact (a (b i).val)) := by
    funext i
    obtain ⟨Y,hY,hi⟩ := ha (b i).val
    have h₁ : M.inclusion b (single i i 1) = Y := by
      apply M.inj
      rw [M.matrix_inclusion,extend_single,hY]
    rw [productMatrixParameterRow]
    apply congrArg η
    apply Subtype.ext
    change (e ((matrixDiagonalUnit n i).val,0)).val =
      ((j₀) (V.includeCompact (a (b i).val))).val
    rw [matrixDiagonalUnit_coe,hi,show ∀ Z, e (Z,0) = l Z from productOfSection_axis f l hf hc]
    change (E (M.inclusion b (single i i 1),0)).val = _
    rw [h₁]
  have h := matrixFactor_character Q n e r hr X η hχ
  rw [hrow,he] at h
  exact h

end PolarRestriction.Fibre.Realization

end ClassicalFPP
