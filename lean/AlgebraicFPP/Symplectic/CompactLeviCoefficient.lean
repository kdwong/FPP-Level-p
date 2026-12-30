import AlgebraicFPP.Symplectic.LeviCharacter
import AlgebraicFPP.Symplectic.ScalarCoefficient
import AlgebraicFPP.Symplectic.PolarScalars

/-! A compact character on an actual Levi and a matrix coefficient
of the original algebraic representation of that Levi. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 990000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)


local notation "L" => Q.l.comap P.k.incl
open PolarRestriction

local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

def compactLeviEmbedding {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B) :
    Q.l.comap P.k.incl →ₗ⁅ℂ⁆ Q.l where
  toFun X := ⟨X.val.val,X.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

theorem compactLeviEmbedding_inclusion (X : AlgebraicGroupLieAlgebra ℂ B) :
    compactLeviEmbedding Q (C.compactLeviLieEquiv X) = Q.leviPair.inclusion X := by
  apply Subtype.ext
  exact (C.compactLeviLieEquiv_ambient X).trans
    (DFunLike.congr_fun Q.levi_inclusion X).symm

theorem compactLeviEmbedding_cartan (T : D.h) :
    compactLeviEmbedding Q (C.compactCartanIntoLevi T) = (j) (C.includeCompact T) :=
  Subtype.ext (C.include_eq T).symm

theorem compact_levi_coefficient (X : Representations.{u} Q.leviPair)
    (τ : LeviCompactType B) (ζ : C.Weight)
    (ho : τ.Occurs X.coaction) (hζ : C.IsLeviHighestWeight τ ζ)
    (f : Q.l →ₗ[ℂ] ℂ) (hf : ∀ A B : Q.l, A.val ∈ P.k → f ⁅A,B⁆ = 0)
    (ht : ∀ T, f ((j) (C.includeCompact T)) = ζ T) :
    ∃ (v : X.V) (p : X.V →ₗ[ℂ] (Fin τ.dim → ℂ)), p v ≠ 0 ∧
      (∀ T, ScalarOn X.action v p ((j) (C.includeCompact T)) (ζ T)) ∧
      (∀ A : Q.l, A.val ∈ P.k → f A = 0 → ScalarOn X.action v p A 0) := by
  let F := f.comp (compactLeviEmbedding Q).toLinearMap
  have hF (A B : L) : F ⁅A,B⁆ = 0 := by
    change f (compactLeviEmbedding Q ⁅A,B⁆) = 0
    rw [(compactLeviEmbedding Q).map_lie]
    exact hf _ _ A.val.property
  have hc (T : D.h) : F (C.compactCartanIntoLevi T) = ζ T := by
    change f (compactLeviEmbedding Q (C.compactCartanIntoLevi T)) = _
    rw [C.compactLeviEmbedding_cartan,ht]
  letI := τ.action
  obtain ⟨hk,hd⟩ := C.levi_character_action τ ζ hζ F hF hc
  obtain ⟨v,p,hn,hs⟩ := RationalComodule.compact_scalar_coefficient X τ.action τ.simple ho
  refine ⟨v,p,hn,?_,?_⟩
  · intro T
    have he : Q.leviPair.inclusion (C.tangent T) = (j) (C.includeCompact T) :=
      Subtype.ext ((C.tangent_eq T).trans (C.include_eq T).symm)
    rw [← he]
    exact hs _ _ (hd T)
  · intro A hA hz
    let Y : L := ⟨⟨A.val,hA⟩,A.property⟩
    let U := C.compactLeviLieEquiv.symm Y
    have he : C.compactLeviLieEquiv U = Y := C.compactLeviLieEquiv.apply_symm_apply Y
    have he' : Q.leviPair.inclusion U = A := by
      rw [← C.compactLeviEmbedding_inclusion,he]
      rfl
    have hz' : F (C.compactLeviLieEquiv U) = 0 := by rw [he]; exact hz
    rw [← he']
    apply hs
    intro z
    rw [zero_smul]
    exact hk U hz' z

end ClassicalFPP.BottomLayerCartan
