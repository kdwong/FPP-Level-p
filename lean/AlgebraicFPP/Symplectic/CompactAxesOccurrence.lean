import AlgebraicFPP.Symplectic.CompactLeviCoefficient
import AlgebraicFPP.Symplectic.CompactScalarOccurrence

/-! Recognition of the compact character of a Levi by its simple matrix units. -/

noncomputable section

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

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


theorem occurs_of_compact_axes (M : Representations.{u} Q.leviPair)
    (τ : LeviCompactType B) (ζ : C.Weight) (hζ : C.IsLeviHighestWeight τ ζ)
    (f : Q.l →ₗ[ℂ] ℂ) (hf : ∀ A B : Q.l, A.val ∈ P.k → f ⁅A,B⁆ = 0)
    (ht : ∀ T, f ((j) (C.includeCompact T)) = ζ T)
    {I : Type u} [Fintype I] [DecidableEq I] (m : Q.l →ₗ[ℂ] Matrix I I ℂ)
    (hm : Function.Injective m) (a : I → D.h)
    (ha : ∀ i, m ((j) (C.includeCompact (a i))) = single i i 1)
    (w : M.V) (hw : w ≠ 0)
    (hd : ∀ i, M.action ((j) (C.includeCompact (a i))) w = ζ (a i) • w)
    (ho : ∀ U : Q.l, U.val ∈ P.k → ∀ i k, i ≠ k → m U i k ≠ 0 →
      ∃ Y : Q.l, Y.val ∈ P.k ∧ m Y = single i k 1 ∧ f Y = 0 ∧ M.action Y w = 0) :
    τ.Occurs M.coaction := by
  let e := C.compactLeviLieEquiv
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    Module.Finite.of_injective e.toLinearEquiv.toLinearMap e.injective
  let F := f.comp (compactLeviEmbedding Q).toLinearMap
  have hF (U V : L) : F ⁅U,V⁆ = 0 := by
    change f (compactLeviEmbedding Q ⁅U,V⁆) = 0
    rw [(compactLeviEmbedding Q).map_lie]
    exact hf _ _ U.val.property
  have hc (T : D.h) : F (C.compactCartanIntoLevi T) = ζ T := by
    change f (compactLeviEmbedding Q (C.compactCartanIntoLevi T)) = _
    rw [C.compactLeviEmbedding_cartan,ht]
  letI := τ.action
  obtain ⟨hk,hd'⟩ := C.levi_character_action τ ζ hζ F hF hc
  let m' := m.comp Q.leviPair.inclusion.toLinearMap
  have hm' : Function.Injective m' := by
    intro U V h
    have h' : Q.leviPair.inclusion U = Q.leviPair.inclusion V := hm h
    rw [← C.compactLeviEmbedding_inclusion,← C.compactLeviEmbedding_inclusion] at h'
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun Y : Q.l ↦ Y.val) h'
  apply τ.occurs_of_scalar_units M C.leviPoints C.leviConnected w hw m' hm'
  intro U i k hu
  change m (Q.leviPair.inclusion U) i k ≠ 0 at hu
  by_cases hik : i = k
  · subst k
    have he : Q.leviPair.inclusion (C.tangent (a i)) = (j) (C.includeCompact (a i)) :=
      Subtype.ext ((C.tangent_eq (a i)).trans (C.include_eq (a i)).symm)
    refine ⟨C.tangent (a i),ζ (a i),?_,hd' (a i),?_⟩
    · change m (Q.leviPair.inclusion (C.tangent (a i))) = _
      rw [he,ha]
    · rw [he,hd]
  have hu' : (Q.leviPair.inclusion U).val ∈ P.k := by
    rw [← C.compactLeviEmbedding_inclusion]
    exact (e U).val.property
  obtain ⟨Y,hK,hY,hf',hw'⟩ := ho _ hu' i k hik hu
  let A : L := ⟨⟨Y.val,hK⟩,Y.property⟩
  let V := e.symm A
  have he : e V = A := e.apply_symm_apply A
  have hv : Q.leviPair.inclusion V = Y := by
    rw [← C.compactLeviEmbedding_inclusion,show C.compactLeviLieEquiv V = A from he]
    rfl
  refine ⟨V,0,?_,?_,?_⟩
  · change m (Q.leviPair.inclusion V) = _
    rw [hv,hY]
  · have hz : F (e V) = 0 := by rw [he]; exact hf'
    intro v
    rw [zero_smul]
    exact hk V hz v
  · rw [hv,zero_smul]
    exact hw'

end ClassicalFPP.BottomLayerCartan
