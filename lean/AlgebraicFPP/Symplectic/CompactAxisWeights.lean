import AlgebraicFPP.Symplectic.CompactAxesOccurrence

/-! A diagonal weight and vanishing of the allowed off-diagonal actions
determine the compact character of the Levi. -/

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

theorem occurs_of_axis_weights (M : Representations.{u} Q.leviPair)
    (τ : LeviCompactType B) (ζ : C.Weight) (hζ : C.IsLeviHighestWeight τ ζ)
    (f : Q.l →ₗ[ℂ] ℂ) (hf : ∀ A B : Q.l, A.val ∈ P.k → f ⁅A,B⁆ = 0)
    (ht : ∀ T, f ((j) (C.includeCompact T)) = ζ T)
    {I : Type u} [Fintype I] [DecidableEq I] (m : Q.l →ₗ[ℂ] Matrix I I ℂ)
    (hm : Function.Injective m) (a : I → D.h)
    (ha : ∀ i, m ((j) (C.includeCompact (a i))) = single i i 1)
    (W : I → ℂ) (hW : ∀ i, ζ (a i) = W i)
    (R : I → I → Prop)
    (ho : ∀ U : Q.l, U.val ∈ P.k → ∀ i k, i ≠ k → m U i k ≠ 0 →
      R i k ∧ ∃ Y : Q.l, Y.val ∈ P.k ∧ m Y = single i k 1 ∧ f Y = 0)
    (w : M.V) (hw : w ≠ 0)
    (hd : ∀ i, M.action ((j) (C.includeCompact (a i))) w = W i • w)
    (hkill : ∀ i k, i ≠ k → R i k → ∀ Y, m Y = single i k 1 → M.action Y w = 0) :
    τ.Occurs M.coaction := by
  refine C.occurs_of_compact_axes M τ ζ hζ f hf ht m hm a ha w hw ?_ ?_
  · intro i
    rw [hW, hd]
  intro U hU i k hik h
  obtain ⟨hr,Y,hY,hY',hy⟩ := ho U hU i k hik h
  exact ⟨Y,hY,hY',hy,hkill i k hik hr Y hY'⟩

end ClassicalFPP.BottomLayerCartan
