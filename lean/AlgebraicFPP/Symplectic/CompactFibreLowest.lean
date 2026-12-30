import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.CompactFibreVector

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 550000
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

variable {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ}

/-- A lowest compact type with scalar diagonal action supplies a vector
on which the compact blocks act by the corresponding weighted trace. -/
theorem compact_levi_vector (X : Representations.{u} Q.leviPair)
    (E : Fibre.Realization Q.l w) (s : I → Bool) (W : I → ℂ) (a : I → D.h)
    (f : Q.l →ₗ[ℂ] ℂ) (hf : ∀ A B : Q.l, A.val ∈ P.k → f ⁅A,B⁆ = 0)
    (hoff : ∀ i k, i ≠ k → s i = s k → ∀ Y : Q.l,
      E.matrix Y = single i k 1 → Y.val ∈ P.k ∧ f Y = 0)
    (hmat : ∀ i, E.matrix ((j) (C.includeCompact (a i))) = single i i 1)
    (μ : C.Weight)
    (ht : ∀ ζ : C.Weight, μ = ζ + C.noncompactShift → ∀ T, f ((j) (C.includeCompact T)) = ζ T)
    (hw : ∀ ζ : C.Weight, μ = ζ + C.noncompactShift → ∀ i, ζ (a i) = W i)
    (h : ∃ τ ζ, C.IsLeviLowest X τ ζ ∧ μ = ζ + C.noncompactShift) :
    ∃ v : X.V, v ≠ 0 ∧ ∀ Y : Q.l, (∀ i k, s i ≠ s k → E.matrix Y i k = 0) →
      X.action Y v = weightedTrace W (E.matrix Y) • v := by
  obtain ⟨τ,ζ,hτ,hζ⟩ := h
  obtain ⟨v,r,hn,hd,ho⟩ := C.compact_levi_coefficient X τ ζ hτ.1 hτ.2.1 f hf (ht ζ hζ)
  refine ⟨v,fun he ↦ hn ((congrArg r he).trans (map_zero r)),?_⟩
  refine E.eigen_of_compact_character s W X.action v r (fun Y ↦ Y.val ∈ P.k) f ho hoff ?_
  intro i Y hY
  have hy : Y = (j) (C.includeCompact (a i)) := E.inj (hY.trans (hmat i).symm)
  exact (congrArg (fun U : Q.l ↦ X.action U v) hy).trans
    ((hd (a i)).1.trans (congrArg (fun z : ℂ ↦ z • v) (hw ζ hζ i)))

end ClassicalFPP.BottomLayerCartan
