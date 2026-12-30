import SharedGK.Modules.Basic
import ClassicalFPP.CompactHighestWeightExtension

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ClassicalFPP.RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing
variable {A₀ B g₀ V : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
    {P : CartanPair A₀ g₀} {D : CompactWeightData P}
    [AddCommGroup V] [Module ℂ V]

/-- The highest-weight equations for a rational compact representation,
without an irreducibility requirement. -/
def CompactWeightData.HasHighestVector (D : CompactWeightData P)
    (c : RationalRepresentation A₀ V) (ξ₀ : Module.Dual ℂ D.h) : Prop :=
  ∃ v : V, v ≠ 0 ∧
    (∀ H : D.h, P.compactRationalAction c (H : P.k) v = ξ₀ H • v) ∧
    ∀ Y : positiveRootSubalgebra D.h D.positiveElement,
      P.compactRationalAction c (Y : P.k) v = 0

variable [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B}
    [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)

include C in
/-- On a connected compact group, a highest vector of the weight
of a prescribed simple type gives an occurrence of that type. -/
theorem BottomLayerCartan.occurs_of_highest_vector
    (hred : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
    (c : RationalRepresentation A₀ V) (δ : CompactType A₀) (ξ₀ : Module.Dual ℂ D.h)
    (hδ : D.IsHighestWeight δ ξ₀) (hc : D.HasHighestVector c ξ₀) :
    δ.Occurs c := by
  obtain ⟨v,hv,h₁,h₂⟩ := (P.compactTypeGKModule_highest_iff C.ambientPoints D δ ξ₀).mp hδ
  obtain ⟨w,hw,h₃,h₄⟩ := hc
  let T := P.compactTypeGKModule C.ambientPoints δ
  let U := P.compactRationalModule C.ambientPoints c
  letI : FiniteDimensional ℂ (P.compactTypeGKModule C.ambientPoints δ).V :=
    inferInstanceAs (FiniteDimensional ℂ (Fin δ.dim → ℂ))
  obtain ⟨f,hf⟩ := C.exists_compactMorphism_of_highestVector hred
    (P.compactTypeGKModule_irreducible C.ambientPoints δ) ξ₀ hv ⟨h₁,h₂⟩ U w ⟨h₃,h₄⟩
  let g : (Fin δ.dim → ℂ) →ₗ[ℂ] V := Representations.linearMap f
  have hg : (g.rTensor (ℂ ⊗[ℝ] A₀)).comp δ.action.coact = c.coact.comp g := by
    have eq : (g.rTensor (ℂ ⊗[ℝ] A₀)).comp T.coaction.coact = U.coaction.coact.comp g :=
      (Representations.morphism_intertwines f).2.symm
    have ht : T.coaction = δ.action := P.compactRationalModule_coaction C.ambientPoints δ.action
    have hu : U.coaction = c := P.compactRationalModule_coaction C.ambientPoints c
    rw [ht,hu] at eq
    exact eq
  letI := δ.action
  letI := c
  refine ⟨⟨g,hg⟩,fun he ↦ hw ?_⟩
  exact hf.symm.trans (LinearMap.congr_fun he v)

end ClassicalFPP
