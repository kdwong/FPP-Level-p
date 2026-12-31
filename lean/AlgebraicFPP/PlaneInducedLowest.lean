import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneStringsLowest
import AlgebraicFPP.PlaneCompactFrobenius
import ClassicalFPP.SectionFiveQuaternionicEvaluationDetermines

/-! Lowestness in normalized induction with the given compact coefficient. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)

open RationalComodule TauCeti.Comodule OrdinaryInduction
variable {r b : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {B₀ : Type} [CommRing B₀] [HopfAlgebra ℂ B₀]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B₀} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) (hr : r ≤ b) (E : Basis (Fin r ⊕ Fin b) ℂ D.h)
  {μ σ : CompactType A} {χ ψ : Dual ℂ D.h} {a p : Fin r → ℕ} {q : Fin b → ℕ}

variable {L W V : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V] [Module ℂ V] {Z : TauCeti.Comodule ℂ B L}
  {c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V} (R : SpinTorus D E)
  (j : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)

variable {m : Type} [LieRing m] [LieAlgebra ℂ m] {M : GKCoordinates B m} [M.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates M) (U : Representations.{0} M)
  (ξ : PairCharacter N.parabolicData.parabolicPair)
local notation "S₀" => (N.parameterFunctor ξ P.preservesBracket).obj U
local notation "pr₀" => N.parameterEvaluation P.preservesBracket ξ U
local notation "j₀" => N.parabolicData.compact.coordinate

theorem compact_occurring_plane_type
    (hc : (ξ.value : B) = 1) (he : SectionFive.CompactEvaluationDetermines (S₀) (pr₀))
    (ho : σ.Occurs (S₀).coaction) :
    letI := compactRestriction (j₀) σ
    letI := U.coaction
    ∃ f : Hom ℂ B (Fin σ.dim → ℂ) U.V, f.toLinearMap ≠ 0 := by
  let _ := σ.action
  let _ := (S₀).coaction
  let _ := compactRestriction (j₀) σ
  let _ := U.coaction
  obtain ⟨v,hv⟩ := ho
  let f := N.parameterEvaluationFixedFibre P.preservesBracket ξ U σ.action hc v
  refine ⟨f,fun h ↦ hv ?_⟩
  have eq : v = 0 := by
    apply he _ σ.action
    intro z
    rw [← N.parameterEvaluationFixedFibre_apply P.preservesBracket ξ U σ.action hc v z]
    change f.toLinearMap z = (pr₀) 0
    rw [h,LinearMap.zero_apply,map_zero]
  rw [eq]
  rfl

include C in
theorem lowest_plane_type (G : PlaneCoordinates D E)
    (hz : ∀ Y, atPoint R.z P.adjoint Y = Y)
    (hc : (ξ.value : B) = 1) (he : SectionFive.CompactEvaluationDetermines (S₀) (pr₀))
    (ho : μ.Occurs (S₀).coaction) (hμ : D.IsHighestWeight μ χ) (base : PlaneRows E.dualBasis a 0 χ)
    {l : Fin r → ℕ} (hd : ∀ i, l i = a i + 1) (hb : ∀ i, l i ≤ 2 * (b-r) + 3)
    (S : PositiveStrings hr E l R (j₀) U.coaction W) :
    D.IsLowest (S₀).coaction μ :=
  S.lowest C G hz ho hμ base hd hb (fun _ hs ↦ compact_occurring_plane_type N U ξ hc he hs)

#print axioms lowest_plane_type
end ClassicalFPP.SectionSeven
