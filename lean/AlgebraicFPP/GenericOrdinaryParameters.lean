import AlgebraicFPP.GenericParabolicLine
import AlgebraicFPP.GenericOrderIso
import AlgebraicFPP.AngularGeneric
import AlgebraicFPP.RegularParameterLine

/-! Specialization of a change of order with finitely many normal
directions and countably many exceptional values in each direction. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups
open scoped TensorProduct Classical

namespace ClassicalFPP.SectionThree
open ABPTV OrdinaryInduction OrdinaryInduction.Angular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g)} [P.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]

/-- The prescribed parameter can lie on any number of the exceptional
hyperplanes. The same transverse line is used for both families. -/
theorem GenericOrder.of_generic_isomorphism
    (M N : E → ClassicalFPP.Representations.{0} P) (ν : E)
    (hM : ∀ z, (M ν).HasAffineMotion (fun t : ℂ ↦ M (ν + t • z)))
    (hN : ∀ z, (N ν).HasAffineMotion (fun t : ℂ ↦ N (ν + t • z)))
    (h : Generic (fun μ ↦ Nonempty (M μ ≅ N μ))) :
    GenericOrder (M ν) (N ν) := by
  obtain ⟨n,L,S,hn,hc,he⟩ := h.finite_normals
  obtain ⟨z,hz⟩ := exists_line_infinite_regular L hn S hc ν (fun μ ↦ Nonempty (M μ ≅ N μ)) he
  exact ⟨_,_,hM z,hN z,hz⟩

variable (K : CompactRealization A)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    {B₁ B₂ l₁ l₂ : Type} [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
    [LieRing l₁] [LieAlgebra ℂ l₁] [LieRing l₂] [LieAlgebra ℂ l₂]
    {L₁ : GKCoordinates B₁ l₁} [L₁.Presentation] {L₂ : GKCoordinates B₂ l₂} [L₂.Presentation]
    (T₁ : NormalizedData P L₁) (T₂ : NormalizedData P L₂)
    (Z₁ : ClassicalFPP.Representations.{0} L₁) (Z₂ : ClassicalFPP.Representations.{0} L₂)
    {a₁ a₂ : Type} [AddCommGroup a₁] [Module ℂ a₁] [AddCommGroup a₂] [Module ℂ a₂]
    (D₁ : SplitData T₁ a₁) (D₂ : SplitData T₂ a₂)
    (μ₁ : E → Module.Dual ℂ a₁) (μ₂ : E → Module.Dual ℂ a₂)

local notation "I₁" z:max => ((T₁.parameterFunctor (D₁.character (μ₁ z)) hP).obj Z₁)
local notation "I₂" z:max => ((T₂.parameterFunctor (D₂.character (μ₂ z)) hP).obj Z₂)

include K in
/-- The two parabolics may have different Levi presentations. In
particular this applies to nonsplit Levi factors and to changes of
order preceded by induction in stages. -/
theorem genericOrder_of_ordinary_parameters (ν : E)
    (hs₁ : T₁.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi₁ : ∀ X : T₁.parabolicData.parabolic, X.val ∈ P.inclusion.range →
      X ∈ T₁.parabolicData.parabolicPair.inclusion.range)
    (hs₂ : T₂.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi₂ : ∀ X : T₂.parabolicData.parabolic, X.val ∈ P.inclusion.range →
      X ∈ T₂.parabolicData.parabolicPair.inclusion.range)
    (ha₁ : ∀ z, ∃ w, ∀ t : ℂ, μ₁ (ν + t • z) = μ₁ ν + t • w)
    (ha₂ : ∀ z, ∃ w, ∀ t : ℂ, μ₂ (ν + t • z) = μ₂ ν + t • w)
    (he : Generic (fun z ↦ Nonempty ((I₁ z) ≅ (I₂ z)))) :
    GenericOrder (I₁ ν) (I₂ ν) := by
  refine GenericOrder.of_generic_isomorphism (fun z ↦ I₁ z) (fun z ↦ I₂ z) ν ?_ ?_ he
  · intro z
    obtain ⟨w,hw⟩ := ha₁ z
    simp only [hw]
    exact ordinary_induction_motion K T₁ hP Z₁ D₁ (μ₁ ν) w hs₁ hi₁
  · intro z
    obtain ⟨w,hw⟩ := ha₂ z
    simp only [hw]
    exact ordinary_induction_motion K T₂ hP Z₂ D₂ (μ₂ ν) w hs₂ hi₂

end ClassicalFPP.SectionThree
