import AlgebraicFPP.AngularOperatorReciprocity
import AlgebraicFPP.AngularPullGraph
import AlgebraicFPP.GenericOrdinaryParameters

/-! Change of order for ordinary induction with a common Levi action. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

namespace ClassicalFPP.SectionThree
open ABPTV OrdinaryInduction OrdinaryInduction.Angular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1260000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g)} [P.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]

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

local notation "u₁" => T₁.parabolicData.compact.coordinate.toAlgHom
local notation "u₂" => T₂.parabolicData.compact.coordinate.toAlgHom
local notation "G₁" z:max => T₁.operatorGraph (D₁.character (μ₁ z)) Z₁
local notation "G₂" z:max => T₂.operatorGraph (D₂.character (μ₂ z)) Z₂

variable (e : Z₁.V ≃ₗ[ℂ] Z₂.V)
    (hb₁ : AlgebraicPointsSeparate B₁) (hb₂ : AlgebraicPointsSeparate B₂)
    (hr : SameImage T₁.parabolicData.compact.coordinate.toAlgHom T₂.parabolicData.compact.coordinate.toAlgHom) (he : Identifies T₁.parabolicData.compact.coordinate.toAlgHom Z₁.coaction T₂.parabolicData.compact.coordinate.toAlgHom Z₂.coaction e)

include hb₁ hb₂ hr he in
/-- A sequence of rank one comparisons supplies generic isomorphisms
of the normalized ordinary inductions with those differential graphs. -/
theorem generic_iso_of_action_graphs
    (hc : GenericChanges P (u₁) Z₁.coaction (fun z ↦ G₁ z)
      (fun z ↦ pullGraph e (G₂ z))) :
    Generic (fun z ↦ Nonempty ((I₁ z) ≅ (I₂ z))) := by
  refine Generic.mono hc ?_
  intro z hz
  exact graph_iso_of_change (P := P) (u₁) Z₁.coaction (u₂) Z₂.coaction e hr he
    (S := G₁ z) (T := G₂ z) (X := I₁ z) (Y := I₂ z)
    (f := T₁.parameterEvaluation hP (D₁.character (μ₁ z)) Z₁)
    (f' := T₂.parameterEvaluation hP (D₂.character (μ₂ z)) Z₂)
    (T₁.represents_graph (D₁.character (μ₁ z)) Z₁ hP (D₁.compact_trivial _) hb₁)
    (T₂.represents_graph (D₂.character (μ₂ z)) Z₂ hP (D₂.compact_trivial _) hb₂) hz

include K hb₁ hb₂ hr he in
/-- The residual coefficient can be arbitrary. The action graphs
may be joined by several changes of the generating root planes.
No regularity of the specialization is required. -/
theorem genericOrder_of_action_graphs (ν : E)
    (hs₁ : T₁.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi₁ : ∀ X : T₁.parabolicData.parabolic, X.val ∈ P.inclusion.range →
      X ∈ T₁.parabolicData.parabolicPair.inclusion.range)
    (hs₂ : T₂.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi₂ : ∀ X : T₂.parabolicData.parabolic, X.val ∈ P.inclusion.range →
      X ∈ T₂.parabolicData.parabolicPair.inclusion.range)
    (ha₁ : ∀ z, ∃ w, ∀ t : ℂ, μ₁ (ν + t • z) = μ₁ ν + t • w)
    (ha₂ : ∀ z, ∃ w, ∀ t : ℂ, μ₂ (ν + t • z) = μ₂ ν + t • w)
    (hc : GenericChanges P (u₁) Z₁.coaction (fun z ↦ G₁ z)
      (fun z ↦ pullGraph e (G₂ z))) :
    GenericOrder (I₁ ν) (I₂ ν) :=
  genericOrder_of_ordinary_parameters K hP T₁ T₂ Z₁ Z₂ D₁ D₂ μ₁ μ₂ ν hs₁ hi₁ hs₂ hi₂ ha₁ ha₂
    (generic_iso_of_action_graphs hP T₁ T₂ Z₁ Z₂ D₁ D₂ μ₁ μ₂ e hb₁ hb₂ hr he hc)

end ClassicalFPP.SectionThree
