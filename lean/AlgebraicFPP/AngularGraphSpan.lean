import SharedGK.Modules.Basic
import AlgebraicFPP.AngularOperatorReciprocity

/-! Generators of the graph of the normalized parabolic action. -/

noncomputable section
open CategoryTheory Module
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option maxRecDepth 3900
set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open Angular

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (χ : PairCharacter N.parabolicData.parabolicPair)
    (Z : Representations.{0} L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "Fibre" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "q" => N.parabolicData.parabolic
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "u" => N.parabolicData.compact.coordinate.toAlgHom
local notation "S" => (N.parameterFunctor χ hP).obj Z
local notation "ev" => N.parameterEvaluation hP χ Z


/-- A family of pairs in a graph spans the graph if its first
coordinates span the domain. -/
theorem span_action_graph {U V W : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (i : U →ₗ[ℂ] V) (b : U →ₗ[ℂ] W) (hi : Function.Injective i)
    (C : Set (V × W)) (hc : C ⊆ Set.range (fun x ↦ (i x,b x)))
    (hs : ∀ x, i x ∈ Submodule.span ℂ (Prod.fst '' C)) :
    Submodule.span ℂ (Set.range fun x ↦ (i x,b x)) = Submodule.span ℂ C := by
  have h₁ : Submodule.span ℂ C ≤ LinearMap.range (i.prod b) :=
    Submodule.span_le.mpr hc
  apply le_antisymm _ (Submodule.span_mono hc)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  let p := LinearMap.fst ℂ V W
  have hh : i x ∈ (Submodule.span ℂ C).map p := by
    rw [Submodule.map_span]
    exact hs x
  obtain ⟨z,hz,he⟩ := hh
  obtain ⟨v,rfl⟩ := h₁ hz
  have hu : v = x := hi he
  subst v
  exact hz

theorem span_operatorGraph (C : Set (g × End ℂ Z.V)) (hc : C ⊆ N.operatorGraph χ Z)
    (hs : ∀ X : q, X.val ∈ Submodule.span ℂ (Prod.fst '' C)) :
    Submodule.span ℂ (N.operatorGraph χ Z) = Submodule.span ℂ C :=
  span_action_graph (q).incl.toLinearMap (Fibre).action.toLinearMap
    (fun _ _ h ↦ Subtype.ext h) C hc hs

theorem mem_operatorGraph_iff (Y : g) (b : End ℂ Z.V) :
    (Y,b) ∈ N.operatorGraph χ Z ↔ ∃ hy : Y ∈ (q),
      Z.action (N.parabolicData.projection ⟨Y,hy⟩) +
        (N.halfDensity.differential ⟨Y,hy⟩ + χ.differential ⟨Y,hy⟩) •
          (LinearMap.id : End ℂ Z.V) = b := by
  constructor
  · rintro ⟨Y,hY⟩
    cases hY
    exact ⟨Y.property,LinearMap.ext (fun v ↦ (N.parameterFibre_action χ Z Y v).symm)⟩
  · rintro ⟨hy,rfl⟩
    exact N.mem_operatorGraph χ Z ⟨Y,hy⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
