import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationMultiplicity
import ClassicalFPP.SelectedDetectingDimension
import ClassicalFPP.SectionThreeAlgebraicStandardQuotientSigns

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0,le_refl (0 : ℝ)⟩ : Ray)
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    {γ : PairConjugation P} (K : CompactRealization A₀)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

/-- In a change of order, equality of dimensions on one isotypic
component suffices. The standard image is identified in the ordered
module alone. -/
theorem multiplicity_range_in_order (J J' : HC.{0} R.pair) (τ : CompactType A₀)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ K.K V} {σ : Representation ℂ K.K W}
    [IsSemisimpleRepresentation ρ]
    (op : ρ.IntertwiningMap σ)
    (himage : op.range.toRepresentation.Equiv (krep (inCoordinates R J').coaction))
    (hsort : Module.finrank ℂ (τ.isotypic (inCoordinates R J).coaction) =
      Module.finrank ℂ (τ.isotypic (inCoordinates R J').coaction)) :
    Nonempty (IntertwiningMap (krep τ.action) (krep (inCoordinates R J).coaction) ≃ₗ[ℂ]
      (IntertwiningMap.llcomp (krep τ.action) ρ σ op).range) := by
  let θ := krep τ.action
  let η := krep (inCoordinates R J).coaction
  let η' := krep (inCoordinates R J').coaction
  have hε : SeparatingPointFamily fun k ↦ (K.complexPoints k).ofConv := K.separating
  letI : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  letI : IsIrreducible θ := restriction_irreducible K.complexPoints hε τ.action τ.simple
  letI : FiniteDimensional ℂ (IntertwiningMap θ η) := selected_multiplicity_finite K J τ
  letI : FiniteDimensional ℂ (IntertwiningMap θ η') := selected_multiplicity_finite K J' τ
  have h : Module.finrank ℂ (isotypic θ η) = Module.finrank ℂ (isotypic θ η') := by
    rw [compactType_isotypic_eq_point_isotypic K.complexPoints hε τ (inCoordinates R J).coaction,
      compactType_isotypic_eq_point_isotypic K.complexPoints hε τ (inCoordinates R J').coaction] at hsort
    exact hsort
  rw [← (isotypicEvaluationEquiv θ η).finrank_eq, ← (isotypicEvaluationEquiv θ η').finrank_eq,
    Module.finrank_tensorProduct, Module.finrank_tensorProduct] at h
  have hm := Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := ℂ) (M := Fin τ.dim → ℂ)) h
  let e : (IntertwiningMap θ η) ≃ₗ[ℂ] (IntertwiningMap θ η') := LinearEquiv.ofFinrankEq _ _ hm
  exact ⟨e.trans (selectedImageMultiplicityEquiv θ op himage)⟩

end ClassicalFPP.SectionThree
