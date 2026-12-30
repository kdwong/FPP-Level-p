import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationSortedImage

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

/-- The multiplicity of a rational compact type is unchanged on passing
from the algebraic compact group to its compact real points. -/
theorem multiplicity_at_compact_points (J : HC.{0} R.pair) (τ : CompactType A₀) :
    Nonempty (IntertwiningMap (R.action τ.action) J.obj.compactAction ≃ₗ[ℂ]
      IntertwiningMap (krep τ.action) (krep (inCoordinates R J).coaction)) := by
  have hs : SeparatingPointFamily fun k ↦ (R.pointsEquiv.toMonoidHom k).ofConv := by
    intro x y h
    apply R.separates x y
    intro p
    obtain ⟨k,rfl⟩ := R.point_surjective p
    exact h k
  rw [← inCoordinates_compact R J, R.action_eq_points, R.action_eq_points]
  exact ⟨(restrictionHomEquiv R.pointsEquiv.toMonoidHom hs τ.action
    (inCoordinates R J).coaction).symm.trans (restrictionHomEquiv K.complexPoints
      K.separating τ.action (inCoordinates R J).coaction)⟩

/-- Equation (5). The internal factor B can have a kernel. Injectivity of
the complementary factor is needed only on its image. -/
theorem rank_of_sorted_operator (J : HC.{0} R.pair) (τ : CompactType A₀)
    {M N V W W' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W']
    (Aₛ : V →ₗ[ℂ] W) (B : M →ₗ[ℂ] N) (C : N →ₗ[ℂ] W')
    (R₁ : V ≃ₗ[ℂ] M) (R₂ : W ≃ₗ[ℂ] W')
    (e : IntertwiningMap (krep τ.action) (krep (inCoordinates R J).coaction) ≃ₗ[ℂ] Aₛ.range)
    (hA : R₂.toLinearMap.comp Aₛ = C.comp (B.comp R₁.toLinearMap))
    (hC : Set.InjOn C B.range) :
    Module.finrank ℂ (IntertwiningMap (R.action τ.action) J.obj.compactAction) =
      Module.finrank ℂ Aₛ.range ∧
    Module.finrank ℂ Aₛ.range = Module.finrank ℂ (C.comp B).range ∧
    Module.finrank ℂ (C.comp B).range = Module.finrank ℂ B.range := by
  obtain ⟨p⟩ := multiplicity_at_compact_points K J τ
  have h₁ := (sortedFactorizationRangeEquiv Aₛ B C R₁ R₂ hA hC).finrank_eq
  have h₂ := (sortedFactorizationRangeEquiv (C.comp B) B C
    (LinearEquiv.refl ℂ M) (LinearEquiv.refl ℂ W') rfl hC).finrank_eq
  exact ⟨(p.trans e).finrank_eq,h₁.symm.trans h₂,h₂.symm⟩

end ClassicalFPP.SectionThree
