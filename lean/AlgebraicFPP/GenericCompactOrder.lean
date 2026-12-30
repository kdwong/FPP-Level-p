import SharedGK.Modules.Basic
import AlgebraicFPP.SortingMultiplicity
import AlgebraicFPP.AffineTransport
import ClassicalFPP.PairKernels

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

open ClassicalFPP.Representations

variable {S T : ClassicalFPP.Representations.{0} P}

/-- The two orders are specialized from affine lines which are
isomorphic on an infinite set. The intersection of their regular sets
need not contain the parameter at which S and T are compared. -/
def GenericOrder (S T : ClassicalFPP.Representations.{0} P) : Prop :=
  ∃ M N : ℂ → ClassicalFPP.Representations.{0} P, S.HasAffineMotion M ∧
    T.HasAffineMotion N ∧ Set.Infinite {t | Nonempty (M t ≅ N t)}

theorem GenericOrder.of_iso (e : S ≅ T) : GenericOrder S T := by
  have hm (X : ClassicalFPP.Representations.{0} P) : X.HasAffineMotion (fun _ ↦ X) :=
    ⟨fun _ ↦ LinearEquiv.refl _ _,fun _ ↦ 0,fun _ ↦ by simp,fun t Y v ↦ by
      change X.action Y v + t • (0 : X.V) = X.action Y v
      rw [smul_zero,add_zero]⟩
  exact ⟨_,_,hm S,hm T,Set.infinite_univ.mono (fun _ _ ↦ ⟨e⟩)⟩

/-- The compact multiplicity is calculated at any common regular
point. This does not use a comparison map at the special parameter. -/
theorem GenericOrder.compact_multiplicity (μ : CompactType A₀) (h : GenericOrder S T) :
    Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep T.coaction)) =
    Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S.coaction)) := by
  obtain ⟨M,N,⟨F,_,hF,_⟩,⟨G,_,hG,_⟩,hr⟩ := h
  obtain ⟨t,ht⟩ := hr.nonempty
  obtain ⟨e⟩ := ht
  let b : (M t).V ≃ₗ[ℂ] (N t).V := LinearEquiv.ofBijective (linearMap e.hom)
    ⟨injective_of_mono e.hom, surjective_of_epi e.hom⟩
  exact (moving_compact_multiplicity K T (N t) μ (G t) (hG t).symm).symm.trans
    ((moving_compact_multiplicity K (M t) (N t) μ b (morphism_intertwines e.hom).2).trans
      (moving_compact_multiplicity K S (M t) μ (F t) (hF t).symm))

end ClassicalFPP.SectionThree
