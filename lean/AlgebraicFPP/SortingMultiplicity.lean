import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationNormalizedForms
import ClassicalFPP.LanglandsImageMultiplicity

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

/-- A change of compact picture preserves every compact multiplicity. -/
theorem moving_compact_multiplicity
    (S₀ S : ClassicalFPP.Representations.{0} P) (μ : CompactType A₀)
    (F : S₀.V ≃ₗ[ℂ] S.V)
    (hF : S.coact.comp F.toLinearMap = (F.toLinearMap.rTensor A).comp S₀.coact) :
    Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S.coaction)) =
      Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S₀.coaction)) := by
  let e : Representation.Equiv (krep S₀.coaction) (krep S.coaction) :=
    Representation.Equiv.mk F fun k ↦ LinearMap.ext fun v ↦
      (atPoint_natural (K.complexPoints k).ofConv F.toLinearMap hF.symm v).symm
  exact (multiplicityPostEquiv (krep μ.action) e).finrank_eq.symm

end ClassicalFPP.SectionThree
