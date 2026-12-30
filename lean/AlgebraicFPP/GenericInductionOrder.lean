import SharedGK.Modules.Basic
import AlgebraicFPP.GenericCompactOrder
import AlgebraicFPP.RegularExchange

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

variable {S T : ClassicalFPP.Representations.{0} P}

/-- The normalized Knapp–Stein composition rule supplies a change
of order without choosing any exchange operator at the wall. -/
theorem GenericOrder.of_standard_operators {ι : Type*}
    {M : ℂ → ι → ClassicalFPP.Representations.{0} P}
    (F : AlgebraicKnappSteinFamily M) (i j : ι)
    (hS : S.HasAffineMotion (fun t ↦ M t i))
    (hT : T.HasAffineMotion (fun t ↦ M t j))
    (h : Set.Infinite {t | F.regular t i j ∧ F.regular t j i}) :
    GenericOrder S T :=
  ⟨_,_,hS,hT,Representations.infinite_iso_of_regular_exchange F i j h⟩

end ClassicalFPP.SectionThree
