import SharedGK.Modules.Basic
import AlgebraicFPP.CompactTypeIndex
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

variable (J : HC.{0} R.pair)
  (H : (inCoordinates (P := P) R J).InvariantHermitianForm γ)

/-- Invariance for the compact real points. -/
theorem compact_invariant_on_constituent
    (hr : γ.coordinate = CoordinateConjugation.complexification A₀) :
    ∀ k x y, H.toForm ((krep (inCoordinates R J).coaction) k x)
      ((krep (inCoordinates R J).coaction) k y) = H.toForm x y := by
  intro k x y
  have he : γ.coordinate.point (K.complexPoints k) = K.complexPoints k := by
    rw [hr]
    exact complexificationConjugation_fixed_realPoint (K.point k).ofConv
  have h := H.compactInvariant (K.complexPoints k) x y
  rw [he] at h
  exact h

/-- The adjoint identity on the enveloping algebra, for the real form
of the inducing Lie algebra. -/
theorem adjoint_on_constituent
    (hconj : ∀ Y : g₀, γ.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y) :
    ∀ D x y, H.toForm (lift ℂ J.obj.lieAction D x) y =
      H.toForm x (lift ℂ J.obj.lieAction (complexEnvelopingAdjoint g₀ D) y) := by
  apply sesquilinear_envelopingAdjoint_of_real_invariance
  intro X x y
  change H.toForm ((inCoordinates R J).action ((1 : ℂ) ⊗ₜ[ℝ] X) x) y +
    H.toForm x ((inCoordinates R J).action ((1 : ℂ) ⊗ₜ[ℝ] X) y) = 0
  rw [H.lieInvariant,hconj,map_neg,neg_add_cancel]

end ClassicalFPP.SectionThree
