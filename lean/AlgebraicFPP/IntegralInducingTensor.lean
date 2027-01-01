import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixInducingAxes
import AlgebraicFPP.IntegralBalancedReflections

/-! The action of the inducing group on the compact tensor coefficient. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra Module SectionFive
set_option quotPrecheck false
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))


namespace IntegralDatum
open WithConv SectionFour.RealPlane
variable {R : IntegralDatum} (hP : P.AdjointDefinedOverReal)
local notation "pts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
local notation "γ" => (CoordinateConjugation.complexification A).pointEquiv
variable (ρ : Representation ℂ (WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) R.LargeSpace)
  (σ : Representation ℂ (WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) R.SmallSpace)
  (D : BalancedPoints R (CoordinateConjugation.complexification A).pointEquiv ρ σ)
  (lift : ∀ k, R.PreservesBlocks (ρ k) (σ k) → ∃ p : B →ₐ[ℂ] ℂ, inducingPoints N (toConv p) = k)
  {plane : Fin R.r → l →ₗ⁅ℂ⁆ planeLie}
  {compact : Fin R.r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {chi : GroupLike ℂ B}
local notation "c₀" => fun p : B →ₐ[ℂ] ℂ ↦ σ (inducingPoints N (toConv p))
local notation "e" => Pi.basisFun ℂ R.Axis

include D lift in
theorem tensor_inducing_axes (hf : 0 < R.f)
    (T : DiscretePlaneTensorRealization Z R.l plane compact chi)
    (C : R.CompactBlocks (c₀) compact chi) :
    Nonempty (InducingAxes (R := R) N Z σ hP) := by
  have ref : R.ReflectionsOn (c₀) := by
    intro t
    obtain ⟨k,z,hk,hz,h⟩ := D.reflection hf t
    obtain ⟨p,hp⟩ := lift _ hk
    exact ⟨p,z,hz,by simpa only [hp] using h⟩
  have a (i : Fin R.r) : ∃ p : B →ₐ[ℂ] ℂ,
      (γ) (inducingPoints N (toConv p)) = (inducingPoints N (toConv p))⁻¹ ∧
      ∀ j, (c₀) p ((e) j) = rotationScalar (R.plusAxis i) (R.minusAxis i) j • (e) j := by
    obtain ⟨k,hk,he,h⟩ := D.plane hf i
    obtain ⟨p,hp⟩ := lift _ he
    exact ⟨p,by rwa [hp],by simpa only [hp] using h⟩
  have r (s : evenAxisSigns (Fin R.f)) : ∃ p : B →ₐ[ℂ] ℂ,
      (γ) (inducingPoints N (toConv p)) = (inducingPoints N (toConv p))⁻¹ ∧
      ∀ j, (c₀) p ((e) j) = signScalar s j • (e) j := by
    obtain ⟨k,hk,he,h⟩ := D.line s
    obtain ⟨p,hp⟩ := lift _ he
    exact ⟨p,by rwa [hp],by simpa only [hp] using h⟩
  choose v hv hv' using a
  choose u hu hu' using r
  exact ⟨⟨tensorFibre T C ref v u hv' hu',hv',hu',hv,hu⟩⟩

#print axioms tensor_inducing_axes
end IntegralDatum
end ClassicalFPP.SectionSix
