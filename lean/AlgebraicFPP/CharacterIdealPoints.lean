import AlgebraicFPP.PairEquations
import AlgebraicFPP.CompactCharacterStability
import ClassicalFPP.EnvelopingPBWPair

/-! Stability of the left ideal of a character under the full compact group. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open UniversalEnvelopingAlgebra RationalComodule
open scoped TensorProduct
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z" => Subalgebra.center ℂ (U)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "L₀" => UniversalEnvelopingAlgebra.lift ℂ
local notation "cU" => EnvelopingCoaction.comodule P.adjoint R.preservesBracket
variable (ζ : AlgebraicGroupLieAlgebra ℂ A → ℂ)
  (hζ : ∀ (k : WithConv (A →ₐ[ℂ] ℂ)) D, ζ (conjugateTangent k D) = ζ D)
local notation "I₀" => compactCharacterIdeal P.inclusion ζ
local notation "J₀" => Submodule.restrictScalars ℂ (I₀)
open TauCeti.UniversalEnvelopingAlgebra
local notation "F₋" n:arg => pbwFiltrationPrevious ℂ g n

open private ClassicalFPP.Representations.envelopingPointHom from ClassicalFPP.EnvelopingPBWPair
open private ClassicalFPP.Representations.envelopingPointHom_apply from ClassicalFPP.EnvelopingPBWPair
open private ClassicalFPP.Representations.envelopingPointHom_ι from ClassicalFPP.EnvelopingPBWPair

include hζ in
theorem characterIdeal_atPoint (p : A →ₐ[ℂ] ℂ) (a : U) (ha : a ∈ I₀) :
    atPoint p (cU) a ∈ I₀ := by
  rw [← ClassicalFPP.Representations.envelopingPointHom_apply]
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨D,rfl⟩ := hb
    have h := R.equivariance (WithConv.toConv p) D
    change atPoint p P.adjoint (P.inclusion D) = _ at h
    rw [map_sub,ClassicalFPP.Representations.envelopingPointHom_ι,h,AlgHom.commutes,
      ← hζ (WithConv.toConv p) D]
    exact compact_generator_mem _ _ _
  | zero => rw [map_zero]; exact (I₀).zero_mem
  | add u v _ _ hu hv => rw [map_add]; exact (I₀).add_mem hu hv
  | smul u v _ hv =>
    rw [smul_eq_mul,map_mul]
    exact (I₀).smul_mem _ hv

theorem pbw_previous_atPoint (n : ℕ) (p : A →ₐ[ℂ] ℂ) (a : U) (ha : a ∈ F₋ n) :
    atPoint p (cU) a ∈ F₋ n := by
  cases n with
  | zero =>
    rw [pbwFiltrationPrevious_zero,Submodule.mem_bot] at ha ⊢
    rw [ha,map_zero]
  | succ n =>
    letI := (cU)
    let W := Representations.envelopingPBWSubcomodule P R.preservesBracket R.separates n
    exact W.rid_lTensor_coact_mem p.toLinearMap ha

end ClassicalFPP.ABPTV
