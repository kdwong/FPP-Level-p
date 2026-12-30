import AlgebraicFPP.CompactCharacterIdeal
import AlgebraicFPP.FixedEnvelopingCommutation
import SharedGK.Modules.Structure
import ClassicalFPP.InvariantEnvelopingMultiplicity

/-! Uniqueness of a simple module with a prescribed infinitesimal character containing a specified compact character. -/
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
variable [FiniteDimensional ℂ g] (hred : IsLinearlyReductive.{0} A)
  (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
  {ζ : AlgebraicGroupLieAlgebra ℂ A → ℂ} (hc : CentralModuloCharacter P.inclusion ζ)
  {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ}
  (X Y : Representations.{0} P)
  (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
  (hχX : HasInfinitesimalCharacter X.action χ)
  (hχY : HasInfinitesimalCharacter Y.action χ)

include hred hconn hc hX hY hχX hχY in
/-- A single common compact type suffices, provided that its prescribed
vectors have the given compact differential. -/
theorem iso_of_compact_differential {T : Type} [AddCommGroup T] [Module ℂ T]
    [FiniteDimensional ℂ T] (c : TauCeti.Comodule ℂ A T)
    (f : letI := c; letI := X.coaction; TauCeti.Comodule.Hom ℂ A T X.V)
    (k : letI := c; letI := Y.coaction; TauCeti.Comodule.Hom ℂ A T Y.V)
    (t : T) (hf : f t ≠ 0) (hk : k t ≠ 0)
    (hf' : ∀ D, X.action (P.inclusion D) (f t) = ζ D • f t)
    (hk' : ∀ D, Y.action (P.inclusion D) (k t) = ζ D • k t) :
    Nonempty (X ≅ Y) := by
  haveI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  obtain ⟨E⟩ := nonempty_finiteCoalgebraDecomposition R.separates hred
  by_contra h
  obtain ⟨a,ha,h₁,h₂⟩ := X.exists_fixed_enveloping_distinguishing_pair_modules
    c R.preservesBracket E R.separates hconn hX hY h f k
  obtain ⟨z,hz⟩ := hc a (fixed_enveloping_commutes (P := P) a ha)
  have e₁ := scalar_of_compact_congruence P.inclusion ζ X.action (f t) hf' hχX hz
  have e₂ := scalar_of_compact_congruence P.inclusion ζ Y.action (k t) hk' hχY hz
  have he : χ z = 0 := (smul_eq_zero.mp (e₂.symm.trans (h₂ t))).resolve_right hk
  exact hf ((h₁ t).symm.trans (e₁.trans (by rw [he,zero_smul])))

end ClassicalFPP.ABPTV
