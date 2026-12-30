import AlgebraicFPP.CompactCharacterAveraging
import AlgebraicFPP.EnvelopingLineIso

/-! Uniqueness for a compact character without a connectedness hypothesis. -/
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
  {ζ : AlgebraicGroupLieAlgebra ℂ A → ℂ} (hc : CentralModuloCharacter P.inclusion ζ)
  {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ}
  (X Y : Representations.{0} P)
  (hχX : HasInfinitesimalCharacter X.action χ)
  (hχY : HasInfinitesimalCharacter Y.action χ)
variable (hX : X.IsIrreducible) (hY : Y.IsIrreducible)

include hred hc hX hY hχX hχY in
/-- Suppose that the compact commutant reduces to the center modulo
the character ideal. Two simple algebraic pair modules with the same
infinitesimal character containing this compact character are isomorphic.
The compact group may be disconnected. -/
theorem iso_of_compact_character {T : Type} [AddCommGroup T] [Module ℂ T]
    [FiniteDimensional ℂ T] (c : TauCeti.Comodule ℂ A T) (hT : Module.finrank ℂ T = 1)
    (f : letI := c; letI := X.coaction; TauCeti.Comodule.Hom ℂ A T X.V)
    (k : letI := c; letI := Y.coaction; TauCeti.Comodule.Hom ℂ A T Y.V)
    (t : T) (hf : f t ≠ 0) (hk : k t ≠ 0)
    (hf' : ∀ D, X.action (P.inclusion D) (f t) = ζ D • f t)
    (hk' : ∀ D, Y.action (P.inclusion D) (k t) = ζ D • k t) :
    Nonempty (X ≅ Y) := by
  letI := c
  letI := X.coaction
  letI := Y.coaction
  have ht : t ≠ 0 := by intro e; subst t; exact hf f.toLinearMap.map_zero
  have hxy (p : A →ₐ[ℂ] ℂ) : ∃ z : ℂ,
      atPoint p X.coaction (f t) = z • f t ∧ atPoint p Y.coaction (k t) = z • k t := by
    obtain ⟨z,hz⟩ := (finrank_eq_one_iff_of_nonzero' t ht).mp hT (atPoint p c t)
    refine ⟨z,?_,?_⟩
    · exact (atPoint_natural p f.toLinearMap f.map_coact t).trans
        ((congrArg f.toLinearMap hz.symm).trans (map_smul f.toLinearMap z t))
    exact (atPoint_natural p k.toLinearMap k.map_coact t).trans
      ((congrArg k.toLinearMap hz.symm).trans (map_smul k.toLinearMap z t))
  apply lineOrbit_iso X (f t) Y (k t) hxy hX hf hY hk
  apply le_antisymm
  · apply lineOrbit_ker_le Y (k t) X (f t) (fun p ↦ (hxy p).imp fun _ e ↦ ⟨e.2,e.1⟩) hY
    exact no_line_separator hred hc Y X hχY hχX c hT k f t hk hf hk' hf'
  apply lineOrbit_ker_le X (f t) Y (k t) hxy hX
  exact no_line_separator hred hc X Y hχX hχY c hT f k t hf hk hf' hk'

end ClassicalFPP.ABPTV
