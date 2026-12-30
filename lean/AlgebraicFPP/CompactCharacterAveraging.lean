import AlgebraicFPP.CompactCharacterIdeal
import AlgebraicFPP.FixedEnvelopingCommutation
import AlgebraicFPP.EnvelopingLineOrbit

/-! A common infinitesimal character rules out a separating operator on the compact line. -/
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

include hred hc hχX hχY in
theorem no_line_separator {T : Type} [AddCommGroup T] [Module ℂ T]
    [FiniteDimensional ℂ T] (c : TauCeti.Comodule ℂ A T) (hT : Module.finrank ℂ T = 1)
    (f : letI := c; letI := X.coaction; TauCeti.Comodule.Hom ℂ A T X.V)
    (k : letI := c; letI := Y.coaction; TauCeti.Comodule.Hom ℂ A T Y.V)
    (t : T) (hf : f t ≠ 0) (hk : k t ≠ 0)
    (hf' : ∀ D, X.action (P.inclusion D) (f t) = ζ D • f t)
    (hk' : ∀ D, Y.action (P.inclusion D) (k t) = ζ D • k t) :
    ¬∃ a, lineOrbit X (f t) a = f t ∧ lineOrbit Y (k t) a = 0 := by
  letI := c
  letI := X.coaction
  letI := Y.coaction
  rintro ⟨a,ha,hb⟩
  change L₀ X.action a (f.toLinearMap t) = f.toLinearMap t at ha
  change L₀ Y.action a (k.toLinearMap t) = 0 at hb
  have ht : t ≠ 0 := by intro e; subst t; exact hf f.toLinearMap.map_zero
  have h₁ (w : T) : L₀ X.action a (f w) = f w := by
    obtain ⟨z,rfl⟩ := (finrank_eq_one_iff_of_nonzero' t ht).mp hT w
    change L₀ X.action a (f.toLinearMap (z • t)) = f.toLinearMap (z • t)
    rw [map_smul,map_smul,ha]
  have h₂ (w : T) : L₀ Y.action a (k w) = (0 : TauCeti.Comodule.Hom ℂ A T Y.V) w := by
    obtain ⟨z,rfl⟩ := (finrank_eq_one_iff_of_nonzero' t ht).mp hT w
    change L₀ Y.action a (k.toLinearMap (z • t)) = 0
    rw [map_smul,map_smul,hb,smul_zero]
  obtain ⟨E⟩ := nonempty_finiteCoalgebraDecomposition R.separates hred
  letI := E.decidable
  letI := (cU)
  have H₁ := X.average_envelopingOnCompactHom c R.preservesBracket E R.separates f f a h₁
  have H₂ := Y.average_envelopingOnCompactHom c R.preservesBracket E R.separates k 0 a h₂
  let b := CompactHecke.averageAtTrivial E.summand E.internal E.trivial a
  obtain ⟨z,hz⟩ := hc b (fixed_enveloping_commutes (P := P) b H₁.1)
  have e₁ := scalar_of_compact_congruence P.inclusion ζ X.action (f t) hf' hχX hz
  have e₂ := scalar_of_compact_congruence P.inclusion ζ Y.action (k t) hk' hχY hz
  have he : χ z = 0 := (smul_eq_zero.mp (e₂.symm.trans (show L₀ Y.action b (k t) = 0
    from H₂.2 t))).resolve_right hk
  exact hf ((H₁.2 t).symm.trans (e₁.trans (by rw [he,zero_smul])))

end ClassicalFPP.ABPTV
