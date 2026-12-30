import ClassicalFPP.SectionFourParabolicProductCartanProjection
import ClassicalFPP.CentralShiftPolynomial

/-! Full infinitesimal characters on an actual positive direct factor. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
universe a g
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  {L S : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing S] [LieAlgebra ℂ S]
  (C : PositiveCartan L) (e : (L × S) ≃ₗ⁅ℂ⁆ Q.l)
  (i : C.h →ₗ⁅ℂ⁆ Q.C.h)
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "f" => e.toLieHom.comp (LieHom.inl ℂ L S)

/-- A genuine direct factor, with its actual Cartan inclusion and positive
roots, inherits the restriction of the normalized full Levi parameter. -/
theorem positiveFactor_hasInfinitesimalCharacter
    (hi : (LieSubalgebra.inclusion Q.cartan_le_levi).comp i = (f).comp C.h.incl)
    (hN : ∀ x : positiveRootSubalgebra C.h C.positiveElement,
      (f) x.val ∈ Q.leviPositiveRootSubalgebra)
    (hρ : ∀ H, Q.rhoL (i H) = C.rho H)
    (Z : Representations Q.leviPair) (ψ : Module.Dual ℂ Q.C.h)
    (hZ : Q.HasLeviInfinitesimalCharacter Z ψ) :
    HasInfinitesimalCharacter (Z.action.comp (f))
      (C.centralCharacter (ψ.comp i.toLinearMap)) := by
  obtain ⟨π, hπ, hχ⟩ := hZ
  let F := parabolicProductFirstCenter Q e
  have hp₀ := (existsUnique_opposite_harishChandra_projection_positive
    C.h C.positiveElement C.regular).exists.choose_spec
  have hn : π.comp F = (Umap i).comp C.oppositeProjection :=
    leviCartanProjection_factor_natural Q C.h (positiveRootSubalgebra C.h C.positiveElement)
      (f) i hi hN F (parabolicProductFirstCenter_coe Q e) C.oppositeProjection hp₀ π hπ
  have hev : (cartanEnvelopingEvaluation (ψ + Q.rhoL)).comp (Umap i) =
      cartanEnvelopingEvaluation (ψ.comp i.toLinearMap + C.rho) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro H
    change cartanEnvelopingEvaluation (ψ + Q.rhoL) (Umap i (ι ℂ H)) =
      cartanEnvelopingEvaluation (ψ.comp i.toLinearMap + C.rho) (ι ℂ H)
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, cartanEnvelopingEvaluation_ι,
      cartanEnvelopingEvaluation_ι]
    change ψ (i H) + Q.rhoL (i H) = ψ (i H) + C.rho H
    rw [hρ]
  have hc : ((cartanEnvelopingEvaluation (ψ + Q.rhoL)).comp π).comp F =
      C.centralCharacter (ψ.comp i.toLinearMap) := by
    rw [AlgHom.comp_assoc, hn, ← AlgHom.comp_assoc, hev]
    rfl
  have hl : lift ℂ (Z.action.comp (f)) = (lift ℂ Z.action).comp (Umap (f)) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, lift_ι_apply]
  intro z v
  have he := hχ (F z) v
  rw [parabolicProductFirstCenter_coe] at he
  change lift ℂ (Z.action.comp (f)) z.val v =
    C.centralCharacter (ψ.comp i.toLinearMap) z • v
  rw [hl, AlgHom.comp_apply]
  have hc' := DFunLike.congr_fun hc z
  exact he.trans (congrArg (fun t : ℂ ↦ t • v) hc')

end ClassicalFPP.SectionFour
