import ClassicalFPP.CompactLeviTangentDimension
import ClassicalFPP.OppositeInducedGrading
import ClassicalFPP.ParabolicInductionComparison
import ClassicalFPP.ParabolicLeviTensorPolynomial
import Mathlib.LinearAlgebra.Charpoly.Basic

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- The images of all intertwiners from a fixed finite-dimensional grading module
lie in a common bounded part of the enveloping filtration. -/
theorem exists_oppositeInducedFiltration_of_gradingIntertwiner
    {V T : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
    [FiniteDimensional ℂ T] (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) (s : ℂ)
    (hs : ∀ v, σ Q.gradingInLevi v = s • v) (A : Module.End ℂ T) :
    let d := σ.comp Q.oppositeLeviProjection
    let M := compactLieInducedModule Q.oppositeParabolic d
    ∃ n : ℕ, ∀ (F : T →ₗ[ℂ] M),
      (∀ t, F (A t) = ι (Q.grading : 𝔤) • F t) →
      ∀ t, F t ∈ compactLieInducedFiltration Q.oppositeParabolic d n := by
  classical
  dsimp only
  obtain ⟨I, deg, E, _, _, _, hdiag, _, hfinite, hfiltration⟩ :=
    Q.exists_oppositeInducedGradingCoordinates_locallyFinite σ s hs
  let p := A.charpoly
  obtain ⟨b, hb⟩ := ((p.rootSet_finite ℂ).image Complex.re).bddAbove
  let C := (hfinite (b - s.re)).toFinset
  refine ⟨C.sup Finsupp.degree, ?_⟩
  intro F hF t
  apply (hfiltration _ (F t)).mpr
  intro α hα
  let L := (Finsupp.lapply α).comp (E.toLinearMap.comp F)
  let z := s + deg α
  let A' : Module.End ℂ V := algebraMap ℂ (Module.End ℂ V) z
  have hL (x : T) : L (A x) = A' (L x) := by
    change E (F (A x)) α = z • E (F x) α
    rw [hF, hdiag]
  have e := endomorphism_aeval_intertwines L A A' hL p t
  rw [LinearMap.aeval_self_charpoly A, LinearMap.zero_apply, map_zero,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at e
  change 0 = p.eval z • E (F t) α at e
  have hz : p.eval z = 0 := by
    exact (smul_eq_zero.mp e.symm).resolve_right (Finsupp.mem_support_iff.mp hα)
  have hz' : z ∈ p.rootSet ℂ :=
    (LinearMap.charpoly_monic A).mem_rootSet.mpr (by simpa only [Polynomial.aeval_def,
      Algebra.algebraMap_self, Polynomial.eval₂_id] using hz)
  have hrs : z.re ≤ b := hb ⟨z, hz', rfl⟩
  have hc : α ∈ C := (hfinite (b - s.re)).mem_toFinset.mpr (by
    change (deg α).re ≤ b - s.re
    change (s + deg α).re ≤ b at hrs
    rw [Complex.add_re] at hrs
    linarith)
  exact Finset.le_sup hc

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- For an algebraic compact Levi type, the same filtration bound applies to
every rational morphism into opposite induction. -/
theorem exists_oppositeInducedFiltration_of_compactMaps
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (Z : Representations.{u} Q.leviPair) (s : ℂ)
    (hs : ∀ v, Z.action Q.gradingInLevi v = s • v)
    {T : Type u} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ B T) :
    let X := Q.oppositeInducedPair Z
    ∃ n : ℕ, ∀ (F : T →ₗ[ℂ] X.V), (F.rTensor B).comp c.coact = X.coact.comp F →
      ∀ t, F t ∈ compactLieInducedFiltration Q.oppositeParabolic
        (Z.action.comp Q.oppositeLeviProjection) n := by
  intro X
  let _ := c
  let _ := X.coaction
  obtain ⟨D, hD⟩ := Q.exists_compactLeviTangent_grading hC
  let a := tangentFunctional B D
  let A : Module.End ℂ T := TauCeti.Comodule.coactComponent a
  obtain ⟨n, hn⟩ := Q.exists_oppositeInducedFiltration_of_gradingIntertwiner Z.action s hs A
  refine ⟨n, fun F hF ↦ hn F (fun t ↦ ?_)⟩
  let f : TauCeti.Comodule.Hom ℂ B T X.V := ⟨F, hF⟩
  have e := differential_natural D f t
  have e' := LinearMap.congr_fun (X.differential D) (F t)
  rw [hD] at e'
  exact e.symm.trans e'.symm

end ClassicalFPP.ProperThetaStableParabolic
