import ClassicalFPP.CompactParabolicLinearSplitting
import ClassicalFPP.InvariantMixedExtension
import ClassicalFPP.RelativePairCochainDescent

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))

local notation "N" => P.k.comap Q.u.incl
local notation "L" => Q.q.comap P.k.incl
local notation "H" => Q.compactLeviTangent hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
local notation "hbr" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hadj" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "C" => relativePairCochains H MPair HPair hbr hadj hB hinc hder Y
local notation "F" => relativePairCochainFiltration H MPair HPair hbr hadj hB hinc hder Y (L)

private abbrev compactExtensionQuotient := P.k ⧸ (Q.q.comap P.k.incl).toSubmodule
local notation "T" => compactExtensionQuotient Q
local instance compactExtensionExteriorFinite (r : ℕ) : FiniteDimensional ℂ (⋀[ℂ]^r T) :=
  Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower r)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every invariant mixed cochain extends to an actual compact relative cochain
in the prescribed transverse filtration term. -/
theorem exists_compactRelativeCochain_mixed_extension
    (integral : WithConv (B →ₗ[ℂ] ℂ)) (hIntegral : CompactHecke.IsLeftIntegral integral)
    (h₁ : integral (1 : B) = 1) (s : T →ₗ[ℂ] P.k) (hs : ∀ y, (L).toSubmodule.mkQ (s y) = y)
    (a r : ℕ) (g : Cochain N ((⋀[ℂ]^r T) →ₗ[ℂ] Y.V) a)
    (hg : (cochainComodule (Q.compactRadicalComodule hC hB)
      (homComodule (exteriorPowerComodule (Q.compactParabolicQuotientComodule hC hB) r)
        Y.coaction hB) hB a).coact g = g ⊗ₜ[ℂ] (1 : B)) :
    ∃ f : C (a + r), f ∈ F (a + r) r ∧
      mixedCochainRestriction Q.compactRadicalCompactIncl.toLinearMap s a r f.val = g := by
  let dK := (Q.compactLieAtLeviGroup hC).adjoint
  let dL := Q.compactIntersectionComodule hC hB Q.q Q.parabolicPair.adjoint Q.parabolic_adjoint
  have hHS : ∀ (p : B →ₐ[ℂ] ℂ) x, x ∈ (H).toSubmodule → atPoint p dK x ∈ (H).toSubmodule :=
    atPoint_subpair_stable H MPair HPair hadj
  have hLS : ∀ (p : B →ₐ[ℂ] ℂ) x, x ∈ (L).toSubmodule → atPoint p dK x ∈ (L).toSubmodule := by
    intro p x hx
    let y : L := ⟨x, hx⟩
    have he : atPoint p dK x = (atPoint p dL y : P.k) :=
      atPoint_natural p (L).incl.toLinearMap
        (Q.compactIntersectionComodule_inclusion hC hB Q.q Q.parabolicPair.adjoint Q.parabolic_adjoint) y
    rw [he]
    exact (atPoint p dL y).property
  obtain ⟨hpi, hps, hpH⟩ := Q.compactRadicalSectionProjection_properties hC s hs
  obtain ⟨f, hhor, hf, hinv, hg'⟩ := exists_invariant_horizontal_mixed_extension
    (L).toSubmodule Q.compactRadicalCompactIncl.toLinearMap s dK
    (Q.compactRadicalComodule hC hB) (Q.compactParabolicQuotientComodule hC hB) Y.coaction hB
    (Q.compactParabolicQuotientComodule_projection hC hB) (Q.compactRadicalComodule_inclusion hC hB)
    (fun x ↦ (Q.compactRadicalInParabolic x).property) hs (H).toSubmodule
    (Q.compactLeviTangent_le_compactParabolic hC) hHS hLS (Q.compactRadicalSectionProjection s hs)
    hpi hps hpH integral hIntegral h₁ a r g hg
  have hrel := mem_relativePairCochains_of_horizontal_invariant H MPair HPair hbr hadj hB hinc hder Y f hhor hinv
  exact ⟨⟨f, hrel⟩, hf, hg'⟩

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The mixed restriction of an actual compact relative filtered cochain is invariant. -/
theorem compactRelativeCochain_mixed_invariant
    (s : T →ₗ[ℂ] P.k) (hs : ∀ y, (L).toSubmodule.mkQ (s y) = y)
    (a r : ℕ) (f : C (a + r)) (hf : f ∈ F (a + r) r) :
    let g := mixedCochainRestriction Q.compactRadicalCompactIncl.toLinearMap s a r f.val
    (cochainComodule (Q.compactRadicalComodule hC hB)
      (homComodule (exteriorPowerComodule (Q.compactParabolicQuotientComodule hC hB) r)
        Y.coaction hB) hB a).coact g = g ⊗ₜ[ℂ] (1 : B) := by
  intro g
  have hinv := relativePairCochain_invariant H MPair HPair hbr hadj hB hinc hder Y f
  exact mixedCochainRestriction_invariant (L).toSubmodule Q.compactRadicalCompactIncl.toLinearMap s
    (Q.compactLieAtLeviGroup hC).adjoint (Q.compactRadicalComodule hC hB)
    (Q.compactParabolicQuotientComodule hC hB) Y.coaction hB
    (Q.compactParabolicQuotientComodule_projection hC hB) (Q.compactRadicalComodule_inclusion hC hB)
    (fun x ↦ (Q.compactRadicalInParabolic x).property) hs a r f.val hf hinv

end ClassicalFPP.ProperThetaStableParabolic
