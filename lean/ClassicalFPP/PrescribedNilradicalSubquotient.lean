import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.NilradicalSubquotientCharacter
import ClassicalFPP.PairIrreducibleSubquotientOfVector

noncomputable section

open CategoryTheory LieAlgebra ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Z" => Subalgebra.center ℂ

/-- A prescribed compact Levi type in nilradical cohomology occurs in
an irreducible Levi subquotient. Any infinitesimal character of that
subquotient pulls back to the infinitesimal character of the ambient module. -/
theorem exists_irreducibleNilradicalSubquotient_of_occurs
    (M : Representations.{u} P.pairCoordinates) (n : ℕ) (τ : LeviCompactType B)
    (hτ : τ.Occurs (Q.nilradicalCohomology hB M n).coaction)
    (χ : Z (U (ℂ ⊗[ℝ] g₀)) →ₐ[ℂ] ℂ) (hχ : HasInfinitesimalCharacter M.action χ) :
    ∃ L : Representations.{u} Q.leviPair, L.IsIrreducible ∧
      Representations.IsSubquotient L (Q.nilradicalCohomology hB M n) ∧ τ.Occurs L.coaction ∧
      ∀ ψ : Z (U Q.l) →ₐ[ℂ] ℂ, HasInfinitesimalCharacter L.action ψ →
        ∀ z : Z (U (ℂ ⊗[ℝ] g₀)), ψ (Q.invariantCentralProjection z) = χ z := by
  let H := Q.nilradicalCohomology hB M n
  let _ := τ.action
  let _ := H.coaction
  obtain ⟨f, hf⟩ := hτ
  obtain ⟨L, N, i, q, hL, hi, hq, g, _, hg⟩ :=
    H.exists_irreducible_subquotient_preserving_compact_type hB τ.action τ.simple.2 f hf
  have hsub : Representations.IsSubquotient L H := ⟨N, i, q, hi, hq⟩
  let _ := N.coaction
  let _ := L.coaction
  refine ⟨L, hL, hsub, ?_, fun ψ hψ z ↦
    Q.nilradicalSubquotient_character_projected hB M χ hχ n L hL.1 hsub ψ hψ z⟩
  let e := (Representations.toComoduleHom (Representations.morphism_intertwines q)).comp g
  refine ⟨e, ?_⟩
  intro he
  obtain ⟨v, hv⟩ := @exists_ne (Fin τ.dim → ℂ) τ.simple.1 0
  apply hv
  apply hg
  exact (LinearMap.congr_fun he v).trans (LinearMap.congr_fun he 0).symm

end ClassicalFPP.ProperThetaStableParabolic
