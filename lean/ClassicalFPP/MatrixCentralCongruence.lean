import ClassicalFPP.MatrixLowerCartanProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterLieEquiv

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] (E : g ≃ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ)
local notation "j" => LieHom.comp E.symm.toLieHom (LieSubalgebra.incl (matrixDiagonalLie n))
local notation "i₀" => LieHom.comp E.symm.toLieHom (LieSubalgebra.incl (matrixLowerStrictLie n))

/-- In any system of full matrix coordinates, the lower Cartan
projection represents central elements modulo the lower radical. -/
theorem matrix_central_congruence (z : Subalgebra.center ℂ (U g)) :
    z.val - inc j (lowerCartanProjection n (envelopingCenterMapOfLieEquiv E z)) ∈
      Submodule.span ℂ {w : U g | ∃ X : matrixLowerStrictLie n, ∃ y : U g,
        w = ι₀ (i₀ X) * y} := by
  let W := Submodule.span ℂ {w : U g | ∃ X : matrixLowerStrictLie n, ∃ y : U g,
    w = ι₀ (i₀ X) * y}
  let F := inc E.symm.toLieHom
  have hs : Submodule.span ℂ {w : U M | ∃ (x : matrixLowerStrictLie n) (v : U M),
      w = ι₀ (x : M) * v} ≤ W.comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,v,rfl⟩
    change F (ι₀ (x : M) * v) ∈ W
    rw [map_mul]
    apply Submodule.subset_span
    refine ⟨x,F v,?_⟩
    dsimp only [F]
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
    rfl
  let y := envelopingCenterMapOfLieEquiv E z
  have h := hs (lowerCartanProjection_spec n y)
  change F (inc E.toLieHom z.val - inc (matrixDiagonalLie n).incl (lowerCartanProjection n y)) ∈ W at h
  have hE : F.comp (inc E.toLieHom) = AlgHom.id ℂ (U g) := by
    dsimp only [F]
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp,
      show E.symm.toLieHom.comp E.toLieHom = LieHom.id from LieHom.ext E.symm_apply_apply,
      TauCeti.UniversalEnvelopingAlgebra.map_id]
  have hj : F.comp (inc (matrixDiagonalLie n).incl) = inc j := by
    dsimp only [F]
    rw [TauCeti.UniversalEnvelopingAlgebra.map_comp]
  rw [map_sub,← AlgHom.comp_apply,hE,AlgHom.id_apply,← AlgHom.comp_apply,hj] at h
  exact h

end ClassicalFPP.SectionFour
