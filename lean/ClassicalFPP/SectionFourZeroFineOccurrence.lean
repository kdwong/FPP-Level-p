import ClassicalFPP.SectionFourGroupAlgebraWeights
import ClassicalFPP.FiniteOrderPairCharacters
import ClassicalFPP.ExternalOrdinaryInduction

/-! Actual fine sign representations occurring in the original compact type. -/

noncomputable section
open scoped TensorProduct
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {r : ℕ} {t : Type} [LieRing t] [LieAlgebra ℂ t]
  (T : GKCoordinates (ZeroSignCoordinateAlgebra r) t) [T.Presentation]

/-- The one-dimensional fine representation belonging to a literal
character of the finite diagonal sign Cartan. -/
abbrev zeroFineSignModule (g : ZeroSignCharacters r) : Representations.{0} T :=
  squareOneGKModule T
    ⟨MonoidAlgebra.of ℂ (ZeroSignCharacters r) g, MonoidAlgebra.isGroupLikeElem_of g⟩
    (by rw [pow_two, ← map_mul, zeroSignCharacter_mul_self, map_one])

theorem zeroFineSignModule_fine (g : ZeroSignCharacters r) :
    OrdinaryInduction.IsFineAt (zeroFineSignModule T g) 0 := by
  refine ⟨(show Module.Finite ℂ ℂ from inferInstance), squareOneGKModule_irreducible _ _ _, ?_⟩
  change ∀ x (v : ℂ), _
  intro x v
  simpa only [LinearMap.zero_apply, zero_smul] using squareOneGKModule_action T _ _ x v

/-- Every nonzero rational representation of the actual finite sign
Cartan contains an actual one-dimensional fine representation. -/
theorem zeroFineSignModule_exists
    {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (d : TauCeti.Comodule ℂ (ZeroSignCoordinateAlgebra r) V) :
    ∃ g : ZeroSignCharacters r, ∃ f : (zeroFineSignModule T g).V →ₗ[ℂ] V,
      f ≠ 0 ∧ d.coact.comp f = (f.rTensor (ZeroSignCoordinateAlgebra r)).comp
        (zeroFineSignModule T g).coact := by
  obtain ⟨g, v, hv, hd⟩ := groupAlgebra_exists_homogeneous d
  let f : ℂ →ₗ[ℂ] V := LinearMap.toSpanSingleton ℂ V v
  refine ⟨g, f, ?_, ?_⟩
  · intro hf
    apply hv
    have h := LinearMap.congr_fun hf 1
    change f 1 = (0 : V) at h
    simpa only [f, LinearMap.toSpanSingleton_apply, one_smul, LinearMap.zero_apply] using h
  · apply LinearMap.ext
    intro z
    change ℂ at z
    change d.coact (z • v) =
      (f.rTensor (ZeroSignCoordinateAlgebra r)) ((zeroFineSignModule T g).coact z)
    rw [map_smul, hd, squareOneGKModule_coact, LinearMap.rTensor_tmul]
    rfl

section Original

open LieAlgebra Langlands.RealCoveringGroups
variable (r : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

/-- Fine-character occurrence in the prescribed original compact type
is derived from its actual restriction, without an occurrence hypothesis. -/
theorem zeroPrincipal_fine_occurs
    (T : GKCoordinates (ZeroSignCoordinateAlgebra r) t) [T.Presentation]
    (N : OrdinaryInduction.ZeroFinePrincipalData r T)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) :
    ∃ γ : Representations.{0} T, OrdinaryInduction.IsFineAt γ 0 ∧
      Module.finrank ℂ γ.V = 1 ∧ N.FineOccurs γ δ := by
  let d := corestrictRationalComodule N.induction.parabolicData.compact.coordinate.toCoalgHom
    δ.action
  letI : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
  obtain ⟨g, f, hf, hcol⟩ := zeroFineSignModule_exists T d
  exact ⟨zeroFineSignModule T g, zeroFineSignModule_fine T g,
    Module.finrank_self ℂ, f, hf, hcol⟩

end Original
end ClassicalFPP.SectionFour
