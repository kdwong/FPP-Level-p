import ClassicalFPP.AdmissibleSchur
import AlgebraicFPP.HCForms

noncomputable section
universe u

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.CompactType

variable {A₀ V W : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

end ClassicalFPP.CompactType

namespace ClassicalFPP.ABPTV

open Representations RationalComodule

variable {A₀ g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] (X : Langlands.HarishChandra.HC.{u} ρX.pair)

/-- An occurring finite compact type and admissibility give the algebraic Schur lemma. -/
theorem endomorphism_scalar_of_occurring_type (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (τ : CompactType A₀) (hτ : τ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (f : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ⟶ (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)) :
    ∃ a : ℂ, linearMap f = a • LinearMap.id := by
  let := τ.action
  let := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  let S := τ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  let : Module.Finite ℂ S := τ.isotypic_finite (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction hB (ABPTV.admissible (P := P) ρX X)
  let : Nontrivial S := τ.isotypic_nontrivial_of_occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction hτ
  have hstable : ∀ v ∈ S, linearMap f v ∈ S := fun v hv ↦
    τ.map_isotypic_le (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      (toComoduleHom (morphism_intertwines f)) ⟨v, hv, rfl⟩
  let T : Module.End ℂ S := (linearMap f).restrict hstable
  obtain ⟨a, ha⟩ := T.exists_eigenvalue
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  let g := f - a • 𝟙 (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
  let R := stableKernel (morphism_intertwines g)
  have hRv : v.val ∈ R.carrier := by
    change linearMap f v.val - a • v.val = 0
    exact sub_eq_zero.mpr (congrArg Subtype.val hv.apply_eq_smul)
  rcases hX.2 R.carrier R.stable with hR | hR
  · have hz : v.val = 0 := by simpa only [hR, TauCeti.Subcomodule.mem_bot] using hRv
    exact False.elim (hv.2 (Subtype.ext hz))
  · refine ⟨a, LinearMap.ext fun w ↦ ?_⟩
    have hw : w ∈ R.carrier := hR ▸ TauCeti.Subcomodule.mem_top w
    exact sub_eq_zero.mp hw

/-- Every endomorphism of an irreducible admissible Harish–Chandra module is scalar. -/
theorem endomorphism_scalar (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (f : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ⟶ (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)) :
    ∃ a : ℂ, linearMap f = a • LinearMap.id := by
  let := hX.1
  obtain ⟨τ, hτ⟩ := exists_occurring_compactType (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  exact endomorphism_scalar_of_occurring_type X hX hB τ hτ f

end ClassicalFPP.ABPTV
