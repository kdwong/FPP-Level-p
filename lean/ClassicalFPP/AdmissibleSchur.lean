import ClassicalFPP.RationalIsotypicEvaluation
import ClassicalFPP.PairCategory
import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.CompactTypeExistence
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.CompactType

variable {A₀ V W : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Rational maps preserve full isotypic spaces. -/
theorem map_isotypic_le (τ : CompactType A₀)
    (c : RationalRepresentation A₀ V) (d : RationalRepresentation A₀ W)
    (f : letI := c; letI := d; TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) V W) :
    (τ.isotypic c).map f.toLinearMap ≤ τ.isotypic d := by
  let := τ.action
  let := c
  let := d
  apply Submodule.map_le_iff_le_comap.mpr
  change (⨆ g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) V,
    LinearMap.range g.toLinearMap) ≤ (τ.isotypic d).comap f.toLinearMap
  refine iSup_le fun g ↦ ?_
  rintro _ ⟨v, rfl⟩
  exact (le_iSup (fun g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) W ↦
    LinearMap.range g.toLinearMap) (f.comp g)) ⟨v, rfl⟩

end ClassicalFPP.CompactType

namespace ClassicalFPP.HarishChandraAction

open GKModule RationalComodule

variable {A₀ g₀ V : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} (X : HarishChandraAction P V)

/-- An occurring finite compact type and admissibility give the algebraic Schur lemma. -/
theorem endomorphism_scalar_of_occurring_type (hX : X.IsIrreducible)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (τ : CompactType A₀) (hτ : τ.Occurs X.compactAction)
    (f : X.toGKModule ⟶ X.toGKModule) :
    ∃ a : ℂ, linearMap f = a • LinearMap.id := by
  let := τ.action
  let := X.compactAction
  let S := τ.isotypic X.compactAction
  let : Module.Finite ℂ S := τ.isotypic_finite X.compactAction hB X.admissible
  let : Nontrivial S := τ.isotypic_nontrivial_of_occurs X.compactAction hτ
  have hstable : ∀ v ∈ S, linearMap f v ∈ S := fun v hv ↦
    τ.map_isotypic_le X.compactAction X.compactAction
      (toComoduleHom (morphism_intertwines f)) ⟨v, hv, rfl⟩
  let T : Module.End ℂ S := (linearMap f).restrict hstable
  obtain ⟨a, ha⟩ := T.exists_eigenvalue
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  let g := f - a • 𝟙 X.toGKModule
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
theorem endomorphism_scalar (hX : X.IsIrreducible)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (f : X.toGKModule ⟶ X.toGKModule) :
    ∃ a : ℂ, linearMap f = a • LinearMap.id := by
  let := hX.1
  obtain ⟨τ, hτ⟩ := exists_occurring_compactType X.compactAction
  exact endomorphism_scalar_of_occurring_type X hX hB τ hτ f

end ClassicalFPP.HarishChandraAction
