import ClassicalFPP.CompactLowestTypeCost
import ClassicalFPP.CompactHighestWeightExtension
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.ComoduleHomCongr
import ClassicalFPP.RationalIsotypicEvaluation
import ClassicalFPP.RationalIsotypicExhaustion
import Mathlib.RingTheory.Finiteness.Lattice

noncomputable section

open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K" => P.k

/-- Simple rational representations of the original compact group with
the same highest weight for the prescribed positive roots are isomorphic. -/
theorem exists_compactType_equiv_of_same_highestWeight
    (δ σ : CompactType A₀) (μ : C.Weight)
    (hδ : D.IsHighestWeight δ μ) (hσ : D.IsHighestWeight σ μ) :
    ∃ e : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin σ.dim → ℂ),
      (e.toLinearMap.rTensor A).comp δ.action.coact = σ.action.coact.comp e.toLinearMap := by
  let T := P.compactTypePairLift C.ambientPoints δ
  let W := P.compactTypePairLift C.ambientPoints σ
  obtain ⟨v, hv, hvH, hvN⟩ := P.compactTypePairLift_highest C.ambientPoints D δ μ hδ
  obtain ⟨w, hw, hwH, hwN⟩ := P.compactTypePairLift_highest C.ambientPoints D σ μ hσ
  obtain ⟨f, hf⟩ := C.exists_compactMorphism_of_same_highestVector
    (P.compactTypePairLift_irreducible C.ambientPoints δ)
    (P.compactTypePairLift_irreducible C.ambientPoints σ) μ hv hw ⟨hvH, hvN⟩ ⟨hwH, hwN⟩
  letI := δ.action
  letI := σ.action
  let eδ : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  let eσ : W.V ≃ₗ[ℂ] (Fin σ.dim → ℂ) := ULift.moduleEquiv
  letI : TauCeti.Comodule ℂ A T.V := transport δ.action eδ
  letI : TauCeti.Comodule ℂ A W.V := transport σ.action eσ
  let j : Hom ℂ A T.V W.V := by
    refine ⟨Representations.linearMap f, ?_⟩
    have h := (Representations.morphism_intertwines f).2.symm
    have hδ : T.coaction = transport δ.action eδ :=
      P.compactRationalModule_coaction C.ambientPoints _
    have hσ : W.coaction = transport σ.action eσ :=
      P.compactRationalModule_coaction C.ambientPoints _
    unfold Representations.coact at h
    erw [hδ,hσ] at h
    exact h
  let g : Hom ℂ A (Fin δ.dim → ℂ) (Fin σ.dim → ℂ) :=
    (transportHom σ.action eσ).comp (j.comp (comoduleInverse eδ (transportHom δ.action eδ).map_coact))
  have he : g (eδ v) = eσ w := by
    change eσ (Representations.linearMap f (eδ.symm (eδ v))) = eσ w
    rw [eδ.symm_apply_apply, hf]
  have hn : g.toLinearMap ≠ 0 := by
    intro h
    have hv' : g (eδ v) = 0 := LinearMap.congr_fun h (eδ v)
    exact hw (eσ.injective (he.symm.trans (hv'.trans eσ.map_zero.symm)))
  have hi := simple_hom_injective δ.action σ.action δ.simple.2 g hn
  have ht : g.range = ⊤ := by
    rcases σ.simple.2 g.range with h | h
    · apply (hn ?_).elim
      apply LinearMap.ext
      intro x
      have hx : g x ∈ (⊥ : TauCeti.Subcomodule ℂ A (Fin σ.dim → ℂ)) :=
        h ▸ g.mem_range_self x
      exact TauCeti.Subcomodule.mem_bot.mp hx
    · exact h
  have hp : Function.Surjective g := by
    intro x
    have hx : x ∈ g.range := ht.symm ▸ TauCeti.Subcomodule.mem_top x
    exact TauCeti.Comodule.Hom.mem_range.mp hx
  exact ⟨LinearEquiv.ofBijective g.toLinearMap ⟨hi, hp⟩, g.map_coact⟩

private theorem compact_isotypic_le_of_same_highestWeight (c : RationalRepresentation A₀ V)
    (δ σ : CompactType A₀) (μ : C.Weight)
    (hδ : D.IsHighestWeight δ μ) (hσ : D.IsHighestWeight σ μ) :
    δ.isotypic c ≤ σ.isotypic c := by
  letI := c
  letI := δ.action
  letI := σ.action
  obtain ⟨e, he⟩ := C.exists_compactType_equiv_of_same_highestWeight σ δ μ hσ hδ
  let j : Hom ℂ A (Fin σ.dim → ℂ) (Fin δ.dim → ℂ) := ⟨e.toLinearMap, he⟩
  apply iSup_le
  intro f
  rintro _ ⟨v, rfl⟩
  refine (le_iSup (fun g : Hom ℂ A (Fin σ.dim → ℂ) V ↦ g.toLinearMap.range)
    (f.comp j)) ⟨e.symm v, ?_⟩
  exact congrArg f (e.apply_symm_apply v)

/-- Finitely many compact highest weights determine a finite-dimensional
compact submodule of an admissible representation. The quotient has no
copies of those types. -/
theorem exists_finite_compactSubcomodule_of_finite_highestWeights
    (c : RationalRepresentation A₀ V) (hadm : HasFiniteMultiplicities c)
    (hred : IsLinearlyReductive.{u} A) (weights : Set C.Weight) (hweights : weights.Finite) :
    letI := c
    ∃ S : TauCeti.Subcomodule ℂ A V, Module.Finite ℂ S.toSubmodule ∧
      ∀ (δ : CompactType A₀) (μ : C.Weight), μ ∈ weights → D.IsHighestWeight δ μ →
        δ.isotypic c ≤ S.toSubmodule ∧ ¬ δ.Occurs (RationalComodule.quotient S) := by
  classical
  letI := c
  let I := {μ : weights // ∃ σ : CompactType A₀, D.IsHighestWeight σ μ.val}
  letI : Finite weights := hweights
  letI : Finite I := Finite.of_injective (fun i : I ↦ i.val) Subtype.val_injective
  let σ (i : I) : CompactType A₀ := Classical.choose i.property
  let S := ⨆ i : I, (σ i).isotypicComodule c
  have hS : S.toSubmodule = ⨆ i : I, (σ i).isotypic c := by
    simp only [S, TauCeti.Subcomodule.iSup_toSubmodule, CompactType.isotypicComodule_toSubmodule]
  have hfin : Module.Finite ℂ S.toSubmodule := by
    rw [hS]
    letI (i : I) : Module.Finite ℂ ((σ i).isotypic c) :=
      (σ i).isotypic_finite c C.ambientPoints hadm
    infer_instance
  refine ⟨S, hfin, fun δ μ hμ hδ ↦ ?_⟩
  let i : I := ⟨⟨μ, hμ⟩, δ, hδ⟩
  have hle : δ.isotypic c ≤ S.toSubmodule := by
    rw [hS]
    apply (C.compact_isotypic_le_of_same_highestWeight c δ (σ i) μ hδ
      (Classical.choose_spec i.property)).trans
    exact le_iSup (fun j : I ↦ (σ j).isotypic c) i
  refine ⟨hle, ?_⟩
  rintro ⟨f, hf⟩
  letI := δ.action
  letI := RationalComodule.quotient S
  obtain ⟨g, hg⟩ := postcompose_surjective hred (quotientMap S) S.toSubmodule.mkQ_surjective f
  apply hf
  apply LinearMap.ext
  intro v
  have hv : g v ∈ S.toSubmodule := hle
    ((le_iSup (fun g : Hom ℂ A (Fin δ.dim → ℂ) V ↦ g.toLinearMap.range) g) ⟨v, rfl⟩)
  exact (DFunLike.congr_fun hg v).symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hv)

end ClassicalFPP.BottomLayerCartan
