import ClassicalFPP.SectionSixCompactAction
import ClassicalFPP.CompactHopfIntegral
import ClassicalFPP.RationalIsotypicExhaustion
import ClassicalFPP.ProductRationalIsotypic

/-! The complete compact decomposition of a finite tensor product. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open Module
variable {K : Type} [Group K]

section Isotypic
variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {δ : Representation ℂ K U} {ρ : Representation ℂ K V}

/-- A specified nonzero multiplicity vector realizes the full
isotypic space if its multiplicity is one. -/
theorem multiplicity_one_equiv [FiniteDimensional ℂ U] [IsIrreducible δ]
    (h : finrank ℂ (δ.IntertwiningMap ρ) = 1) (m : δ.IntertwiningMap ρ) (hm : m ≠ 0) :
    ∃ e : δ.Equiv (isotypicSubrepresentation δ ρ).toRepresentation,
      ∀ v, (e v : V) = m v := by
  let f := LinearMap.toSpanSingleton ℂ _ m
  have hb : Function.Bijective f :=
    ⟨smul_left_injective ℂ hm, (finrank_eq_one_iff_of_nonzero' m hm).mp h⟩
  let l := LinearEquiv.ofBijective f hb
  let e := (TensorProduct.lid ℂ U).symm.trans
    ((TensorProduct.congr l (LinearEquiv.refl ℂ U)).trans (isotypicEvaluationEquiv δ ρ))
  have he (u) : (e u : V) = m u := by
    change multiplicityEvaluation δ ρ ((l 1) ⊗ₜ[ℂ] u) = m u
    rw [show l 1 = m from one_smul ℂ m, multiplicityEvaluation, TensorProduct.lift.tmul] <;> rfl
  refine ⟨Representation.Equiv.mk e ?_, he⟩
  intro k
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  change (e (δ k u) : V) = ρ k (e u : V)
  rw [he, he, m.isIntertwining]

end Isotypic

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
  (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
  (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)

include hsep hc in
/-- The constituents of a finite rational compact representation
can be indexed without repetition using their full isotypic spaces. -/
theorem finite_compact_spectrum {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (c : RationalRepresentation A V) :
    ∃ (ι : Type) (_ : Fintype ι) (τ : ι → CompactType A),
      (∀ i j, i ≠ j → IsEmpty ((typeAt κ (τ i)).Equiv (typeAt κ (τ j)))) ∧
      (⨆ i, isotypic (typeAt κ (τ i)) ((pointRepresentation c).comp κ)) = ⊤ := by
  let ρ : Representation ℂ K V := (pointRepresentation c).comp κ
  let S := fun δ : CompactType A ↦ isotypic (typeAt κ δ) ρ
  have hs : (⨆ δ, S δ) = ⊤ := by
    have he : S = fun δ ↦ δ.isotypic c :=
      funext fun δ ↦ (compactType_isotypic_eq_point_isotypic κ hsep δ c).symm
    rw [he]
    exact CompactType.iSup_isotypic_eq_top c
      (CompactHecke.isLinearlyReductive_of_compactPoints κ hc hsep)
  have htop : IsCompactElement (⊤ : Submodule ℂ V) :=
    (Submodule.fg_iff_compact _).mp Module.Finite.fg_top
  obtain ⟨s, hs'⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ htop S hs.ge
  let t := s.image S
  have h (i : t) : ∃ δ, S δ = i.val := by
    obtain ⟨δ, _, he⟩ := Finset.mem_image.mp i.property
    exact ⟨δ, he⟩
  choose τ hτ using h
  refine ⟨↥t, inferInstance, τ, ?_, top_unique (hs'.trans ?_)⟩
  · intro i j hij
    refine ⟨fun e ↦ hij (Subtype.ext ?_)⟩
    exact (hτ i).symm.trans ((isotypic_source_equiv_eq e ρ).symm.trans (hτ j))
  · refine iSup_le fun δ ↦ iSup_le fun hδ ↦ ?_
    let i : t := ⟨S δ, Finset.mem_image_of_mem S hδ⟩
    exact (show S δ ≤ S (τ i) from (hτ i).symm.le).trans (le_iSup (fun j ↦ S (τ j)) i)

include hsep hc in
/-- The compact constituents in the domain of the infinitesimal
action form a finite exhaustive family. -/
theorem finite_tensor_spectrum {G : Type} [AddCommGroup G] [Module ℂ G]
    [FiniteDimensional ℂ G] (a : RationalRepresentation A G) (δ : CompactType A) :
    ∃ (ι : Type) (_ : Fintype ι) (τ : ι → CompactType A),
      (∀ i j, i ≠ j → IsEmpty ((typeAt κ (τ i)).Equiv (typeAt κ (τ j)))) ∧
      (⨆ i, isotypic (typeAt κ (τ i))
        (Representation.tprod ((pointRepresentation a).comp κ) (typeAt κ δ))) = ⊤ := by
  let _ := a
  let _ := δ.action
  let c := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) G (Fin δ.dim → ℂ)
  have h : Representation.tprod ((pointRepresentation a).comp κ) (typeAt κ δ) =
      (pointRepresentation c).comp κ := by
    apply MonoidHom.ext
    intro k
    apply TensorProduct.ext'
    intro x v
    exact (atPoint_tensor (κ k).ofConv a δ.action x v).symm
  rw [h]
  exact finite_compact_spectrum κ hsep hc c

end ClassicalFPP.SectionSix
