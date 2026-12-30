import ClassicalFPP.SectionNineProjectors
import ClassicalFPP.RationalIsotypicExhaustion
import ClassicalFPP.RationalSemisimple

/-! The restriction of a neighbor lies in the first noncompact level. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open ABPTV

open RationalComodule
variable {G K U V W Y : Type} [Group G] [Group K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
  {π : Representation ℂ G U} {ρ : Representation ℂ G V}
  {σ : Representation ℂ G W} {ι : K →* G}

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} (R : P.pairCoordinates.Presentation)
  (D : CompactWeightData P) (X : HC.{0} R.pair)


variable (hred : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) {j : R.K →* G}

include hred in
theorem restricted_neighbor [Representation.IsIrreducible π]
    (hr : ∃ c : RationalRepresentation A₀ U, R.action c = π.comp j)
    (hl : LowestRestriction R D X (ρ.comp j))
    (e : Representation.Equiv (σ.comp j) (isotropyRepresentation R D))
    (hf : ∃ f : π.IntertwiningMap (ρ.tprod σ), f.toLinearMap ≠ 0) :
    Branches R j π (fun θ ↦ ∃ δ, D.IsLowestJoint R X.obj.toJointRepresentation δ ∧
      Neighbor R D δ θ) := by
  obtain ⟨f,hf⟩ := hf
  have hi := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right
    (fun h ↦ hf (congrArg Representation.IntertwiningMap.toLinearMap h))
  exact branches_of_rational R hred hr (lowest_tensor_projection hl e f hi)

theorem restricted_first {ν : Representation ℂ G Y}
    (J : Representation.IntertwiningMap (ν.comp j) X.obj.compactAction)
    (h : Branches R j π (fun θ ↦ ∃ δ, D.IsLowestJoint R X.obj.toJointRepresentation δ ∧
      (θ = δ ∨ Neighbor R D δ θ))) :
    ∀ v ∈ isotypic π ν, J v ∈ ABPTV.firstLevel R D X := by
  refine h.maps J _ fun θ hθ ↦ ?_
  unfold ABPTV.firstLevel
  exact le_iSup_of_le θ (le_iSup_of_le hθ le_rfl)

theorem restricted_first_of_neighbor {ν : Representation ℂ G Y}
    (J : Representation.IntertwiningMap (ν.comp j) X.obj.compactAction)
    (h : Branches R j π (fun θ ↦ ∃ δ, D.IsLowestJoint R X.obj.toJointRepresentation δ ∧
      Neighbor R D δ θ)) :
    ∀ v ∈ isotypic π ν, J v ∈ ABPTV.firstLevel R D X := by
  refine h.maps J _ fun θ hθ ↦ ?_
  obtain ⟨δ,hδ,hne⟩ := hθ
  unfold ABPTV.firstLevel
  exact le_iSup_of_le θ (le_iSup_of_le ⟨δ,hδ,Or.inr hne⟩ le_rfl)

include hred in
theorem restricted_lowest {ν : Representation ℂ G Y}
    (J : Representation.IntertwiningMap (ν.comp j) X.obj.compactAction)
    (hr : ∃ c : RationalRepresentation A₀ U, R.action c = π.comp j)
    (hl : ∀ δ : CompactType A₀, ∀ f : Representation.IntertwiningMap (R.action δ.action) (π.comp j),
      f.toLinearMap ≠ 0 → D.IsLowestJoint R X.obj.toJointRepresentation δ) :
    ∀ v ∈ isotypic π ν, J v ∈ ABPTV.firstLevel R D X := by
  refine restricted_first R D X (π := π) J ?_
  refine branches_of_rational R (π := π) (ι := j) hred hr ?_
  exact fun δ f hf ↦ ⟨δ,hl δ f hf,Or.inl rfl⟩

end ClassicalFPP.SectionNine
