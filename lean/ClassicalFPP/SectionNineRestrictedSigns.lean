import ClassicalFPP.SectionNineRestriction

/-! Indefiniteness under restriction of the compact group. -/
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

variable {ν : Representation ℂ G Y}
  (J : Representation.IntertwiningMap (ν.comp j) X.obj.compactAction)
  (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)
  (hρ : ∃ c : RationalRepresentation A₀ V, R.action c = ρ.comp j)
  (hl : ∀ δ : CompactType A₀, ∀ f : Representation.IntertwiningMap (R.action δ.action) (ρ.comp j),
    f.toLinearMap ≠ 0 → D.IsLowestJoint R X.obj.toJointRepresentation δ)
  (hp : ∃ u ∈ isotypic ρ ν, 0 < (H (J u) (J u)).re)

include hred hρ hl hp in
theorem restricted_reflection (r : G)
    (hs : ∀ v, (H (J (ν r v)) (J (ν r v))).re = -(H (J v) (J v)).re) :
    IndefiniteOn H (ABPTV.firstLevel R D X) := by
  obtain ⟨u,hu,hp⟩ := hp
  have h := restricted_lowest R D X (π := ρ) (ν := ν) (j := j) hred J hρ hl
  have hn := (hs u).trans_lt (neg_lt_zero.mpr hp)
  exact ⟨J u,h u hu,J (ν r u),h _ (compact_stable (π := ρ) (ρ := ν) r u hu),hp,hn⟩

include hred hρ hl hp in
theorem restricted_signs [Representation.IsIrreducible π]
    (hπ : ∃ c : RationalRepresentation A₀ U, R.action c = π.comp j)
    (e : Representation.Equiv (σ.comp j) (isotropyRepresentation R D))
    (hf : ∃ f : π.IntertwiningMap (ρ.tprod σ), f.toLinearMap ≠ 0)
    (hn : ∃ v ∈ isotypic π ν, (H (J v) (J v)).re < 0) :
    IndefiniteOn H (ABPTV.firstLevel R D X) := by
  obtain ⟨u,hu,hp⟩ := hp
  obtain ⟨v,hv,hn⟩ := hn
  have h := restricted_lowest R D X (π := ρ) (ν := ν) (j := j) hred J hρ hl
  have hlow := lowestRestriction_of_rational R D X (ν := ρ.comp j) hred hρ hl
  have hb := restricted_neighbor R D X (π := π) (ρ := ρ) (σ := σ) (j := j) hred hπ hlow e hf
  have h' := restricted_first_of_neighbor R D X (π := π) (ν := ν) (j := j) J hb
  exact ⟨J u,h u hu,J v,h' v hv,hp,hn⟩

end ClassicalFPP.SectionNine
