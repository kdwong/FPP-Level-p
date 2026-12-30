import AlgebraicFPP.Symplectic.CompactHaar
import SharedGK.ParabolicPairs.InductionPairs

/-! Positive Hermitian forms for finite representations of a closed compact subgroup. -/
noncomputable section
open WithConv
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactMultiplicity
open RationalComodule SectionTen ABPTV

variable {A g K : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

def HasCompactFibreForm (γ : CoordinateConjugation A) (Z : Representations.{0} P) : Prop :=
  ∃ b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ, b.IsSymm ∧ (∀ v ≠ 0, 0 < (b v v).re) ∧
    ∀ u : Points A, ∀ x y,
      b (atPoint (γ.point u).ofConv Z.coaction x) (atPoint u.ofConv Z.coaction y) = b x y

theorem closed_subgroup_fibre_form [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] (γ : CoordinateConjugation A)
    (h : ∃ T : Subgroup K, IsClosed (T : Set K) ∧
      ∃ u : T →* Points A, (∀ a, Continuous fun k ↦ (u k).ofConv a) ∧
        SeparatingPointFamily (fun k ↦ (u k).ofConv) ∧ ∀ k, γ.point (u k) = u k)
    (Z : Representations.{0} P) [FiniteDimensional ℂ Z.V] :
    HasCompactFibreForm γ Z := by
  obtain ⟨T,hT,u,hc,hs,hf⟩ := h
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  exact exists_compact_fibre_form γ u hc hs hf Z.coaction

end ClassicalFPP.CompactMultiplicity
