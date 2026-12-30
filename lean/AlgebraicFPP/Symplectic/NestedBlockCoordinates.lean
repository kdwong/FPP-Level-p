import AlgebraicFPP.Symplectic.RelativeBlockKernel
import AlgebraicFPP.Symplectic.CompactQuotientEquiv
import ClassicalFPP.NestedParabolicDeterminants

/-! Identification of a relative parabolic from the two Lie subspaces
and the defining compact ideal in the original group. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1040000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData
open SectionTen UnitaryMatrixCoordinates

variable {A₀ B₁ B₂ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]
  (N : NestedNormalizedParabolicData Q₁ Q₂)

theorem relative_projection_surjective : Function.Surjective N.relative.projection := by
  intro x
  exact ⟨N.relativeLeviInParabolic x,
    (N.projection_eq (N.relativeLeviInParabolic x)).trans (Q₁.projection_levis x)⟩

theorem relative_coordinate_surjective : Function.Surjective N.relative.compact.coordinate := by
  intro y
  obtain ⟨z,rfl⟩ := Q₁.restriction_surjective y
  exact ⟨Q₂.restriction z,DFunLike.congr_fun N.compact_eq z⟩

theorem relative_radical_iff (x : Q₂.l) :
    x ∈ LinearMap.range N.relative.radicalEmbedding ↔ x.val ∈ Q₁.u := by
  have he : x.val ∈ LinearMap.range
      (Q₂.l.incl.toLinearMap.comp N.relative.radicalEmbedding) ↔ x.val ∈ Q₁.u := by
    rw [N.radical_eq]
    exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,x.property⟩⟩
  rw [← he]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v,rfl⟩
  rintro ⟨v,hv⟩
  exact ⟨v,Subtype.ext hv⟩

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) g} [S.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext S p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (U : C.BlockInductionCoordinates d B D)
  {a : B₂ ≃ₐc[ℂ] (ℂ ⊗[ℝ] A)} {j : g ≃ₗ⁅ℂ⁆ Q₂.l}
  (u : Identifies Q₂.leviPair S a j)

theorem relative_coordinates
    (hp : ∀ x, x ∈ U.parabolic ↔ (j x).val ∈ Q₁.q)
    (hr : ∀ x, x ∈ U.radical ↔ (j x).val ∈ Q₁.u)
    (hc : ∀ x, Q₁.restriction x = 0 ↔ U.restriction (a (Q₂.restriction x)) = 0) :
    Nonempty (U.RelativeCoordinates N.relative u) := by
  obtain ⟨b,he⟩ := compact_quotient_equiv N.relative.compact.coordinate
    (U.restriction.comp a.toBialgHom) N.relative_coordinate_surjective
    (U.restriction_surjective.comp a.surjective) (by
      intro y
      obtain ⟨x,rfl⟩ := Q₂.restriction_surjective y
      have h : N.relative.compact.coordinate (Q₂.restriction x) = Q₁.restriction x :=
        DFunLike.congr_fun N.compact_eq x
      rw [h]
      exact hc x)
  refine BlockInductionCoordinates.RelativeCoordinates.of_kernel b he ?_ ?_
    N.relative_projection_surjective
  · intro x
    rw [N.parabolic_eq]
    exact hp x
  intro x
  exact (hr x).trans (N.relative_radical_iff _).symm

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
