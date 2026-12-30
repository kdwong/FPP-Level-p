import AlgebraicFPP.Symplectic.RelativeBlockCoordinates

/-! Identification of the nilradical in relative and block coordinates. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour SectionTen RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

variable {A₀ B₀ g₀ l : Type} [CommRing A₀] [HopfAlgebra ℂ A₀]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [LieRing g₀] [LieAlgebra ℂ g₀]
  [LieRing l] [LieAlgebra ℂ l] {P₀ : GKCoordinates A₀ g₀} [P₀.Presentation]
  {L : GKCoordinates B₀ l} [L.Presentation] {a : A₀ ≃ₐc[ℂ] (ℂ ⊗[ℝ] A)}
  {j : g ≃ₗ⁅ℂ⁆ g₀} {u : Identifies P₀ P a j} {N : RelativeNormalizedInductionData P₀ L}
  {Q : C.BlockInductionCoordinates d B D}

namespace RelativeCoordinates
variable (r : Q.RelativeCoordinates N u)

include r in
theorem radical_map :
    Q.radical.toSubmodule.map j.toLinearEquiv.toLinearMap =
      LinearMap.range N.radicalEmbedding := by
  rw [N.radical_range]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := (Q.radical_iff x).mp hx
    refine ⟨r.parabolic y,?_,(r.parabolic_eq y).symm⟩
    change N.projection (r.parabolic y) = 0
    rw [r.projection,hy,map_zero]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,rfl⟩ := r.parabolic.surjective x
  change N.projection (r.parabolic y) = 0 at hx
  rw [r.projection] at hx
  exact ⟨y.val,(Q.radical_iff _).mpr
    ⟨y,r.levi.injective (hx.trans (map_zero r.levi).symm),rfl⟩,r.parabolic_eq y⟩

def radical : Q.radical ≃ₗ[ℂ] N.radical.V :=
  (j.toLinearEquiv.ofSubmodules _ _ r.radical_map).trans
    (LinearEquiv.ofInjective N.radicalEmbedding N.radical_injective).symm

theorem radical_eq (y : Q.radical) : N.radicalEmbedding (r.radical y) = j y.val := by
  unfold radical
  rw [LinearEquiv.trans_apply,LinearEquiv.ofInjective_symm_apply]
  rfl

theorem radical_action (x : Q.parabolic) (y : Q.radical) :
    r.radical (Q.radicalAction x y) = N.radical.action (r.parabolic x) (r.radical y) := by
  apply N.radical_injective
  rw [r.radical_eq,N.radical_action,r.radical_eq,Q.radical_bracket,← r.parabolic_eq]
  exact j.map_lie'

theorem radical_trace (x : Q.parabolic) :
    LinearMap.trace ℂ Q.radical (Q.radicalAction x) =
      LinearMap.trace ℂ N.radical.V (N.radical.action (r.parabolic x)) := by
  have hc : r.radical.conj (Q.radicalAction x) = N.radical.action (r.parabolic x) := by
    apply LinearMap.ext
    intro v
    change r.radical (Q.radicalAction x (r.radical.symm v)) = _
    rw [r.radical_action,LinearEquiv.apply_symm_apply]
  rw [← hc,LinearMap.trace_conj']

end RelativeCoordinates
end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
