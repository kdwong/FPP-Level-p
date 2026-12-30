import AlgebraicFPP.UnitaryRelativeProduct

/-! The nilradical and its trace in a product with one unitary parabolic. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  {A₀ D₀ l l₀ h : Type}
  [CommRing A₀] [HopfAlgebra ℂ A₀] [CommRing D₀] [HopfAlgebra ℂ D₀]
  [LieRing l] [LieAlgebra ℂ l] [LieRing l₀] [LieAlgebra ℂ l₀] [LieRing h] [LieAlgebra ℂ h]
  {T : GKCoordinates A₀ l} [T.Presentation] {T₀ : GKCoordinates D₀ l₀} [T₀.Presentation]
  {N : RelativeNormalizedInductionData T T₀} {Q : C.BlockInductionCoordinates d B D}

namespace RelativeProduct
variable (r : Q.RelativeProduct N h)

theorem radical_range :
    LinearMap.range N.radicalEmbedding = Q.radical.toSubmodule.map r.first := by
  rw [N.radical_range]
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := r.parabolic.surjective z
    obtain ⟨hx,rfl⟩ := (r.kernel x y).mp hz
    exact ⟨x.val,(Q.radical_iff _).mpr ⟨x,hx,rfl⟩,(r.inclusion x 0).symm⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨x,hx,rfl⟩ := (Q.radical_iff v).mp hv
  exact ⟨r.parabolic (x,0),(r.kernel x 0).mpr ⟨hx,rfl⟩,r.inclusion x 0⟩

/-- The first inclusion identifies the two nilradicals. -/
def radical : Q.radical ≃ₗ[ℂ] N.radical.V :=
  ((Submodule.equivMapOfInjective r.first r.first_injective Q.radical.toSubmodule).trans
    (LinearEquiv.ofEq _ _ r.radical_range.symm)).trans
      (LinearEquiv.ofInjective N.radicalEmbedding N.radical_injective).symm

theorem radical_val (v : Q.radical) :
    N.radicalEmbedding (r.radical v) = r.lie (v.val,0) := by
  unfold radical
  rw [LinearEquiv.trans_apply,LinearEquiv.ofInjective_symm_apply]
  rfl

theorem radical_action (x : Q.parabolic) (y : (⊤ : LieSubalgebra ℂ h)) (v : Q.radical) :
    r.radical (Q.radicalAction x v) = N.radical.action (r.parabolic (x,y)) (r.radical v) := by
  apply N.radical_injective
  rw [r.radical_val,N.radical_action,r.inclusion,r.radical_val,Q.radical_bracket]
  have ht : r.lie ⁅(x.val,y.val),(v.val,0)⁆ =
      ⁅r.lie (x.val,y.val),r.lie (v.val,0)⁆ := r.lie.map_lie'
  rw [← ht]
  exact congrArg r.lie (Prod.ext rfl (lie_zero y.val).symm)

theorem radical_trace (x : Q.parabolic) (y : (⊤ : LieSubalgebra ℂ h)) :
    LinearMap.trace ℂ N.radical.V (N.radical.action (r.parabolic (x,y))) =
      LinearMap.trace ℂ Q.radical (Q.radicalAction x) := by
  have hc : r.radical.conj (Q.radicalAction x) =
      N.radical.action (r.parabolic (x,y)) := by
    apply LinearMap.ext
    intro v
    change r.radical (Q.radicalAction x (r.radical.symm v)) = _
    rw [r.radical_action x y,LinearEquiv.apply_symm_apply]
  rw [← hc,LinearMap.trace_conj']

end RelativeProduct
end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
