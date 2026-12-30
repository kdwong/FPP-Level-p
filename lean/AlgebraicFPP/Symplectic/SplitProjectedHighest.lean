import AlgebraicFPP.Symplectic.SplitNestedTangent

/-! Restriction of a highest vector along the embedded inner compact Levi. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained
set_option maxRecDepth 4096


open TauCeti.Comodule

variable {n : ℕ} (c d : Fin n → ℝ)
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "e" => zeroFirstProductAxes c
local notation "c₀" => c ∘ (e).symm ∘ Sum.inl
local notation "d₀" => d ∘ (e).symm ∘ Sum.inl
local notation "d₁" => d ∘ (e).symm ∘ Sum.inr
local notation "P" => originalGradedLeviPair n d
local notation "P₀" => originalGradedLeviPair r (d₀)
local notation "P₁" => originalGradedLeviPair k (d₁)
local notation "E" => zeroFactorProductLieEquiv c
local notation "A₀" => compactLeviCoordinateAlgebra r (d₀)
local notation "A₁" => compactLeviCoordinateAlgebra k (d₁)
local notation "Z" => zeroGradeLieEquiv (c₀) (zeroFirstProductAxes_zero_grading c)
variable (w : Fin ((contentLevelIndexSet c 0).card) → ℝ)
  (hw : d ∘ (zeroFirstProductAxes c).symm ∘ Sum.inl = w)
  (hsep : ∀ i j, d ((zeroFirstProductAxes c).symm (.inl i)) ≠ d ((zeroFirstProductAxes c).symm (.inr j)))
local notation "Pw" => originalGradedLeviPair r w
local notation "Bw" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r w
local notation "Bd" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n d

private theorem project_differential
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {S : GKCoordinates A g} [S.Presentation] {T : GKCoordinates B l} [T.Presentation]
    (U : Representations.{0} S) (W : Representations.{0} T) (f : U.V →ₗ[ℂ] W.V)
    (X : AlgebraicGroupLieAlgebra ℂ A) (Y : AlgebraicGroupLieAlgebra ℂ B)
    (h : ∀ v, f (U.action (S.inclusion X) v) = W.action (T.inclusion Y) (f v)) (v : U.V) :
    f (letI := U.coaction; coactComponent (tangentFunctional A X) v) =
      (letI := W.coaction; coactComponent (tangentFunctional B Y) (f v)) := by
  rw [U.differential,W.differential] at h
  exact h v

include hw hsep in
private theorem project_vector
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (D : TauCeti.Comodule ℂ Bd U) (G : TauCeti.Comodule ℂ Bw W) (f : U →ₗ[ℂ] W)
    (hf : ∀ (X : AlgebraicGroupLieAlgebra ℂ Bd) (Y : AlgebraicGroupLieAlgebra ℂ Bw),
      ((P).inclusion X).val = ((E) (((Pw).inclusion Y).val,0)).val →
      ∀ v, f (letI := D; coactComponent (tangentFunctional Bd X) v) =
        (letI := G; coactComponent (tangentFunctional Bw Y) (f v)))
    (α : Fin n → ℂ) (v : U)
    (hv : OriginalNativeMatrixHighestVector d D α v) (hn : f v ≠ 0) :
    OriginalNativeMatrixHighestVector w G (α ∘ (e).symm ∘ Sum.inl) (f v) := by
  refine ⟨hn,?_,?_⟩
  · intro Y β hY
    obtain ⟨X,hX,hd,_⟩ := tangent_extension c d w hw hsep Y
    let γ : Fin n → ℂ := Sum.elim β (fun _ : Fin k ↦ (0 : ℂ)) ∘ (e)
    have hsum : (∑ i : Fin n, α i * γ i) = ∑ i : Fin r, (α ∘ (e).symm ∘ Sum.inl) i * β i := by
      rw [← (e).symm.sum_comp (fun i ↦ α i * γ i)]
      simp only [γ, Function.comp_apply, (e).apply_symm_apply, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
    have h := hf X Y hX v
    rw [hv.2.1 X γ (hd β hY),hsum,map_smul] at h
    exact h.symm
  intro Y hY
  obtain ⟨X,hX,_,hu⟩ := tangent_extension c d w hw hsep Y
  have h := hf X Y hX v
  rw [hv.2.2 X (hu hY),map_zero] at h
  exact h.symm

include hw hsep in
theorem projected_highest
    (V : Representations.{0} (P)) (M : Representations.{0} (Pw))
    (f : V.V →ₗ[ℂ] M.V)
    (hf : ∀ (X : AlgebraicGroupLieAlgebra ℂ Bd) (Y : AlgebraicGroupLieAlgebra ℂ Bw),
      ((P).inclusion X).val = ((E) (((Pw).inclusion Y).val,0)).val →
      ∀ v, f (V.action ((P).inclusion X) v) = M.action ((Pw).inclusion Y) (f v))
    (α : Fin n → ℂ) (v : V.V)
    (hv : OriginalNativeMatrixHighestVector d V.coaction α v) (hn : f v ≠ 0) :
    OriginalNativeMatrixHighestVector w M.coaction (α ∘ (e).symm ∘ Sum.inl) (f v) :=
  project_vector c d w hw hsep V.coaction M.coaction f
    (fun X Y h ↦ project_differential V M f X Y (hf X Y h)) α v hv hn

end Retained

end ClassicalFPP.SectionFour
