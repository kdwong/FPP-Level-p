import AlgebraicFPP.SpinEndBasis
import AlgebraicFPP.SpinAngularBasis
import AlgebraicFPP.SpinWallCoefficients

/-! Evaluation on circle eigenvectors separates compact multiplicities. -/

noncomputable section
open Module Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
  ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.SignedOrder
open Axes CircleBlock
variable {c d : ℕ} {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  {U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)}
  {τ : CompactType A}
  {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

local notation "Ix" => Fin c ⊕ Fin c
local notation "ax" => (Sum.elim id id : Ix → Fin c)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]

private theorem detect {P : ℂ → Prop} {X : End ℂ V} (h : EigenSpanning X P)
    (j : M →ₗ[ℂ] V →ₗ[ℂ] E) (hj : Function.Injective j)
    (m : M) (hm : m ≠ 0) :
    ∃ (v : V) (z : ℂ) (l : Dual ℂ E), X v = z • v ∧ P z ∧ l (j m v) ≠ 0 := by
  by_contra hn
  refine hm (hj ((show j m = 0 from ?_).trans (map_zero j).symm))
  apply LinearMap.ext
  intro v
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  have hl : l.comp (j m) = 0 := by
    apply h
    intro y z he hp
    by_contra hne
    exact hn ⟨y,z,l,he,hp,hne⟩
  exact LinearMap.congr_fun hl v

/-- The calculation is required only on nonzero circle weight vectors.
All five possible weights occur in the statement. -/
theorem exchange_coefficients
    {T : M →ₗ[ℂ] N} {r : ℝ}
    (j : M →ₗ[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] E)
    (k : N →ₗ[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] E)
    (hj : Function.Injective j) (hs : LineDecomposition U τ)
    (p : {ij : Fin (c+d) × Fin (c+d) // ij.1 ≠ ij.2})
    (q : {ij : Fin c × Fin c // ij.1 ≠ ij.2})
    (hrev : ∃ p' q', angularGenerator U τ.action p' q' = -angularGenerator U τ.action p q)
    (he : ∀ n : ℤ, |n| ≤ 2 → ∃ a : E ≃ₗ[ℂ] E, ∀ v : Fin τ.dim → ℂ, v ≠ 0 →
      angularGenerator U τ.action p q v = (n : ℂ) • v →
      ∀ m, a (k (T m) v) = if |n| = 2 then ratio r • j m v else j m v) :
    CircleCoefficients (WeightTwo U τ) r T := by
  intro m hm
  obtain ⟨v,z,l,hv,⟨n,hn,rfl⟩,hne⟩ := detect (hs p q) j hj m hm
  have h₀ : v ≠ 0 := by
    intro h
    exact hne (by rw [h,map_zero,map_zero])
  obtain ⟨a,ha⟩ := he n hn.bound
  refine ⟨l.comp (j.flip v),l.comp (a.toLinearMap.comp (k.flip v)),hne,?_⟩
  by_cases e : |n| = 2
  · right
    refine ⟨?_,fun y ↦ ?_⟩
    · rcases eq_or_eq_neg_of_abs_eq e with rfl | rfl
      · exact ⟨p,q,v,h₀,by simpa using hv⟩
      · obtain ⟨p',q',h⟩ := hrev
        exact ⟨p',q',v,h₀,by rw [h,LinearMap.neg_apply,hv]; simp⟩
    · change l (a (k (T y) v)) = ratio r * l (j y v)
      rw [ha v h₀ hv y,if_pos e,map_smul,smul_eq_mul]
  · left
    intro y
    exact congrArg l ((ha v h₀ hv y).trans (if_neg e))

/-- On the end sphere either half-spin weight has an invertible
multiplier, possibly with a different normalization on the two lines. -/
theorem end_coefficients {T : M →ₗ[ℂ] N} {r : ℝ}
    (j : M →ₗ[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] E)
    (k : N →ₗ[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] E)
    (hj : Function.Injective j) (hs : EndDecomposition U τ)
    (p : {ij : Fin (c+d) × Fin (c+d) // ij.1 ≠ ij.2})
    (he : ∀ z, HalfAngular z → ∃ a : E ≃ₗ[ℂ] E, ∀ v : Fin τ.dim → ℂ,
      endGenerator U τ.action p v = z • v → ∀ m, a (k (T m) v) = j m v) :
    CircleCoefficients False r T := by
  intro m hm
  obtain ⟨v,z,l,hv,hz,hne⟩ := detect (hs p) j hj m hm
  obtain ⟨a,ha⟩ := he z hz
  exact ⟨l.comp (j.flip v),l.comp (a.toLinearMap.comp (k.flip v)),hne,
    .inl (fun y ↦ congrArg l (ha v hv y))⟩

theorem normalized_coefficients {T : M →ₗ[ℂ] N} {r : ℝ}
    (j : M →ₗ[ℂ] V →ₗ[ℂ] E) (k : N →ₗ[ℂ] V →ₗ[ℂ] E)
    (hj : Function.Injective j) (he : ∀ m v, k (T m) v = j m v) :
    CircleCoefficients False r T := by
  intro m hm
  have h : EigenSpanning (0 : End ℂ V) (fun _ ↦ True) := by
    intro f hf
    exact LinearMap.ext fun v ↦ hf v 0 (by simp) trivial
  obtain ⟨v,_,l,_,_,hne⟩ := detect h j hj m hm
  exact ⟨l.comp (j.flip v),l.comp (k.flip v),hne,.inl (fun y ↦ congrArg l (he y v))⟩

end ClassicalFPP.SectionSeven.SignedOrder
