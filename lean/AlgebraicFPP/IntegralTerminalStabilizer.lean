import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSplitMatrices

/-! The terminal change of sign normalizes the whole compact stabilizer. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]


open WithConv
local notation "Pts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
local notation "T" => pointRepresentation P.adjoint

namespace SplitMatrices
variable (F : SplitMatrices P r J)
    (a b : Grade r)
local notation "B₀" => rationalStabilizerCoordinate P.adjoint (F.H a.val)
local notation "u₀" => rationalStabilizerRestriction P.adjoint (F.H a.val)
local notation "ι" => fun q : B₀ →ₐ[ℂ] ℂ ↦ toConv (q.comp (u₀).toAlgHom)

private theorem lifts (x : Pts) (h : T x (F.H b.val) = F.H b.val) :
    ∃ q, (ι) q = x := by
  have h₁ := F.fixed (x := b.val) (y := a.val) x.ofConv h
    (fun _ _ he ↦ congrArg (eigenvalue a.val) (grade_injective b he))
  have hs := rationalStabilizerRestriction_surjective P.adjoint (F.H a.val)
  have hh : RingHom.ker (u₀).toAlgHom.toRingHom ≤ RingHom.ker x.ofConv.toRingHom := by
    rw [rationalStabilizerRestriction_kernel, rationalStabilizerIdeal_le_ker_iff_atPoint]
    exact h₁
  exact ⟨(u₀).toAlgHom.liftOfSurjective hs x.ofConv hh,
    congrArg toConv (AlgHom.liftOfSurjective_comp _ hs _ hh)⟩

theorem stabilizer_permutation [IsKilling ℂ (ℂ ⊗[ℝ] g)] (k : Pts) (hk : T k (F.H a.val) = - F.H b.val) :
    ∃ β : ((B₀) →ₐ[ℂ] ℂ) ≃ ((B₀) →ₐ[ℂ] ℂ), ∀ q, k * (ι) q = (ι) (β q) * k := by
  have hinj : Function.Injective (ι) := by
    intro q p h
    have he : q.comp (u₀).toAlgHom = p.comp (u₀).toAlgHom := congrArg ofConv h
    ext x
    obtain ⟨y,rfl⟩ := rationalStabilizerRestriction_surjective P.adjoint (F.H a.val) x
    exact DFunLike.congr_fun he y
  have hfix (p : B₀ →ₐ[ℂ] ℂ) : T ((ι) p) (F.H a.val) = F.H a.val :=
    stabilizer_point P (F.H a.val) p
  have hfix' (p : B₀ →ₐ[ℂ] ℂ) : T ((ι) p) (F.H b.val) = F.H b.val :=
    F.fixed (x := a.val) (y := b.val) _ (hfix p)
      (fun _ _ he ↦ congrArg (eigenvalue b.val) (grade_injective a he))
  have aux (p : B₀ →ₐ[ℂ] ℂ) : ∃ q, k * (ι) p = (ι) q * k := by
    obtain ⟨q,hq⟩ := F.lifts a b (k * (ι) p * k⁻¹) (by
      apply neg_injective
      rw [←map_neg,←hk,←Module.End.mul_apply,← map_mul,inv_mul_cancel_right,
        map_mul,Module.End.mul_apply,hfix])
    exact ⟨q,by rw [hq,inv_mul_cancel_right]⟩
  choose f hf using aux
  have hi : Function.Injective f := by
    intro p q he
    apply hinj
    exact mul_left_cancel ((hf p).trans (by rw [he,hf q]))
  have hs : Function.Surjective f := by
    intro p
    obtain ⟨q,hq⟩ := F.lifts a a (k⁻¹ * (ι) p * k) (by
      rw [map_mul,Module.End.mul_apply,hk,map_mul,Module.End.mul_apply,map_neg,hfix',
        ←hk,←Module.End.mul_apply,←map_mul,inv_mul_cancel,map_one]
      rfl)
    have he : k * (ι) q = (ι) p * k := by
      rw [hq]
      exact (congrArg (k * ·) (_root_.mul_assoc k⁻¹ ((ι) p) k)).trans (mul_inv_cancel_left k ((ι) p * k))
    exact ⟨q,hinj (mul_right_cancel ((hf q).symm.trans he))⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,hf⟩

#print axioms stabilizer_permutation
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
