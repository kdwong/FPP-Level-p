import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFibre
import ClassicalFPP.RationalPoints
import ClassicalFPP.RationalTangent

/-! Extension of a highest coefficient through the polarization. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
variable {r : ℕ} {l : Fin r → ℕ}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {L M V X R : Type} [AddCommGroup L] [Module ℂ L]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup R] [Module ℂ R]
  {A G : Type} [Fintype A] [Group G]
  {F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X}
  {e : PairedAxes r A} {θ : ℂ} {δ : Representation ℂ G R}
  {u : V} {b : V →ₗ[ℂ] X →ₗ[ℂ] M} {H : Fin r → End ℂ V}
  {c : TauCeti.Comodule ℂ B M} {d : TauCeti.Comodule ℂ B L}


namespace PlaneFibre
variable (U : EvenRow l u) (hθ : θ * θ = -1) (hl : ∀ i, 2 ≤ l i)
    (ht : U.HasTorus H)
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ R]
    (hdim : finrank ℂ R * 2 ^ r = finrank ℂ X)
    (T : PlaneFibre l u F e θ δ b H c d)

include hθ hdim in
theorem onto_spin {s : X} (hs : s ∈ polarization F e (fun _ ↦ θ) Finset.univ) :
    ∃ y, T.embed y = s := by
  let P := polarization F e (fun _ ↦ θ) Finset.univ
  let j := T.embed.codRestrict P T.spin
  have hj : Function.Injective j := fun _ _ he ↦ T.injective (congrArg Subtype.val he)
  have hd : finrank ℂ P = finrank ℂ R := by
    have h := polarization.dimension F e (fun _ ↦ θ) (fun _ ↦ hθ) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin, ← hdim] at h
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h
  obtain ⟨y,hy⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := j) hd.symm).mp hj ⟨s,hs⟩
  exact ⟨y,congrArg Subtype.val hy⟩

include ht hl hθ hdim in
theorem weight_unique (hs : Function.Surjective (TensorProduct.lift b))
    (f : Dual ℂ M)
    (hf : ∀ i v, f (rowAction c (T.rotation i) v) = ((2*(l i:ℤ) : ℤ) : ℂ) * f v)
    (hz : ∀ y, f (b u (T.embed y)) = 0) : f = 0 := by
  let g := f.comp (TensorProduct.lift b)
  have hg : Submodule.span ℂ (U.tensors F e θ) ≤ g.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,x,w,a,rfl,hv,ha,hx⟩
    change f (b v x) = 0
    by_contra hne
    have hd (i : Fin r) : diagonal (H i) (spinWeightOp F e θ i) (v ⊗ₜ[ℂ] x) =
        ((2*(l i:ℤ) : ℤ) : ℂ) • (v ⊗ₜ[ℂ] x) := by
      have he := spinWeightOp_eigen F e hθ (ha i) (hx i (Finset.mem_univ _))
      have h₀ := hf i (b v x)
      rw [T.source,ht w v hv i,he,map_smul,LinearMap.smul_apply,map_smul,map_add,map_smul,
        map_smul,smul_eq_mul,smul_eq_mul,← add_mul] at h₀
      rw [diagonal_apply,ht w v hv i,he,←mul_right_cancel₀ hne h₀,add_smul,
        TensorProduct.smul_tmul',TensorProduct.tmul_smul]
    obtain ⟨s,hsp,he⟩ := U.extremal F e θ hθ hl H ht _ hd
    obtain ⟨y,rfl⟩ := T.onto_spin hθ hdim hsp
    exact hne ((congrArg g he.symm).trans (hz y))
  rw [U.tensors_span F e θ hθ] at hg
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := hs v
  exact hg (Submodule.mem_top (x := z))

end PlaneFibre
end ClassicalFPP.SectionSeven
