import SharedGK.Modules.Basic
import AlgebraicFPP.CompactSubgroupRealization
import ClassicalFPP.SectionSevenParity
import ClassicalFPP.SectionTenSubgroup

/-! The compact form and complex points of the determinant kernel in a product of blocks. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 380000
set_option maxRecDepth 2600

namespace ClassicalFPP.SectionSeven.ParityTensor
open CompactFactor RationalComodule ABPTV
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "G" => WithConv ((A₁) →ₐ[ℂ] ℂ)
variable (K : CompactRealization A) (ψ : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) →* ℤˣ) (t : ℂ ⊗[ℝ] A)
    (ht : ∀ h : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ), h.ofConv t = signValue (ψ h))

variable (U : Subgroup (WithConv (A →ₐ[ℝ] ℝ)))
    (hU : ∀ p, p ∈ U ↔ ψ (complexPointHom A p) = 1)
local notation "B" => ℂ ⊗[ℝ] realCoordinate U
local notation "w" => CompactFactor.restriction U

include K ht hU in
theorem det_kernel_exact (x : A₁) (hx : (w) x = 0) : (t+1)*x = 0 := by
  apply K.separating
  intro k
  change (K.complexPoints k).ofConv _ = (K.complexPoints k).ofConv _
  rw [map_mul,map_add,ht,map_one,map_zero]
  rcases Int.units_eq_one_or (ψ (K.complexPoints k)) with he|he
  · have h : K.point k ∈ U := (hU _).mpr he
    exact mul_eq_zero_of_right _ ((restriction_eq_zero U x).mp hx ⟨_,h⟩)
  rw [he,signValue_neg,neg_add_cancel,zero_mul]

include K ht hU in
theorem det_kernel_points (h : G) :
    (∃ z : (B) →ₐ[ℂ] ℂ, z.comp (w).toAlgHom = h.ofConv) ↔ ψ h = 1 := by
  constructor
  · rintro ⟨z,hz⟩
    have he : (w) t = 1 := by
      apply CompactFactor.separating U
      intro p
      rw [complex_restrict,map_one]
      exact (ht (complexPointHom A p.val)).trans
        ((congrArg signValue (show ψ (complexPointHom A p.val) = 1 from (hU _).mp p.property)).trans signValue_one)
    have hh : h.ofConv t = 1 := by
      rw [←hz,AlgHom.comp_apply]
      exact (congrArg z he).trans (map_one z)
    rw [ht] at hh
    rcases Int.units_eq_one_or (ψ h) with e|e
    · exact e
    rw [e,signValue_neg] at hh
    norm_num at hh
  intro hψ
  have hr := CompactFactor.surjective U
  have hk : RingHom.ker (w).toAlgHom.toRingHom ≤ RingHom.ker h.ofConv.toRingHom := by
    intro x hx
    change h.ofConv x = 0
    have he := congrArg h.ofConv (det_kernel_exact K ψ t ht U hU x hx)
    rw [map_mul,map_add,ht,hψ,signValue_one,map_one,map_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  exact ⟨(w).toAlgHom.liftOfSurjective hr h.ofConv hk,AlgHom.liftOfSurjective_comp _ hr _ hk⟩

include K ht hU in
theorem kernel_of_real :
    ∃ (C : Type) (_ : CommRing C) (_ : HopfAlgebra ℂ C) (r : (A₁) →ₐc[ℂ] C),
      Function.Surjective r ∧ AlgebraicPointsSeparate C ∧ IsLinearlyReductive.{0} C ∧
      ∀ h : G, (∃ z : C →ₐ[ℂ] ℂ, z.comp r.toAlgHom = h.ofConv) ↔ ψ h = 1 := by
  obtain ⟨L⟩ := K.real_closure U
  exact ⟨B,_,_,w,CompactFactor.surjective U,L.algebraicPoints,L.linearlyReductive,
    det_kernel_points K ψ t ht U hU⟩

include K ht in
theorem det_kernel :
    ∃ (C : Type) (_ : CommRing C) (_ : HopfAlgebra ℂ C) (r : (A₁) →ₐc[ℂ] C),
      Function.Surjective r ∧ AlgebraicPointsSeparate C ∧ IsLinearlyReductive.{0} C ∧
      ∀ h : G, (∃ z : C →ₐ[ℂ] ℂ, z.comp r.toAlgHom = h.ofConv) ↔ ψ h = 1 := by
  exact kernel_of_real K ψ t ht (ψ.comp (complexPointHom A)).ker (fun _ ↦ Iff.rfl)

#print axioms det_kernel
end ClassicalFPP.SectionSeven.ParityTensor
