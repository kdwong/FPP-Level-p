import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignedAxes

/-! The doubled coordinates of every even-row weight are integral. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

namespace ClassicalFPP.SectionSeven
open SectionSix RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing


variable {r b : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (E : Basis (Fin r ⊕ Fin b) ℂ V)

private theorem integral_axis {n t : ℕ} (f : Fin n → Dual ℂ V)
    {Z : V} (hz : ∀ i, ∃ m : ℤ, f i Z = (m:ℂ)) {γ : Dual ℂ V}
    (hg : γ ∈ compactRowCoordinateRoots (Fin t) f) :
    ∃ m : ℤ, γ Z = (m:ℂ) := by
  choose m hm using hz
  rcases hg.2 with ⟨_,i,rfl|rfl⟩|⟨i,j,_,rfl|rfl|rfl⟩
  · exact ⟨_,hm i⟩
  · exact ⟨-m i,by rw [LinearMap.neg_apply,hm,Int.cast_neg]⟩
  · exact ⟨m i - m j,by rw [LinearMap.sub_apply,hm,hm,Int.cast_sub]⟩
  · exact ⟨m i + m j,by rw [LinearMap.add_apply,hm,hm,Int.cast_add]⟩
  · exact ⟨-(m i + m j),by rw [LinearMap.neg_apply,LinearMap.add_apply,hm,hm,Int.cast_neg,Int.cast_add]⟩


theorem integral_even (o : PlaneSigns r b 0 1) (i : Fin r) {γ : Dual ℂ V}
    (hg : γ ∈ compactRowCoordinateRoots (Fin 0) (fun k ↦ E.dualBasis (.inl k)) ∪
      compactRowCoordinateRoots (Fin 1) (fun k ↦ E.dualBasis (.inr k))) :
    ∃ m : ℤ, γ (signedAxes E o (.inl i)) = (m:ℂ) := by
  have hi (k) : ∃ m : ℤ, E.dualBasis k (E (.inl i)) = (m:ℂ) := by
    by_cases h : k = .inl i
    · exact ⟨1,by simp [h]⟩
    exact ⟨0,by simp [h,Ne.symm h,Finsupp.single_apply]⟩
  have he : ∃ m : ℤ, γ (E (.inl i)) = (m:ℂ) :=
    hg.elim (integral_axis _ (fun k ↦ hi (.inl k))) (integral_axis _ (fun k ↦ hi (.inr k)))
  obtain ⟨m,hm⟩ := he
  rw [signedAxes,SpinTorus.orientedBasis_apply]
  split
  · exact ⟨-m,by rw [map_neg,hm,Int.cast_neg]⟩
  exact ⟨m,hm⟩

theorem integral_descendant (o : PlaneSigns r b 0 1) {ψ : Dual ℂ V} {l : Fin r → ℤ}
    (hψ : ∀ i, 2 * ψ (signedAxes E o (.inl i)) = (l i : ℂ))
    {ι : Type} (root : ι → Dual ℂ V)
    (hr : ∀ k, root k ∈ compactRowCoordinateRoots (Fin 0) (fun k ↦ E.dualBasis (.inl k)) ∪
      compactRowCoordinateRoots (Fin 1) (fun k ↦ E.dualBasis (.inr k)))
    (L : List ι) :
    ∃ w : Fin r → ℤ, ∀ i, 2 * (ψ + (L.map root).sum) (signedAxes E o (.inl i)) = (w i:ℂ) := by
  induction L with
  | nil => exact ⟨l,by simpa using hψ⟩
  | cons a as ih =>
    obtain ⟨w,hw⟩ := ih
    choose d hd using fun i ↦ integral_even E o i (hr a)
    refine ⟨fun i ↦ w i + 2 * d i,fun i ↦ ?_⟩
    rw [List.map_cons,List.sum_cons,←add_assoc,add_right_comm,LinearMap.add_apply,mul_add,
      hw,hd,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
end ClassicalFPP.SectionSeven
