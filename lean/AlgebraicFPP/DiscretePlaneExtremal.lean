import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryDiscretePlaneTensor

noncomputable section
open Module ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 570000

namespace ClassicalFPP.OrdinaryInduction
open SectionFour.RealPlane

variable {B g I : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [Fintype I] [DecidableEq I]
  {P : GKCoordinates B g} [P.Presentation]

namespace DiscretePlaneTensorRealization

variable {X : Representations P} {k : I → ℕ}
  {plane : I → g →ₗ⁅ℂ⁆ planeLie}
  {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {chi : GroupLike ℂ B}

variable (R : DiscretePlaneTensorRealization X k plane compact chi)

/-- Extraction of the joint positive lowest circle weight. -/
def extremal : Dual ℂ X.V := R.basis.coord (fun _ ↦ (true,0))

@[simp] theorem extremal_apply (u : I → Bool × ℕ) :
    R.extremal (R.basis u) = if u = (fun _ ↦ (true,0)) then 1 else 0 := by
  simp [extremal, Basis.coord_apply, Finsupp.single_apply]

theorem extremal_ne_zero : R.extremal ≠ 0 := by
  intro h
  have he := R.extremal_apply (fun _ ↦ (true,0))
  simp [h] at he

private theorem insert_plane (u : I → Bool × ℕ) (i : I) (s : Bool) (n : ℕ) :
    Finsupp.linearCombination ℂ (fun w ↦ R.basis (Function.update u i w))
      (planeDiscreteBasis s n) = R.basis (Function.update u i (s,n)) := by
  simp [planeDiscreteBasis]

theorem action_on_circle (Y : g) (z : I → ℂ)
    (h : ∀ i, plane i Y = z i • planeH) (u : I → Bool × ℕ) :
    X.action Y (R.basis u) =
      (∑ i, z i * planeDiscreteWeight (k i) (u i).1 (u i).2) • R.basis u := by
  rw [R.lie, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [h, map_smul, LinearMap.smul_apply, planeDiscreteLieAction_H, planeDiscreteH_basis,
    map_smul, map_smul, R.insert_plane, smul_smul, Prod.mk.eta, Function.update_eq_self]

theorem extremal_cartan (Y : g) (z : I → ℂ)
    (h : ∀ i, plane i Y = z i • planeH) (v : X.V) :
    R.extremal (X.action Y v) = (∑ i, z i * (k i : ℂ)) * R.extremal v := by
  have e : R.extremal.comp (X.action Y) = (∑ i, z i * (k i : ℂ)) • R.extremal := by
    apply R.basis.ext
    intro u
    rw [LinearMap.comp_apply, R.action_on_circle Y z h, map_smul, LinearMap.smul_apply,
      R.extremal_apply]
    split
    · next h => subst u; simp [planeDiscreteWeight]
    · simp
  exact LinearMap.congr_fun e v

private theorem extremal_insert (u : I → Bool × ℕ) (i : I)
    {s : Bool} {n : ℕ} (hne : (s,n) ≠ (true,0)) :
    R.extremal (R.basis (Function.update u i (s,n))) = 0 := by
  rw [R.extremal_apply, if_neg]
  intro h
  apply hne
  simpa using congrFun h i

private theorem extremal_raise (u : I → Bool × ℕ) (i : I) (s : Bool) (n : ℕ) :
    R.extremal (Finsupp.linearCombination ℂ (fun w ↦ R.basis (Function.update u i w))
      (planeDiscreteE (k i) (planeDiscreteBasis s n))) = 0 := by
  cases s with
  | false =>
    cases n with
    | zero => simp only [planeDiscreteE_negative_zero, map_zero]
    | succ n =>
      rw [planeDiscreteE_negative_succ, map_smul, R.insert_plane, map_smul,
        R.extremal_insert u i (by simp), smul_zero]
  | true =>
    rw [planeDiscreteE_positive, R.insert_plane, R.extremal_insert u i (by simp)]

theorem extremal_positive (Y : g) (h : ∀ i, ∃ z : ℂ, plane i Y = z • planeE)
    (v : X.V) : R.extremal (X.action Y v) = 0 := by
  have e : R.extremal.comp (X.action Y) = 0 := by
    apply R.basis.ext
    intro u
    rw [LinearMap.comp_apply, R.lie, map_sum, LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨z,hz⟩ := h i
    rw [hz, map_smul, LinearMap.smul_apply, planeDiscreteLieAction_E,
      map_smul, map_smul, R.extremal_raise, smul_zero]
  exact LinearMap.congr_fun e v

#print axioms extremal_ne_zero
#print axioms extremal_cartan
#print axioms extremal_positive
end DiscretePlaneTensorRealization
end ClassicalFPP.OrdinaryInduction
