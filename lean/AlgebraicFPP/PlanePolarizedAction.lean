import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneHighestPolarization
import ClassicalFPP.RationalPoints
import ClassicalFPP.RationalTangent

/-! The residual group preserves the simultaneous highest eigenspace. -/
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



local notation "W" => polarization F e (fun _ ↦ θ) Finset.univ
local notation "E" => TensorProduct.lift b

include hθ ht in
theorem extremal_vector (v : W) (i : Fin r) :
    rowAction c (T.rotation i) (b u v.val) = ((2 * (l i:ℤ) : ℤ) : ℂ) • (b u v.val) := by
  have hu : u ∈ U.space (highestRow l ∅) := by rw [U.highest];exact Submodule.mem_span_singleton_self _
  have he := spinWeightOp_eigen F e hθ (i := i) (a := 1) (x := v.val) (by simp)
    (by simpa only [Int.cast_one,one_mul] using v.property i (Finset.mem_univ _))
  rw [T.source,ht _ _ hu i,he,map_smul,LinearMap.smul_apply,map_smul,←add_smul]
  congr 1
  simp [highestRow]

include T in
theorem on_tensors (z : V ⊗[ℂ] X) (i : Fin r) :
    (E) (diagonal (H i) (spinWeightOp F e θ i) z) = rowAction c (T.rotation i) ((E) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul v x => rw [diagonal_apply,map_add,TensorProduct.lift.tmul,TensorProduct.lift.tmul,
      TensorProduct.lift.tmul,T.source]

include ht hl hθ in
theorem preserves (hs : Function.Bijective (E)) (S : End ℂ M)
    (hc : ∀ i v, rowAction c (T.rotation i) (S v) = S (rowAction c (T.rotation i) v))
    (x : W) : ∃ y : W, S (b u x.val) = b u y.val := by
  obtain ⟨z,hz⟩ := hs.2 (S (b u x.val))
  have hd (i : Fin r) : diagonal (H i) (spinWeightOp F e θ i) z = ((2 * (l i:ℤ):ℤ) : ℂ) • z := by
    apply hs.1
    rw [T.on_tensors,map_smul,hz,hc,T.extremal_vector U hθ ht,map_smul]
  obtain ⟨y,hy,rfl⟩ := U.extremal F e θ hθ hl H ht z hd
  exact ⟨⟨y,hy⟩,hz.symm⟩

#print axioms preserves
end PlaneFibre
end ClassicalFPP.SectionSeven
