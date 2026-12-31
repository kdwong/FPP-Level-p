import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePairedRotation
import AlgebraicFPP.GeneratedTorus
import AlgebraicFPP.PlaneRegularImmersion
import ClassicalFPP.CompactTorusPoints

/-! Weights of the defining representation and surjectivity on Laurent coordinates. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 520000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule WithConv CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type} [Fintype I] [DecidableEq I]
    {A : Type} [CommRing A] [HopfAlgebra ℂ A]
local notation "T" => DiagonalLaurentCoordinate I

theorem laurent_surjection (r : A →ₐc[ℂ] (T))
    (h : ∀ i : I, ∀ e : ℤ, e = 1 ∨ e = -1 →
      ∃ a, r a = diagonalLaurentMonomial (Pi.single i e)) : Function.Surjective r := by
  let B := r.toAlgHom.range
  have hm (x y : I → ℤ) : diagonalLaurentMonomial (x+y) =
      diagonalLaurentMonomial x * diagonalLaurentMonomial y := by
    simp [diagonalLaurentMonomial,AddMonoidAlgebra.single_mul_single]
  have he (x : I → ℤ) (hx : diagonalLaurentMonomial x ∈ B) (n : ℕ) :
      diagonalLaurentMonomial (n • x) ∈ B := by
    induction n with
    | zero => rw [zero_smul]; exact B.one_mem
    | succ n hn => rw [succ_nsmul,hm]; exact B.mul_mem hn hx
  have hi (i : I) (e : ℤ) : diagonalLaurentMonomial (e • (Pi.single i 1 : I → ℤ)) ∈ B := by
    obtain ⟨n,rfl|rfl⟩ : ∃ n : ℕ, e = (n:ℤ) ∨ e = -(n:ℤ) := by
      cases e with
      | ofNat n => exact ⟨n,Or.inl rfl⟩
      | negSucc n => exact ⟨n+1,Or.inr rfl⟩
    · rw [natCast_zsmul]
      exact he _ (h i 1 (Or.inl rfl)) n
    · rw [neg_smul,natCast_zsmul,←smul_neg,←Pi.single_neg]
      exact he _ (h i (-1) (Or.inr rfl)) n
  have hf (u : I → ℤ) (s : Finset I) :
      diagonalLaurentMonomial (∑ i ∈ s, u i • (Pi.single i 1 : I → ℤ)) ∈ B := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact B.one_mem
    | @insert i s hn ih => rw [Finset.sum_insert hn,hm]; exact B.mul_mem (hi _ _) ih
  intro x
  change x ∈ B
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact B.zero_mem
  | add x y hx hy => exact B.add_mem hx hy
  | single m z =>
    have h₀ : m = ∑ i, m i • (Pi.single i 1 : I → ℤ) := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    have he' : (AddMonoidAlgebra.single m z : T) = z • diagonalLaurentMonomial m := by
      simp [diagonalLaurentMonomial,AddMonoidAlgebra.smul_single]
    rw [he',h₀]
    exact B.smul_mem (hf m Finset.univ) z

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem laurent_from_weight (r : A →ₐc[ℂ] (T))
    (c : TauCeti.Comodule ℂ A V) (m : I → ℤ) (v : V) (hv : v ≠ 0)
    (h : letI := c
         ∀ i, lieAction V (coordinateTangentMap r (diagonalLaurentTangent i)) v = (m i:ℂ) • v) :
    ∃ a, r a = diagonalLaurentMonomial m := by
  let d := corestrictRationalComodule r.toCoalgHom c
  have e : d.coact v = v ⊗ₜ[ℂ] diagonalLaurentMonomial m := by
    apply diagonalLaurent_coact_of_eigen
    intro i
    rw [←diagonalLaurentTangent_functional]
    refine (corestrict_coactComponent r.toCoalgHom c (tangentFunctional (T) (diagonalLaurentTangent i)) v).trans ?_
    have h' := h i
    change LinearMap.tensorComponent (tangentFunctional A _) (c.coact v) = _ at h'
    rw [coordinateTangentMap_functional] at h'
    exact h'
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  refine ⟨LinearMap.tensorComponent f ((TensorProduct.comm ℂ V A) (c.coact v)), ?_⟩
  have H := congrArg (fun x ↦ LinearMap.tensorComponent f ((TensorProduct.comm ℂ V (T)) x)) e
  rw [TensorProduct.comm_tmul,LinearMap.tensorComponent_tmul,hf,one_smul] at H
  refine Eq.trans ?_ H
  change _ = LinearMap.tensorComponent f ((TensorProduct.comm ℂ V (T)) (TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap (c.coact v)))
  clear H e
  generalize c.coact v = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul a b => simp only [TensorProduct.map_tmul,TensorProduct.comm_tmul,
      LinearMap.tensorComponent_tmul,map_smul,LinearMap.id_apply]; rfl

#print axioms laurent_surjection
#print axioms laurent_from_weight
end ClassicalFPP.ABPTV.InvariantDifferentials
