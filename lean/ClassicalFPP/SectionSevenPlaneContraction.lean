import ClassicalFPP.SectionSevenContraction
import ClassicalFPP.SectionSevenCoefficient
import ClassicalFPP.SectionSevenPolarization

/-! The noncompact derivative on the oriented extremal coefficient.
Both real directions of every moving plane are retained until the
Clifford contraction. -/

noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {r : ℕ} {H K A M E B X V W : Type} [Group H] [Group K] [Fintype B]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {p : H →* K} {α : Representation ℂ K A} {μ : Representation ℂ K M}
    {σ : Representation ℂ K (W ⊗[ℂ] X)}

/-- A surjective map to the constituent obtained by adding the
specified defining weight. The grading describes the choice of
positive roots on the even row. -/
inductive Raised (b : Fin r → E) (u : V) (j : Fin r) (q : E ⊗[ℂ] V →ₗ[ℂ] W) : Prop where
  | mk {L : Type} [LieRing L] [LieAlgebra ℂ L]
      [LieRingModule L E] [LieRingModule L V] [LieModule ℂ L V]
      [LieModule.IsIrreducible ℂ L V] [LieRingModule L W] [LieModule ℂ L W]
      [LieModule.IsIrreducible ℂ L W] {n a : LieSubalgebra ℂ L} {h : L}
      (D : Grading n a h) (e : Basis (Fin r ⊕ Fin r) ℂ E)
      (he : ∀ i, e (.inl i) = b i) (t : (Fin r ⊕ Fin r) → ℂ) (ht : Function.Injective t)
      (eigen : ∀ i, ⁅h, e i⁆ = t i • e i) (z : ℂ) (w : W) (hv : TopVector a h z u)
      (hw : TopVector a h (t (.inl j) + z) w)
      (onto : Function.Surjective q)
      (cov : ∀ l : L, ∀ (x : E) (v : V),
        q (⁅l,x⁆ ⊗ₜ[ℂ] v) + q (x ⊗ₜ[ℂ] ⁅l,v⁆) = ⁅l,q (x ⊗ₜ[ℂ] v)⁆)

theorem Raised.nonzero {b : Fin r → E} {u : V} {j : Fin r} {q : E ⊗[ℂ] V →ₗ[ℂ] W}
    (R : Raised b u j q) : q (b j ⊗ₜ[ℂ] u) ≠ 0 := by
  cases R with
  | mk D e he t ht eigen z w hv hw onto cov =>
    rw [← he]
    exact D.projection e t ht eigen (.inl j) hv hw q onto cov

/-- The real tangent directions in each moving plane and the odd
Clifford map on those coordinate axes. -/
structure PlaneContraction (D : Contraction p α μ σ E (B → ℂ) V X)
    (F : CliffordAlgebra (form B) →ₐ[ℂ] End ℂ X) (e : PairedAxes r B)
    (θ : ℂ) (u : V) (I : Finset (Fin r)) (j : Fin r) (z : A) where
  x : Fin r → E
  y : Fin r → E
  weight : D.projection z = ∑ i ∈ I, (x i ⊗ₜ[ℂ] Pi.basisFun ℂ B (e (i,false)) +
    y i ⊗ₜ[ℂ] Pi.basisFun ℂ B (e (i,true)))
  first : Raised (fun i ↦ x i + θ • y i) u j D.contract.toLinearMap
  second : ∀ a s, D.contract' (Pi.basisFun ℂ B a ⊗ₜ[ℂ] s) = coordinate F a s

namespace PlaneContraction

variable {D : Contraction p α μ σ E (B → ℂ) V X}
    {F : CliffordAlgebra (form B) →ₐ[ℂ] End ℂ X} {e : PairedAxes r B} {θ : ℂ}
    {u : V} {I : Finset (Fin r)} {j : Fin r} {z : A}
    (L : PlaneContraction D F e θ u I j z)

def coefficient (i : Fin r) : W := D.contract ((L.x i + θ • L.y i) ⊗ₜ[ℂ] u)

theorem term (i : Fin r) (s : X) (hθ : θ * θ = -1) (hs : planeOp F e θ i s = 0) :
    (2 : ℂ) • D.combine
      ((L.x i ⊗ₜ[ℂ] Pi.basisFun ℂ B (e (i,false)) +
        L.y i ⊗ₜ[ℂ] Pi.basisFun ℂ B (e (i,true))) ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] s)) =
      L.coefficient i ⊗ₜ[ℂ] planeOp F e (-θ) i s := by
  have he : coordinate F (e (i,true)) s = θ • coordinate F (e (i,false)) s := by
    have hh := congrArg (fun x : X ↦ θ • x) hs
    simp only [planeOp, isotropic, LinearMap.add_apply, LinearMap.smul_apply,
      smul_add, smul_smul, hθ, neg_smul, one_smul, smul_zero, ← sub_eq_add_neg] at hh
    exact (sub_eq_zero.mp hh).symm
  rw [TensorProduct.add_tmul, map_add, D.combine_apply, D.combine_apply, L.second, L.second,
    he, coefficient, TensorProduct.add_tmul, map_add, ← TensorProduct.smul_tmul', map_smul,
    planeOp, isotropic_complement F hs]
  simp only [TensorProduct.tmul_smul, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
    smul_add, smul_smul]

include L in
theorem detects (hθ : θ * θ = -1) (hj : j ∈ I) {w : M}
    {s : X} (hs : s ≠ 0) (h : s ∈ polarization F e (fun _ ↦ θ) Finset.univ)
    (hw : D.rows w = u ⊗ₜ[ℂ] s) : D.intertwiner (z ⊗ₜ[ℂ] w) ≠ 0 := by
  have hn : L.coefficient j ≠ 0 := L.first.nonzero
  intro hz
  apply plane_detection F e hj hs (h j (Finset.mem_univ j)) L.coefficient hn
  have eq := congrArg (fun v ↦ (2 : ℂ) • v) hz
  rw [D.apply, hw, L.weight, TensorProduct.sum_tmul, map_sum, Finset.smul_sum, smul_zero] at eq
  rw [← eq]
  exact Finset.sum_congr rfl fun i _ ↦ (L.term i s hθ (h i (Finset.mem_univ i))).symm

end PlaneContraction
end ClassicalFPP.SectionSeven
