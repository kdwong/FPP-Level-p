import AlgebraicFPP.UnitaryBlockConnected

/-! Connectedness of the compact part of the split inducing Cartan. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q

open private ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates.block_line
  from AlgebraicFPP.UnitaryBlockConnected

/-- The equations of the compact split Cartan are linear in the
entries of the defining matrix, in both choices of basis. -/
theorem split_line (k : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
    (hk : C.splitCompactIdeal d Q.splitBasis ≤ RingHom.ker k.toRingHom)
    (x : ℂ ⊗[ℝ] A) (hx : x*x-x ∈ C.splitCompactIdeal d Q.splitBasis) :
    k x = unitaryCompactMatrixPoint C.compact 1 x := by
  let g₀ := C.compact.points (toConv k)
  have he : unitaryCompactMatrixPoint C.compact g₀ = k := by
    apply WithConv.toConv_injective
    apply C.compact.points.injective
    exact unitaryCompactMatrixPoint_points C.compact g₀
  refine (congrArg (fun f : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ ↦ f x) he.symm).trans
    (unitary_line_constant g₀ _ (unitaryCompactMatrixPoint_continuous C.compact x) ?_)
  intro z u ht hb
  let f := unitaryCompactMatrixPoint C.compact u
  have he₀ : C.compactCoordinateMatrix.map f =
      1 + z • (C.compactCoordinateMatrix.map k - 1) := by
    dsimp only [f]
    rw [unitaryCompactCoordinateMatrix_eval,unitaryCompactMatrixPoint_points,
      ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates.block_line ht hb,
      unitaryCompactCoordinateMatrix_eval]
  have he₁ : (C.splitCompactMatrix Q.splitBasis).map f =
      1 + z • ((C.splitCompactMatrix Q.splitBasis).map k - 1) := by
    rw [unitarySplitCompactMatrix_eval,unitarySplitCompactMatrix_eval,he₀,
      mul_add,mul_one,mul_smul_comm,mul_sub,mul_one,add_mul,smul_mul_assoc,sub_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit)]
  have h : C.splitCompactIdeal d Q.splitBasis ≤ RingHom.ker f.toRingHom := by
    refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i,j,hij,rfl⟩
      have hm : C.compactCoordinateMatrix.map k i j = 0 :=
        hk (Ideal.mem_sup_left (Ideal.subset_span ⟨i,j,hij,rfl⟩))
      have hn : i ≠ j := fun h ↦ hij (congrArg d.coordinateBlock h)
      change C.compactCoordinateMatrix.map f i j = 0
      rw [he₀]
      simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply_ne hn,
        hm,sub_zero,smul_zero,add_zero]
    · rintro _ ⟨i,j,hij,rfl⟩
      have hm : (C.splitCompactMatrix Q.splitBasis).map k i j = 0 :=
        hk (Ideal.mem_sup_right (Ideal.subset_span ⟨i,j,hij,rfl⟩))
      change (C.splitCompactMatrix Q.splitBasis).map f i j = 0
      rw [he₁]
      simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply_ne hij,
        hm,sub_zero,smul_zero,add_zero]
  have hu : f (x*x-x) = 0 := h hx
  rw [map_sub,map_mul,sub_eq_zero] at hu
  exact hu

include Q in
theorem split_connected (z : D) (hz : z*z = z) : z = 0 ∨ z = 1 := by
  obtain ⟨y,rfl⟩ := Q.cartanRestriction_surjective z
  obtain ⟨x,rfl⟩ := Q.restriction_surjective y
  let r := Q.cartanRestriction.comp Q.restriction
  have hx : x*x-x ∈ C.splitCompactIdeal d Q.splitBasis := by
    rw [← Q.cartanRestriction_kernel]
    change r (x*x-x) = 0
    change r x * r x = r x at hz
    rw [map_sub,map_mul,hz,sub_self]
  have h (k : D →ₐ[ℂ] ℂ) :
      k (r x) = unitaryCompactMatrixPoint C.compact 1 x := by
    refine Q.split_line (k.comp r.toAlgHom) ?_ x hx
    rw [← Q.cartanRestriction_kernel]
    intro y hy
    change r y = 0 at hy
    change k (r y) = 0
    rw [hy,map_zero]
  let ε := Bialgebra.counitAlgHom ℂ D
  have ht : ε (r x) * (ε (r x) - 1) = 0 := by
    change r x * r x = r x at hz
    rw [mul_sub,mul_one,← map_mul,hz,sub_self]
  rcases mul_eq_zero.mp ht with h₀|h₁
  · exact .inl (Q.borelPairPresentation.separates _ _ fun k ↦
      (h k).trans ((h ε).symm.trans (h₀.trans (map_zero k).symm)))
  exact .inr (Q.borelPairPresentation.separates _ _ fun k ↦
    (h k).trans ((h ε).symm.trans ((sub_eq_zero.mp h₁).trans (map_one k).symm)))

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
