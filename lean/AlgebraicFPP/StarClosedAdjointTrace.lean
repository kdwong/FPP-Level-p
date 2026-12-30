import AlgebraicFPP.Symplectic.TraceCoordinates

/-! Vanishing of the adjoint trace in a matrix Lie algebra stable under conjugate transpose. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct ComplexConjugate ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace CompactMultiplicity
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I G : Type} [Fintype I] [LieRing G] [LieAlgebra ℂ G] [FiniteDimensional ℂ G]

/-- A faithful matrix realization with image stable under conjugate
transpose has unimodular adjoint action. -/
theorem trace_ad_zero_of_star_closed (F : G →ₗ⁅ℂ⁆ Matrix I I ℂ)
    (hi : Function.Injective F) (hs : ∀ X : G, ∃ Y : G, F Y = (F X).conjTranspose)
    (X : G) : LinearMap.trace ℂ G (LieAlgebra.ad ℂ G X) = 0 := by
  let b : LinearMap.BilinForm ℂ G :=
    LinearMap.mk₂ ℂ (fun Y Z ↦ Matrix.trace (F Y * F Z))
      (by intros; rw [map_add,add_mul,Matrix.trace_add])
      (by intros; rw [map_smul,smul_mul_assoc,Matrix.trace_smul])
      (by intros; rw [map_add,mul_add,Matrix.trace_add])
      (by intros; rw [map_smul,mul_smul_comm,Matrix.trace_smul])
  have hn (Y : G) (h : ∀ Z, b Z Y = 0) : Y = 0 := by
    obtain ⟨Z,hZ⟩ := hs Y
    have he : Matrix.trace (F Z * F Y) = 0 := h Z
    rw [hZ] at he
    exact hi ((Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp he).trans (map_zero F).symm)
  have hnd : b.Nondegenerate := by
    refine ⟨fun Y h ↦ hn Y ?_,hn⟩
    intro Z
    exact (Matrix.trace_mul_comm (F Z) (F Y)).trans (h Z)
  apply trace_eq_zero_of_bilinForm_skew b hnd
  intro Y Z
  change Matrix.trace (F ⁅X,Y⁆ * F Z) = -Matrix.trace (F Y * F ⁅X,Z⁆)
  rw [F.map_lie,F.map_lie,Ring.lie_def,Ring.lie_def,sub_mul,mul_sub,Matrix.trace_sub,
    Matrix.trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.trace_mul_cycle (F Y) (F Z) (F X),neg_sub]

end CompactMultiplicity

end ClassicalFPP
