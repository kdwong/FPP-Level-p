import ClassicalFPP.SectionSevenSpinTorus

/-! Integral and half-integral weights of a compact torus.
A single scaling of its coordinate differentials is allowed. -/

noncomputable section
open LieAlgebra Module ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2800
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {I A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {B : Basis I ℂ D.h}

/-- Restriction to a torus whose coordinate circles have
differentials equal to the specified multiples of the Cartan basis. -/
structure CompactTorusMap (D : CompactWeightData P) (B : Basis I ℂ D.h) (d : ℂ) where
  restrict : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] DiagonalLaurentCoordinate I
  tangent : ∀ i, coordinateTangentMap restrict (diagonalLaurentTangent i) =
    d • P.compactTangentEquiv (B i)

def SectionSeven.SpinTorus.toTorusMap (R : SpinTorus D B) : CompactTorusMap D B 2 :=
  ⟨R.restrict, R.tangent⟩

namespace CompactTorusMap

variable {d : ℂ} (R : CompactTorusMap D B d)

include R in
/-- Every differential weight of a rational compact type belongs
to the character lattice of the covering torus. -/
theorem integral {μ : CompactType A₀} {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ) :
    ∃ m : I → ℤ, ∀ i, d * χ (B i) = (m i : ℂ) := by
  obtain ⟨v,hv,hw,_⟩ := hχ
  let _ := μ.action
  let c := corestrictRationalComodule R.restrict.toCoalgHom μ.action
  obtain ⟨m,hm⟩ := nonzero_laurent_projection c hv
  refine ⟨m,fun i ↦ ?_⟩
  refine Eq.trans (laurent_scalar c v m hm (diagonalLaurentExponent i) _ ?_)
    (diagonalLaurentExponent_monomial i m)
  have hi : lieAction _ (coordinateTangentMap R.restrict (diagonalLaurentTangent i)) v =
      (d * χ (B i)) • v := by
    rw [R.tangent, map_smul, LinearMap.smul_apply, mul_smul]
    exact congrArg (d • ·) (hw (B i))
  change LinearMap.tensorComponent (tangentFunctional (ℂ ⊗[ℝ] A₀)
    (coordinateTangentMap R.restrict (diagonalLaurentTangent i))) (μ.action.coact v) = _ at hi
  rw [coordinateTangentMap_functional,diagonalLaurentTangent_functional] at hi
  change LinearMap.tensorComponent (diagonalLaurentExponent i)
    (TensorProduct.map LinearMap.id R.restrict.toCoalgHom.toLinearMap (μ.action.coact v)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  exact hi

variable [Fintype I] [DecidableEq I]

include R in
/-- The basis vectors divided by the common covering degree
generate a discrete subgroup containing all highest weights. -/
theorem in_lattice (hd : d ≠ 0) {μ : CompactType A₀} {χ : Dual ℂ D.h}
    (hχ : D.IsHighestWeight μ χ) :
    χ ∈ Submodule.span ℤ (Set.range (fun i ↦ d⁻¹ • B.dualBasis i)) := by
  obtain ⟨m,hm⟩ := R.integral hχ
  have he : χ = ∑ i, m i • (d⁻¹ • B.dualBasis i) := by
    conv => lhs; rw [← B.dualBasis.sum_repr χ]
    apply Finset.sum_congr rfl
    intro i _
    rw [B.dualBasis_repr, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, ← hm,
      mul_comm d, mul_assoc, mul_inv_cancel₀ hd, mul_one]
  rw [he]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

end CompactTorusMap
end ClassicalFPP
