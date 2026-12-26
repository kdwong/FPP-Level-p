import ClassicalFPP.SectionSixExteriorDifferential
import ClassicalFPP.SectionSixTableauBasis
import ClassicalFPP.FiniteContinuousSemisimple
import ClassicalFPP.SectionSixAxisForms

/-! Complete reducibility of the defining representation tensored with the exterior columns. -/

noncomputable section
open Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 640000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

variable {K C V W : Type} [Group K] [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {κ : K →* WithConv (C →ₐ[ℂ] ℂ)} {Y : AlgebraicGroupLieAlgebra ℂ C}

open Representation HasRegularDifferential

theorem HasRegularDifferential.exterior_zero {n : ℕ}
    {ρ : Representation ℂ K V} (v : Fin n → V)
    (h : ∀ x, HasRegularDifferential κ Y (fun k ↦ ρ k x) 0) :
    HasRegularDifferential κ Y (fun k ↦ columnAction ρ n k (exteriorPower.ιMulti ℂ n v)) 0 := by
  have hd : ColumnDiagonal 0 v (fun _ ↦ 0) := fun i ↦ by simp
  simpa using exterior_diagonal (κ := κ) (Y := Y) (ρ := ρ) h hd

theorem HasRegularDifferential.tensor_zero {v : V} {w : W}
    {ρ : Representation ℂ K V} {σ : Representation ℂ K W}
    (h : HasRegularDifferential κ Y (fun k ↦ ρ k v) 0)
    (h' : HasRegularDifferential κ Y (fun k ↦ σ k w) 0) :
    HasRegularDifferential κ Y (fun k ↦ ρ.tprod σ k (v ⊗ₜ[ℂ] w)) 0 := by
  simpa only [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    add_zero] using h.tensor h'

theorem orbit_zero (κ : K →* WithConv (C →ₐ[ℂ] ℂ))
    {ρ : Representation ℂ K V} (c : TauCeti.Comodule ℂ C V)
    (he : ∀ k, ρ k = pointRepresentation c (κ k)) (x : V) :
    HasRegularDifferential κ 0 (fun k ↦ ρ k x) 0 := by
  have ht : tangentFunctional C (0 : AlgebraicGroupLieAlgebra ℂ C) = 0 := by
    ext b
    change Coalgebra.counit (0 : C) = _
    rw [map_zero]; rfl
  simpa only [he, ht, coactComponent_apply, map_zero, LinearMap.zero_apply] using orbit κ 0 c x

namespace IntegralDatum
attribute [local instance] axisOrder
variable {R : IntegralDatum} {α : Representation ℂ K R.LargeSpace}
  {ρ : Representation ℂ K R.SmallSpace}

theorem column_orbit_zero (n : ℕ) (T : R.ColumnIndex n)
    (h : ∀ x, HasRegularDifferential κ Y (fun k ↦ ρ k x) 0) :
    HasRegularDifferential κ Y
      (fun k ↦ R.columnRepresentation ρ n k (R.columnBasis n T)) 0 := by
  obtain ⟨S, U⟩ := T
  let g := columnAction ρ (R.r + n)
  let v := fun j : R.Further ↦ (Pi.basisFun ℂ R.Axis).exteriorPower (R.columnHeight j.val) (U j)
  let G := fun k (j : R.Further) ↦ columnAction ρ (R.columnHeight j.val) k
  let w := (Pi.basisFun ℂ R.Axis).exteriorPower (R.r + n) S
  have hw : HasRegularDifferential κ Y (fun k ↦ g k w) 0 := by
    unfold w
    rw [exteriorPower.basis_apply]
    exact exterior_zero _ h
  have hg (j : R.Further) : HasRegularDifferential κ Y (fun k ↦ G k j (v j)) ((0 : ℂ) • v j) := by
    rw [zero_smul]
    unfold G v
    rw [exteriorPower.basis_apply]
    exact exterior_zero _ h
  have hd := many_weight (U := fun j : R.Further ↦ ↥(⋀[ℂ]^(R.columnHeight j.val) R.SmallSpace))
    G v (fun _ ↦ 0) hg (fun j ↦ by unfold G; rw [map_one]; rfl)
  rw [Finset.sum_const_zero, zero_smul] at hd
  have hf : HasRegularDifferential κ Y
      (fun k ↦ R.furtherAction ρ k (PiTensorProduct.tprod ℂ v)) 0 := hd
  have ht := HasRegularDifferential.tensor_zero (V := ↥(⋀[ℂ]^(R.r + n) R.SmallSpace))
    (W := R.FurtherSpace) (ρ := g) (σ := R.furtherAction ρ)
    (v := w) (w := PiTensorProduct.tprod ℂ v) hw hf
  rw [columnBasis, columnBasisOf, Basis.tensorProduct_apply, furtherBasisOf,
    _root_.Basis.piTensorProduct_apply]
  exact ht

theorem column_semisimple
    [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (n : ℕ)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (ha : ∀ x, HasRegularDifferential κ Y (fun k ↦ α k x) 0)
    (hr : ∀ x, HasRegularDifferential κ Y (fun k ↦ ρ k x) 0) :
    IsSemisimpleRepresentation (α.tprod (R.columnRepresentation ρ n)) := by
  let b := (Pi.basisFun ℂ R.LargeAxis).tensorProduct (R.columnBasis n)
  let _ : FiniteDimensional ℂ (R.LargeSpace ⊗[ℂ] R.ColumnSpace n) := Module.Finite.of_basis b
  apply representation_semisimple_of_continuous_coefficients
  intro v l
  rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply continuous_finsetSum
  intro p _
  apply Continuous.const_mul
  rw [show b p = _ from Basis.tensorProduct_apply (Pi.basisFun ℂ R.LargeAxis) (R.columnBasis n) p.1 p.2]
  have hh := HasRegularDifferential.tensor_zero (V := R.LargeSpace) (W := R.ColumnSpace n)
    (ρ := α) (σ := R.columnRepresentation ρ n) (v := Pi.basisFun ℂ R.LargeAxis p.1)
    (w := R.columnBasis n p.2) (ha _) (column_orbit_zero n p.2 hr)
  exact hh.continuous_coefficient hc l

end IntegralDatum
end ClassicalFPP.SectionSix
