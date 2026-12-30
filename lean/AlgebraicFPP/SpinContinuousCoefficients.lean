import AlgebraicFPP.SpinPlaneTopology
import AlgebraicFPP.CompactAgreement
import AlgebraicFPP.CompactRealization

/-! Continuity of the matrix coefficients of both Clifford rows
and of their defining actions. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}


variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem continuous_full_spin
    (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V) :
    ContinuousCoefficients (fullRepresentation F) := by
  intro v l
  let f : CliffordAlgebra (form (Fin n)) →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ l (F a v)
      map_add' := by intros; rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by intros; rw [map_smul,LinearMap.smul_apply,map_smul]; rfl }
  let u := (f.restrictScalars ℝ).comp
    (complexifyCoordinateClifford (fun _ : Fin n ↦ (-1 : ℝ))).toLinearMap
  exact (IsModuleTopology.continuous_of_linearMap u).comp continuous_subtype_val

theorem continuous_spin_row
    (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V) (ε : ℂ) :
    ContinuousCoefficients (compactRow F ε) :=
  ContinuousCoefficients.of_injection (spinRow F ε).subtype Subtype.val_injective
    (continuous_full_spin F) (compactRow_val F ε)

theorem continuous_vector_row (n : ℕ) :
    ContinuousCoefficients (vectorRepresentation (I := Fin n)) := by
  letI : TopologicalSpace (End ℝ (Fin n → ℝ)) := moduleTopology ℝ _
  letI : IsModuleTopology ℝ (End ℝ (Fin n → ℝ)) := ⟨rfl⟩
  have hv := Units.continuous_val.comp (continuous_spinVectorAction (realForm (Fin n)))
  let b := Pi.basisFun ℂ (Fin n)
  have hc (i : Fin n) : Continuous (fun g : compactSpin (Fin n) ↦ vectorRepresentation g (b i)) := by
    apply continuous_pi
    intro j
    let f : End ℝ (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x (Pi.basisFun ℝ _ i) j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have h := Complex.continuous_ofReal.comp ((IsModuleTopology.continuous_of_linearMap f).comp hv)
    refine h.congr fun g ↦ ?_
    change _ = complexCoordinateSpinLinear (fun _ : Fin n ↦ (-1 : ℝ)) g (Pi.basisFun ℂ _ i) j
    rw [complexCoordinateSpinLinear,Basis.constr_basis]
    rfl
  intro v l
  have h : Continuous (fun g : compactSpin (Fin n) ↦
      ∑ i, b.repr v i • vectorRepresentation g (b i)) :=
    continuous_finsetSum _ fun i _ ↦ (hc i).const_smul (b.repr v i)
  have hh : Continuous (fun g : compactSpin (Fin n) ↦ vectorRepresentation g v) := by
    refine h.congr fun g ↦ ?_
    conv_rhs => rw [← b.sum_repr v]
    simp only [map_sum,map_smul]
  exact l.toContinuousLinearMap.continuous.comp hh

open RationalComodule

theorem continuous_real_action {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    (K : ABPTV.CompactRealization A) (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V) :
    ContinuousCoefficients ((pointRepresentation c).comp K.complexPoints) :=
  continuous_atPoint_coefficient c (fun k ↦ (K.complexPoints k).ofConv) K.regular

end ClassicalFPP.SectionSeven.Axes
