import AlgebraicFPP.CliffordVectorAction
import ClassicalFPP.SpinCovariance

/-! The actual compact spin action on the chosen row and its Clifford covariance. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I] {X : Type*}
    [AddCommGroup X] [Module ℂ X]

variable (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X) (ε : ℂ)

theorem full_preserves_row (g : compactSpin I) (x : X) (hx : x ∈ spinRow F ε) :
    fullRepresentation F g x ∈ spinRow F ε := by
  by_cases he : Even (Fintype.card I)
  · rw [spinRow, if_pos he, End.mem_eigenspace_iff] at hx ⊢
    let a := realSpinToComplexEvenClifford (fun _ : I ↦ (-1 : ℝ)) g
    have h : Commute (volume F) (fullRepresentation F g) :=
      (normalizedCoordinateCliffordVolume_commute_even (form I) (Pi.basisFun ℂ I)
        form_ortho a.val a.property).map F
    exact (LinearMap.congr_fun h.eq x).trans
      (congrArg (fullRepresentation F g) hx |>.trans (map_smul _ _ _))
  simp [spinRow,he]

def compactRow : Representation ℂ (compactSpin I) (spinRow F ε) where
  toFun g := (fullRepresentation F g).restrict (full_preserves_row F ε g)
  map_one' := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    change fullRepresentation F 1 x.val = x.val
    exact LinearMap.congr_fun (map_one (fullRepresentation F)) x.val
  map_mul' g h := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    change fullRepresentation F (g * h) x.val = fullRepresentation F g (fullRepresentation F h x.val)
    exact LinearMap.congr_fun (map_mul (fullRepresentation F) g h) x.val

theorem compactRow_val (g : compactSpin I) (x : spinRow F ε) :
    (compactRow F ε g x).val = fullRepresentation F g x.val := rfl

theorem compactRow_covariant (g : compactSpin I) (v : I → ℂ) (x : spinRow F ε) :
    multiplication F (vectorRepresentation g v) (compactRow F ε g x).val =
      (compactRow F (-ε) g (spinMul F ε v x)).val :=
  multiplication_covariant F g v x.val

end ClassicalFPP.SectionSeven.Axes
