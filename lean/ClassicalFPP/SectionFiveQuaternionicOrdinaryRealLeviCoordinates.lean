import ClassicalFPP.SectionFiveQuaternionicOrdinaryRealLeviProduct

/-! The prescribed native quaternionic factors in the original ordinary Levi matrices. -/

noncomputable section
open Matrix
open scoped Quaternion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

/-- The real Levi isomorphism has exactly the original residual defining
matrix, the prescribed quaternionic left-multiplication matrices, and their
inverse transposes. Thus the factors are identified as homomorphisms on the
original defining space, in every rank. -/
theorem quaternionicOrdinaryRealLeviProductEquiv_matrix
    (s m : ℕ) (d : Fin s → ℝ) (hd : ∀ i, 0 < d i) (hinj : Function.Injective d)
    (A : endQuaternionUnitaryGroup m) (q : Fin s → ℍˣ) :
    quaternionicOrdinaryProductBlockCoordinates s m
      (quaternionicOrdinaryRealLeviProductEquiv s m d hd hinj (A, q)).val.val =
        Matrix.fromBlocks (endQuaternionMatrix m A) 0 0 (Matrix.fromBlocks
          (Matrix.blockDiagonal' (fun i ↦ quaternionicLineLeftMatrix (q i : ℍ))) 0 0
            (Matrix.blockDiagonal' (fun i ↦
              (quaternionicLineLeftMatrix ((q i)⁻¹ : ℍ)).transpose))) := by
  have h := quaternionicOrdinaryComplexLeviProductEquiv_matrix s m d hd hinj
    (endQuaternionSymplecticHom m A) (fun i ↦ quaternionicLineGeneralLinear (q i))
  have hA : (endQuaternionSymplecticHom m A).val = endQuaternionMatrix m A := rfl
  have hq (i : Fin s) : (quaternionicLineGeneralLinear (q i)).val =
      quaternionicLineLeftMatrix (q i : ℍ) := rfl
  have hi (i : Fin s) : ((quaternionicLineGeneralLinear (q i))⁻¹).val =
      quaternionicLineLeftMatrix ((q i : ℍ)⁻¹) := by
    calc
      _ = (quaternionicLineGeneralLinear ((q i)⁻¹)).val :=
        congrArg (fun M : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℂ ↦ M.val)
          (map_inv quaternionicLineGeneralLinear (q i)).symm
      _ = _ := by
        change quaternionicLineLeftMatrix (((q i)⁻¹).val) = _
        rw [Units.val_inv_eq_inv_val]
  change quaternionicOrdinaryProductBlockCoordinates s m
    (quaternionicOrdinaryComplexLeviProductEquiv s m d hd hinj
      (endQuaternionSymplecticHom m A, fun i ↦ quaternionicLineGeneralLinear (q i))).val.val = _
  simpa only [hi, hA, hq] using h

end ClassicalFPP.SectionFive
