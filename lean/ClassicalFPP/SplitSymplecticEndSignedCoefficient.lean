import ClassicalFPP.SplitSymplecticEndTransition

/-! The two algebraic coefficients in the symplectic end transition.
The sign-reversed expression is the one arising after identification
of the opposite parabolic action.  That identification is separate. -/

noncomputable section

open ClassicalFPP.SplitSymplecticEnd

set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I H : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup H] [Module ℂ H]

/-- Reversing the non-parameter term of the normalized end action changes
the target coefficient from $x+A$ to $x-A$, where $A=|I|$. -/
theorem endTargetInducingEvaluation_signReversed
    (i : I)
    (σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (x : ℂ) (h : H) (v : I → ℂ) :
    -(endTargetInducingEvaluation i σ (-x) h v) =
      ((x - (Fintype.card I : ℂ)) * v i) • h := by
  rw [endTargetInducingEvaluation_eq]
  rw [← neg_smul]
  congr 1
  ring

variable {S : Type*} [AddCommGroup S] [Module ℂ S]

/-- For an ambient action at parameter $-x$, the negative of its target
evaluation has coefficient $x-A$. This is the coefficient required after
the opposite-parabolic identification, where $A=|I|$. -/
theorem symplectic_end_signed_ambient_transition
    (i : I)
    (σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (Γ : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S)
    (ε : S →ₗ[ℂ] H) (T : (I → ℂ) →ₗ[ℂ] S) (x : ℂ) (h : H)
    (hP : ∀ (Y : endLineStabilizer i) (s : S),
      ε (Γ ⟨Y.val, Y.property.1⟩ s) =
        endNormalizedInducingAction i σ (-x) Y (ε s))
    (hK : ∀ (M : Matrix I I ℂ) (w : I → ℂ),
      Γ ⟨compactBlock M, compactBlock_mem_symplectic M⟩ (T w) =
        T (determinantDualAction (Fintype.card I : ℂ) M w))
    (hT : ε.comp T = endSourceEvaluation i h) (v : I → ℂ) :
    ε (-endTargetAmbientAction Γ T v) =
      ((x - (Fintype.card I : ℂ)) * v i) • h := by
  have hp := symplectic_end_transition i σ Γ ε T (-x) h hP hK hT v
  rw [map_neg, hp]
  rw [← neg_smul]
  congr 1
  ring

end ClassicalFPP.SplitSymplecticEnd
