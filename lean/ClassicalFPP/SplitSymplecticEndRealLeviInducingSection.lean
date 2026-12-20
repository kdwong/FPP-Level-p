import ClassicalFPP.SplitSymplecticEndRealLeviSection
import ClassicalFPP.SplitSymplecticEndRealLeviInducing

/-! Evaluation of the normalized inducing representation on the actual
block-diagonal Levi subgroup. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

variable (m : ℕ)
variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- On the explicit Levi subgroup, the normalized inducing representation
has the paper's scalar parity and shifted exponent, together with the
prescribed lower-rank representation. -/
theorem realEndOriginalNormalizedInducing_section
    (ρ : Representation ℂ (symplecticGroup (Fin m) ℝ) H)
    (x : ℂ) (a : ℝˣ) (h : symplecticGroup (Fin m) ℝ) (v : H) :
    realEndOriginalNormalizedInducing m ρ x
        (realLineLeviSection m (a, h)) v =
      ((SignType.sign (a : ℝ) : ℂ) ^ m *
        Complex.exp ((x + (m + 1 : ℕ)) * (Real.log (a : ℝ) : ℂ))) • ρ h v := by
  change realEndOriginalNormalizedInducing m ρ x
    (realLeviBlockParabolic m a h) v = _
  rw [realEndOriginalNormalizedInducing_scalar,
    realLineScalar_blockParabolic, realLeviLowerGroupHom_blockParabolic]

/-- The inducing representation is trivial on the kernel of the concrete
Levi projection. -/
theorem realEndOriginalNormalizedInducing_kernel
    (ρ : Representation ℂ (symplecticGroup (Fin m) ℝ) H)
    (x : ℂ) (p : realLineParabolic (m + 1) (0 : Fin (m + 1)))
    (hp : realLineLeviProjection m p = 1) (v : H) :
    realEndOriginalNormalizedInducing m ρ x p v = v := by
  have ha : realLineCharacter (m + 1) (0 : Fin (m + 1)) p = 1 := by
    exact congrArg Prod.fst hp
  have hh : realLeviLowerGroupHom m p = 1 := by
    exact congrArg Prod.snd hp
  have hs : realLineScalar (m + 1) (0 : Fin (m + 1)) p = 1 := by
    have hv := congrArg (fun a : ℝˣ => (a : ℝ)) ha
    simpa [realLineCharacter] using hv
  rw [realEndOriginalNormalizedInducing_scalar, hs, hh]
  simp

/-- The normalized inducing representation on the concrete Levi group. -/
def realEndLeviRepresentation
    (ρ : Representation ℂ (symplecticGroup (Fin m) ℝ) H) (x : ℂ) :
    Representation ℂ (ℝˣ × symplecticGroup (Fin m) ℝ) H :=
  (realEndOriginalNormalizedInducing m ρ x).comp (realLineLeviSection m)

theorem realEndLeviRepresentation_apply
    (ρ : Representation ℂ (symplecticGroup (Fin m) ℝ) H)
    (x : ℂ) (a : ℝˣ) (h : symplecticGroup (Fin m) ℝ) (v : H) :
    realEndLeviRepresentation m ρ x (a, h) v =
      ((SignType.sign (a : ℝ) : ℂ) ^ m *
        Complex.exp ((x + (m + 1 : ℕ)) * (Real.log (a : ℝ) : ℂ))) • ρ h v :=
  realEndOriginalNormalizedInducing_section m ρ x a h v

/-- The parabolic inducing action is precisely the pullback of its Levi
representation along the concrete Levi projection. -/
theorem realEndOriginalNormalizedInducing_eq_Levi_comp
    (ρ : Representation ℂ (symplecticGroup (Fin m) ℝ) H) (x : ℂ) :
    realEndOriginalNormalizedInducing m ρ x =
      (realEndLeviRepresentation m ρ x).comp (realLineLeviProjection m) := by
  ext p v
  change realEndOriginalNormalizedInducing m ρ x p v =
    realEndOriginalNormalizedInducing m ρ x
      (realLeviBlockParabolic m
        (realLineCharacter (m + 1) (0 : Fin (m + 1)) p)
        (realLeviLowerGroupHom m p)) v
  rw [realEndOriginalNormalizedInducing_scalar,
    realEndOriginalNormalizedInducing_scalar,
    realLineScalar_blockParabolic, realLeviLowerGroupHom_blockParabolic]
  rfl

end ClassicalFPP.SplitSymplecticEnd
