import ClassicalFPP.SectionFiveQuaternionicOrdinaryFibreCoordinates

/-! A fixed regular split element and its quaternionic line coordinates in every rank. -/

noncomputable section
set_option autoImplicit false

namespace ClassicalFPP.SectionFive

/-- A fixed positive regular split parameter, chosen independently of all
line weights and continuous inducing exponents. -/
def quaternionicResidualRegularParameters (s : ℕ) (i : Fin s) : ℝ := (i.val : ℝ) + 1

theorem quaternionicResidualRegularParameters_positive (s : ℕ) (i : Fin s) :
    0 < quaternionicResidualRegularParameters s i := by
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg i.val) zero_lt_one

theorem quaternionicResidualRegularParameters_square_injective (s : ℕ) :
    Function.Injective (fun i ↦ quaternionicResidualRegularParameters s i ^ 2) := by
  intro i j he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · apply Fin.ext
    have hv : (i.val : ℝ) = (j.val : ℝ) := by
      simpa only [quaternionicResidualRegularParameters, add_left_inj] using he
    exact_mod_cast hv
  · have hi := quaternionicResidualRegularParameters_positive s i
    have hj := quaternionicResidualRegularParameters_positive s j
    linarith

/-- The actual defining coefficient on each quaternionic line has two
complex coordinates for one fixed choice of split element in every rank. -/
def quaternionicResidualRegularFibreCoordinates (s m : ℕ) (i : Fin s) :
    (quaternionicResidualOrdinaryFibreDefiningModule s m (quaternionicResidualRegularParameters s)
      (quaternionicResidualRegularParameters s i)).V ≃ₗ[ℂ] (ℂ × ℂ) :=
  quaternionicResidualOrdinaryFibreCoordinates s m (quaternionicResidualRegularParameters s) i
    (ne_of_gt (quaternionicResidualRegularParameters_positive s i))
    (quaternionicResidualRegularParameters_square_injective s)

theorem quaternionicResidualRegularFibre_finrank (s m : ℕ) (i : Fin s) :
    Module.finrank ℂ (quaternionicResidualOrdinaryFibreDefiningModule s m
      (quaternionicResidualRegularParameters s) (quaternionicResidualRegularParameters s i)).V = 2 :=
  quaternionicResidualOrdinaryFibre_finrank s m (quaternionicResidualRegularParameters s) i
    (ne_of_gt (quaternionicResidualRegularParameters_positive s i))
    (quaternionicResidualRegularParameters_square_injective s)

end ClassicalFPP.SectionFive
