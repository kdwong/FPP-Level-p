import ClassicalFPP.ShiftedAlternantPowers
import ClassicalFPP.ShiftedAlternantSpan

/-! Generation from covariants with prescribed highest terms. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2100

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+2)
local notation "l" => Fin.last n
local notation "m" => Fin.last (n+1)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {b : Bool} {a c : ℝ}

theorem PowerColumns.shorten {F : Matrix J J (MvPolynomial J ℂ)} {u : J → ℂ}
    (h : PowerColumns b F u) :
    PowerColumns b (shorterMatrix F) (u ∘ Fin.castSucc) where
  degree i j := (degree_restrictLast _).trans (h.degree i.castSucc j.castSucc)
  nonzero j := h.nonzero j.castSucc
  leading x i j := by
    change (along x (restrictLast (F i.castSucc j.castSucc))).coeff
        (powerDegree b j.castSucc) =
      u j.castSucc * x i ^ powerDegree b j.castSucc
    rw [along_restrictLast,h.leading,pad_cast]

theorem PowerColumns.generate {F : Matrix I I (MvPolynomial I ℂ)} {u : I → ℂ}
    (p : PowerColumns b F u)
    (h : Transitions b a c (matrixAt F)) (ha : 0 < a)
    {x : I → ℝ} (hx : Antitone x)
    (he : b = true → 0 ≤ x l ∧ 0 < c + x l)
    (S : Submodule ℂ V) (v : I → V)
    (hv : ∀ j, ∑ i, matrixAt F x i j • v i ∈ S) (k : I) :
    v k ∈ S :=
  mem_of_columns _ (matrix_nonsingular h ha p.degree p.det_ne_zero hx he) S v hv k

/-- All planes except the exceptional last plane are obtained from the
columns. This includes dominant exponents on every wall. -/
theorem PowerColumns.generate_signed {F : Matrix I I (MvPolynomial I ℂ)} {u : I → ℂ}
    (p : PowerColumns true F u)
    (h : Transitions true a c (matrixAt F)) (ha : 0 < a) (hc : 0 ≤ c)
    {x : I → ℝ} (hx : Antitone x) (he : 0 ≤ x l)
    (S : Submodule ℂ V) (v : I → V)
    (hv : ∀ j, ∑ i, matrixAt F x i j • v i ∈ S)
    (k : I) (hk : k = l → 0 < c + x l) : v k ∈ S := by
  by_cases hz : 0 < c + x l
  · exact p.generate h ha hx (fun _ ↦ ⟨he,hz⟩) S v hv k
  have hne : k ≠ l := fun heq ↦ hz (hk heq)
  have h₀ : c = 0 := by linarith
  have hx₀ : x l = 0 := by linarith
  subst c
  cases n with
  | zero => exact (hne (Fin.ext (by omega))).elim
  | succ n =>
    exact mem_of_shorter_columns h ha p.degree p.shorten.det_ne_zero hx hx₀ S v hv k hne

end ClassicalFPP.ShiftedAlternant
