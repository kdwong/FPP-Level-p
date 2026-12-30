import ClassicalFPP.SphericalActiveSkewPart

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


/-- The matrix unit on the ordered set of summands, tensored with the
identity on the multiplicity space. -/
def blockUnit (T : Type) [DecidableEq T] (i j : I) :
    Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ :=
  Matrix.of fun a b ↦ if a.1 = i ∧ b.1 = j then (1 : Matrix T T ℂ) a.2 b.2 else 0

theorem blockUnit_entry (i j a b : I) :
    entry (blockUnit T i j) a b = if a = i ∧ b = j then (1 : Small) else 0 := by
  ext x y
  by_cases h : a = i ∧ b = j <;> simp [entry,blockUnit,h]

theorem blockUnit_self (i : I) : blockUnit T i i = axis T i := by
  ext ⟨a,x⟩ ⟨b,y⟩
  by_cases ha : a = i
  · subst a
    by_cases hb : b = i
    · subst b
      simp [blockUnit,axis,Matrix.diagonal_apply,Matrix.one_apply]
    simp [blockUnit,axis,Matrix.diagonal_apply,hb,Ne.symm hb]
  simp [blockUnit,axis,Matrix.diagonal_apply,ha]

theorem blockUnit_mul (i j a b : I) :
    blockUnit T i j * blockUnit T a b = if j = a then blockUnit T i b else 0 := by
  ext ⟨c,x⟩ ⟨d,y⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases hc : c = i
  · subst c
    by_cases hd : d = b
    · subst d
      by_cases h : j = a
      · subst a
        simp [blockUnit,Matrix.one_apply,ite_mul,mul_ite]
      · simp [blockUnit,h,Ne.symm h,ite_mul,mul_ite]
    · by_cases h : j = a <;> simp [blockUnit,hd,h]
  · by_cases h : j = a <;> simp [blockUnit,hc,h]

theorem blockUnit_bracket (i j a b : I) :
    ⁅blockUnit T i j,blockUnit T a b⁆ =
      (if j = a then blockUnit T i b else 0) -
      (if b = i then blockUnit T a j else 0) := by
  rw [Ring.lie_def,blockUnit_mul,blockUnit_mul]

/-- The infinitesimal rotation in the plane of two summands, in the
normalization for which their difference has angular velocity one. -/
def planeRotation (T : Type) [DecidableEq T] (i j : I) :
    Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ :=
  (2 : ℂ)⁻¹ • (blockUnit T i j - blockUnit T j i)

theorem planeRotation_entry (i j a b : I) :
    entry (planeRotation T i j) a b =
      (2 : ℂ)⁻¹ • (entry (blockUnit T i j) a b - entry (blockUnit T j i) a b) := rfl

theorem planeRotation_skew (ρ : Matrix T T ℂ → Matrix T T ℂ)
    (h : ∀ z : ℂ, ρ (z • 1) = z • 1) (i j : I) :
    Skew ρ (planeRotation T i j) := by
  have h₀ : ρ 0 = 0 := by simpa using h 0
  intro a b
  rw [planeRotation_entry,planeRotation_entry]
  simp only [blockUnit_entry,and_comm (a := b = i) (b := a = j),
    and_comm (a := b = j) (b := a = i)]
  split_ifs <;> simp [h₀,h,← neg_smul]
end ClassicalFPP.SectionNine.ActiveBlock
