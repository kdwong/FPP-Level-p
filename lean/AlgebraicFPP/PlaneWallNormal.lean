import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallSupport

/-! The normal vector and the central component of the inducing parameter. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSeven.SignedOrder
variable {r : ℕ} {a b : Grade r} {p q u v : Fin r ⊕ Fin r}
    {x y d : Fin r → ℝ}
local notation "Ix" => Fin r ⊕ Fin r
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "ax" => (Sum.elim id id : Ix → Fin r)

namespace Wall

open OrdinaryGrading.PairedLines PlaneRotation
variable {i k : Fin r}

def orient : Ix → ℝ
  | .inl _ => 1
  | .inr _ => -1

def side (p : Ix) := orient p • Pi.single (ax p) (1:ℝ)

def normal (p q : Ix) : Fin r → ℝ := side q - side p

def center (x d : Fin r → ℝ) (s : ℝ) : Fin r → ℝ := x - s • d

def signs (p q : Ix) (n : Fin r) : ℝ := if n = ax p then orient p else orient q

theorem entry (x : Fin r → ℝ) (p : Ix) : w x p = orient p * x (ax p) := by
  cases p <;> simp [orient]

@[simp] theorem square (p : Ix) : orient p * orient p = 1 := by cases p <;> simp [orient]

theorem sign_square (p q : Ix) (n : Fin r) : signs p q n * signs p q n = 1 := by
  unfold signs; split <;> simp

theorem own (p : Ix) : w (side p) p = 1 := by
  rw [entry];simp [side]

theorem other (h : ax p ≠ ax q) : w (side p) q = 0 := by
  rw [entry]; simp [side,h.symm]

theorem sub_entry (x y : Fin r → ℝ) (p : Ix) : w (x-y) p = w x p - w y p := by
  rw [entry,entry,entry,Pi.sub_apply,mul_sub]

theorem center_entry (x d : Fin r → ℝ) (s : ℝ) (p : Ix) :
    w (center x d s) p = w x p - s * w d p := by
  rw [center,sub_entry,entry _ p,entry (s • d),entry d,Pi.smul_apply,smul_eq_mul]
  ring

theorem at_normal (h : ax p ≠ ax q) :
    w (normal p q) p = -1 ∧ w (normal p q) q = 1 := by
  simp only [normal,sub_entry,own,other h,other h.symm,zero_sub,sub_zero,and_self]

theorem at_center (h : ax p ≠ ax q) (x : Fin r → ℝ) :
    let z := center x (normal p q) ((w x q - w x p)/2)
    w z p = w z q := by
  dsimp only
  rw [center_entry,center_entry,(at_normal h).1,(at_normal h).2]
  ring

theorem at_short (i : Fin r) (x : Fin r → ℝ) :
    let z := center x (Pi.single i 1) (x i)
    w z (.inr i) = w z (.inl i) := by
  dsimp only
  simp [center]

theorem at_unit (i : Fin r) :
    w (Pi.single i 1) (.inr i) < w (Pi.single i 1) (.inl i) := by simp

theorem at_zero (h : ax p ≠ ax q) : w (normal p q) p < w (normal p q) q := by
  rw [(at_normal h).1,(at_normal h).2]
  norm_num

theorem Point.pair (H : Point a b p q y) (hd : i ≠ k)
    (h : ax p = i ∧ ax q = k ∨ ax p = k ∧ ax q = i) :
    PairAt y (signs p q) (w y p) i k := by
  have he : ax p ≠ ax q := by grind
  obtain ⟨ht,hp⟩ := H.pair_level he
  have hu : y (ax p) / w y p = signs p q (ax p) := by
    rw [div_eq_iff ht,signs,if_pos rfl,entry,←mul_assoc,square,one_mul]
  have hv : y (ax q) / w y p = signs p q (ax q) := by
    rw [div_eq_iff ht,signs,if_neg he.symm,H.tied,entry,←mul_assoc,square,one_mul]
  refine ⟨ht,fun n ↦ (hp n).trans ?_,?_,?_⟩ <;> grind

theorem Point.restriction (H : Point a b p q y) (h : w d p < w d q)
    (i j : Spaces r) (he : eigenvalue y i = eigenvalue y j) :
    eigenvalue a.val i < eigenvalue a.val j ↔ eigenvalue d i < eigenvalue d j := by
  refine ⟨H.refines h i j he,fun hh ↦ ?_⟩
  rcases lt_trichotomy (eigenvalue a.val i) (eigenvalue a.val j) with e|e|e
  · exact e
  · exact (hh.ne (congrArg (eigenvalue d) (grade_injective a e))).elim
  exact (hh.not_ge (H.refines h j i he.symm e).le).elim

#print axioms Point.pair
#print axioms Point.restriction
end Wall
end ClassicalFPP.SectionSeven.SignedOrder
