import AlgebraicFPP.EnvelopingPowers

/-! The filtration of the enveloping algebra associated to a fixed
vector T and the fixed subalgebra of an automorphism. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PolarRestriction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := g)

variable (κ : g ≃ₗ⁅ℂ⁆ g) (T : g)

/-- The filtration has degree one on T, degree two on the other
fixed generators and degree three on the remaining generators. -/
def weight (X : g) : ℕ := if X = T then 1 else if κ X = X then 2 else 3

def degree (L : List g) : ℕ := (L.map (weight κ T)).sum

def word (L : List g) : U := (L.map (ι)).prod

@[simp] theorem word_nil : word ([] : List g) = 1 := by simp [word]

@[simp] theorem word_cons (X : g) (L : List g) : word (X :: L) = ι X * word L := by
  simp [word]

@[simp] theorem word_append (L R : List g) : word (L ++ R) = word L * word R := by
  simp [word]

@[simp] theorem degree_nil : degree κ T [] = 0 := by simp [degree]

@[simp] theorem degree_cons (X : g) (L : List g) :
    degree κ T (X :: L) = weight κ T X + degree κ T L := by simp [degree]

@[simp] theorem degree_append (L R : List g) :
    degree κ T (L ++ R) = degree κ T L + degree κ T R := by simp [degree]

theorem weight_le (X : g) : weight κ T X ≤ 3 := by unfold weight; split_ifs <;> decide

theorem weight_fixed {X : g} (h : κ X = X) : weight κ T X ≤ 2 := by
  unfold weight
  rw [if_pos h]
  split <;> decide

theorem weight_moving (hT : κ T = T) {X : g} (h : κ X ≠ X) : weight κ T X = 3 := by
  have hn : X ≠ T := fun e ↦ h (e.symm ▸ hT)
  simp [weight, hn,h]

theorem two_le_weight {X : g} (h : X ≠ T) : 2 ≤ weight κ T X := by
  unfold weight
  rw [if_neg h]
  split <;> decide

@[simp] theorem weight_self : weight κ T T = 1 := by simp [weight]

/-- Exchanging two distinct generators produces a bracket of
strictly smaller degree. -/
theorem bracket_lt (hT : κ T = T) {X Y : g} (h : X ≠ Y) :
    weight κ T ⁅X,Y⁆ < weight κ T X + weight κ T Y := by
  have hu := weight_le κ T ⁅X,Y⁆
  have aux {A B : g} (ha : κ A = A) (hb : κ B = B) :
      weight κ T ⁅A,B⁆ ≤ 2 := weight_fixed κ T (by rw [κ.map_lie,ha,hb])
  by_cases hx : X = T
  · subst X
    have hy := two_le_weight κ T h.symm
    rw [weight_self]
    by_cases hf : κ Y = Y
    · have := aux hT hf
      omega
    rw [weight_moving κ T hT hf]
    omega
  have h₁ := two_le_weight κ T hx
  by_cases hy : Y = T
  · subst Y
    rw [weight_self]
    by_cases hf : κ X = X
    · have := aux hf hT
      omega
    rw [weight_moving κ T hT hf]
    omega
  have := two_le_weight κ T hy
  omega

variable (hT : κ T = T) (F : UniversalEnvelopingAlgebra ℂ g →ₗ[ℂ] V) (N : ℕ)
  (hl : ∀ L : List g, degree κ T L < N → F (word L) = 0)

include hT hl in
theorem exchange (P R : List g) (X Y : g)
    (h : degree κ T P + weight κ T X + weight κ T Y + degree κ T R ≤ N) :
    F (word P * ι X * ι Y * word R) = F (word P * ι Y * ι X * word R) := by
  by_cases he : X = Y
  · rw [he]
  have hz := hl (P ++ (⁅X,Y⁆ :: R)) (by
    simp only [degree_append,degree_cons]
    have := bracket_lt κ T hT he
    omega)
  rw [word_append, word_cons, LieHom.map_lie, Ring.lie_def] at hz
  simp only [sub_mul,mul_sub,map_sub,mul_assoc, sub_eq_zero] at hz
  simpa only [mul_assoc] using hz

include hT hl in
/-- A generator may be moved through any subword modulo terms of
smaller degree. -/
theorem commute (P Q R : List g) (X : g)
    (h : degree κ T P + weight κ T X + degree κ T Q + degree κ T R ≤ N) :
    F (word P * ι X * word Q * word R) = F (word P * word Q * ι X * word R) := by
  induction Q generalizing P with
  | nil => simp
  | cons Y Q ih =>
    rw [degree_cons] at h
    have he := exchange κ T hT F N hl P (Q ++ R) X Y (by rw [degree_append];omega)
    have hr := ih (P ++ [Y]) (by simp only [degree_append,degree_cons,degree_nil]; omega)
    simp only [word_append,word_cons,word_nil,mul_one,mul_assoc] at he hr ⊢
    exact he.trans hr

end ClassicalFPP.PolarRestriction
