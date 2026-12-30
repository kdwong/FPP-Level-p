import AlgebraicFPP.Symplectic.PolarMonomials

/-! The infinitesimal invariance equation on the distinguished element. -/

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

variable (hT : κ T = T) (F : UniversalEnvelopingAlgebra ℂ g →ₗ[ℂ] V) (N : ℕ)
  (hl : ∀ L : List g, degree κ T L < N → F (word L) = 0)

include hT hl in
private theorem exchange_ends (P R : List g) (B : g)
    (h : 3 + degree κ T P + 1 + degree κ T R ≤ N) :
    F (ι T * word P * ι B * word R) = F (ι B * word P * ι T * word R) := by
  have hb := weight_le κ T B
  have h₁ := commute κ T hT F N hl [] (T :: P) R B (by simp only [degree_nil,degree_cons,weight_self]; omega)
  have h₂ := commute κ T hT F N hl [B] P R T (by simp only [degree_nil,degree_cons,weight_self]; omega)
  simp only [word_cons,word_nil,mul_one,one_mul,mul_assoc] at h₁ h₂ ⊢
  exact h₁.symm.trans h₂

include hT hl in
/-- Modulo lower terms, only the occurrences of T contribute to
the bracket. All such terms have the same image under F. -/
theorem bracket_multiple (Y : g) (P R : List g)
    (h : 3 + degree κ T P + degree κ T R ≤ N) :
    ∃ m : ℕ, F (ι T * word P * ⁅ι Y,word R⁆) =
      (m : ℂ) • F (ι ⁅Y,T⁆ * word P * word R) := by
  induction R generalizing P with
  | nil =>
    refine ⟨0,?_⟩
    simp [Ring.lie_def]
  | cons X R ih =>
    rw [degree_cons] at h
    obtain ⟨m,hm⟩ := ih (P ++ [X]) (by simp only [degree_append,degree_cons,degree_nil];omega)
    have he : ⁅ι Y,ι X * word R⁆ = ι ⁅Y,X⁆ * word R + ι X * ⁅ι Y,word R⁆ := by
      rw [LieHom.map_lie]
      simp only [Ring.lie_def,sub_mul,mul_sub,mul_assoc]
      abel
    simp only [word_append,word_cons,word_nil,mul_one,mul_assoc] at hm
    simp only [word_cons,he,mul_add,map_add,mul_assoc]
    by_cases hx : X = T
    · subst X
      rw [weight_self] at h
      have hu := exchange_ends κ T hT F N hl P R ⁅Y,T⁆ (by omega)
      simp only [mul_assoc] at hu
      refine ⟨m+1,?_⟩
      rw [hm,hu,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_comm]
    · have hz := hl (T :: (P ++ (⁅Y,X⁆ :: R))) (by
        simp only [degree_cons,degree_append,weight_self]
        have := two_le_weight κ T hx
        have := weight_le κ T ⁅Y,X⁆
        omega)
      simp only [word_cons,word_append,mul_assoc] at hz
      refine ⟨m,?_⟩
      rw [hz,zero_add,hm]

include hT hl in
theorem kills_orbit (Y : g) (hc : ∀ u, F ⁅ι Y,u⁆ = 0) (L : List g)
    (h : 3 + degree κ T L ≤ N) : F (ι ⁅Y,T⁆ * word L) = 0 := by
  obtain ⟨m,hm⟩ := bracket_multiple κ T hT F N hl Y [] L (by simp only [degree_nil];omega)
  simp only [word_nil,mul_one] at hm
  have he : ⁅ι Y,ι T * word L⁆ = ι ⁅Y,T⁆ * word L + ι T * ⁅ι Y,word L⁆ := by
    rw [LieHom.map_lie]
    simp only [Ring.lie_def,sub_mul,mul_sub,mul_assoc]
    abel
  have hz := hc (ι T * word L)
  rw [he,map_add,hm] at hz
  have hu : ((1 : ℂ) + m) • F (ι ⁅Y,T⁆ * word L) = 0 := by
    rw [add_smul,one_smul]
    exact hz
  have hn : (1 : ℂ) + m ≠ 0 := by
    exact_mod_cast (by omega : 1 + m ≠ 0)
  exact (smul_eq_zero.mp hu).resolve_left hn

end ClassicalFPP.PolarRestriction
