import ClassicalFPP.SphericalActiveTotalProjection
import ClassicalFPP.SphericalActiveParabolic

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


variable (ρ : Matrix T T ℂ → Matrix T T ℂ)

/-- Skewness with respect to the bilinear form on an individual block. -/
def Skew (X : Full) : Prop := ∀ j k, ρ (entry X j k) = - entry X k j

/-- The unique skew matrix with vanishing diagonal blocks and prescribed
strict lower blocks. -/
def skewPart (X : Full) : Full :=
  Matrix.of fun a b ↦ if a.1 < b.1 then -(ρ (entry X b.1 a.1)) a.2 b.2
    else if b.1 < a.1 then X a b else 0

theorem skewPart_entry (X : Full) (j k : I) :
    entry (skewPart ρ X) j k =
    if j < k then -(ρ (entry X k j)) else if k < j then entry X j k else 0 := by
  ext x y
  by_cases h : j < k
  · simp [entry,skewPart,h]
  by_cases h' : k < j <;> simp [entry,skewPart,h,h']

theorem skewPart_skew (h₀ : ρ 0 = 0) (hn : ∀ X, ρ (-X) = -ρ X)
    (hi : Function.Involutive ρ) (X : Full) : Skew ρ (skewPart ρ X) := by
  intro j k
  rw [skewPart_entry,skewPart_entry]
  rcases lt_trichotomy j k with h|rfl|h
  · simp [h,not_lt_of_ge h.le,hn,hi _]
  · simp [h₀]
  · simp [h,not_lt_of_ge h.le]

theorem skewPart_upper (X : Full) : X - skewPart ρ X ∈ triangular n T := by
  intro a b h
  have h' := lt_of_not_ge h
  simp [skewPart,h',not_lt_of_ge h'.le]

theorem skewPart_diagonal (X : Full) :
    diagonal (X - skewPart ρ X) = diagonal X := by
  funext j
  change (∑ t : T, (X - skewPart ρ X) (j,t) (j,t)) / (Fintype.card T : ℂ) = _
  simp only [Matrix.sub_apply,skewPart,Matrix.of_apply,lt_self_iff_false,if_false,sub_zero]
  rfl

theorem entry_star (X : Full) (j k : I) :
    entry (Xᴴ) j k = (entry X k j)ᴴ := rfl

theorem Skew.star (hstar : ∀ X, ρ Xᴴ = (ρ X)ᴴ)
    {X : Full} (hX : Skew ρ X) : Skew ρ (Xᴴ) := by
  intro j k
  rw [entry_star,entry_star,hstar,hX k j,conjTranspose_neg]

theorem Skew.star_upper (h₀ : ρ 0 = 0) {X : Full} (hX : Skew ρ X)
    (hu : X ∈ triangular n T) : Xᴴ ∈ triangular n T := by
  rintro ⟨j,x⟩ ⟨k,y⟩ h
  have h₁ : entry X j k = 0 := by
    ext a b
    exact hu (j,a) (k,b) h
  have h₂ := hX j k
  rw [h₁,h₀,eq_comm,neg_eq_zero] at h₂
  change Star.star (entry X k j y x) = 0
  rw [h₂,Matrix.zero_apply,star_zero]
end ClassicalFPP.SectionNine.ActiveBlock
