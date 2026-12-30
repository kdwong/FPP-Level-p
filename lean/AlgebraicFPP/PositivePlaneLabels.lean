import AlgebraicFPP.OrthogonalSiteInterval
import AlgebraicFPP.Symplectic.RowInvolution

/-! Labelling the positive orthogonal content fibres by translated Section 5 rows. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SymplecticSum ClassicalFPP.SectionFive
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace ClassicalFPP.SectionSix.PositivePlane

variable {a b : ℕ} (α : SectionSix.Weight a) (β : SectionSix.Weight b) (ε δ : ℕ) (t : ℝ)

def raised {a : ℕ} (α : SectionSix.Weight a) (ε : ℕ) : SectionSix.Weight a :=
  fun i ↦ α i + ε

def offset (ε δ : ℕ) (t : ℝ) : ℝ := 1 + ((ε : ℝ) + δ) / 2 - t

def correction (ε δ : ℕ) (t : ℝ) : ℝ := t - ε - δ

local notation "α₁" => raised α ε
local notation "β₁" => raised β δ
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "C₁" => Rows.labels (α₁) (β₁)
local notation "u₁" => offset ε δ t
local notation "r₁" => correction ε δ t
local notation "Ix" => Fin a ⊕ Fin b

theorem raised_anti (h : Antitone α) : Antitone (α₁) :=
  fun _ _ hij ↦ Nat.add_le_add_right (h hij) ε

theorem raised_site (i : Fin a) :
    SectionFive.site (α₁) i = SectionSix.site α ε i + 2 := by
  have := i.isLt
  unfold SectionFive.site SectionSix.site raised
  omega

theorem raised_sites :
    SectionFive.sites (α₁) (β₁) = (SectionSix.sites α β ε δ).map (· + 2) := by
  have h {a : ℕ} (γ : SectionSix.Weight a) (e : ℕ) :
      SectionFive.rowSites (raised γ e) = (SectionSix.rowSites γ e).map (· + 2) := by
    rw [SectionFive.rowSites,SectionSix.rowSites,Multiset.map_map]
    exact congrArg (fun f : Fin a → ℕ ↦ Finset.univ.val.map f) (funext (raised_site γ e))
  rw [SectionFive.sites,SectionSix.sites,h,h,Multiset.map_add]

theorem translated_content (S : Multiset ℕ) (B : ℕ) :
    SectionFive.content (S.map (· + 2)) (B+2) =
      rawContent S (((ε : ℝ) + δ) / 2 - t) B + (u₁) := by
  have hf : Function.Injective (fun i : ℕ ↦ i+2) := fun _ _ h ↦ Nat.add_right_cancel h
  have hc : (S.map (· + 2)).count (B+2) = S.count B :=
    Multiset.count_map_eq_count' _ S hf B
  have hl : ((S.map (· + 2)).filter (· < B+2)).card = (S.filter (· < B)).card := by
    simp only [Multiset.filter_map,Multiset.card_map,Function.comp_apply,add_lt_add_iff_right]
  rw [SectionFive.content,hl,hc,rawContent,offset]
  push_cast
  ring

theorem translation (i : Ix) :
    (C₀) i = max 0 ((C₁) i - (u₁)) := by
  have h : Sum.elim (SectionFive.site (α₁)) (SectionFive.site (β₁)) i =
      planeSite α β ε δ i + 2 := by
    cases i with
    | inl k => exact raised_site α ε k
    | inr k => exact raised_site β δ k
  rw [compactPlaneContent_eq,SectionSix.content,Rows.labels,raised_sites,h,
    translated_content ε δ t,add_sub_cancel_right]

variable {x : ℝ}
theorem lt_iff (hx : 0 < x) (i : Ix) :
    (C₀) i < x ↔ (C₁) i < x + (u₁) := by
  rw [translation,max_lt_iff,and_iff_right hx,sub_lt_iff_lt_add]

theorem eq_iff (hx : 0 < x) (i : Ix) :
    (C₀) i = x ↔ (C₁) i = x + (u₁) := by
  rw [translation,← sub_eq_iff_eq_add]
  constructor
  · intro h
    by_cases hh : 0 ≤ (C₁) i - (u₁)
    · rwa [max_eq_right hh] at h
    rw [max_eq_left (le_of_not_ge hh)] at h
    exact (hx.ne h).elim
  intro h
  rw [h,max_eq_right hx.le]

end ClassicalFPP.SectionSix.PositivePlane
