import SharedGK.Modules.Basic
import ClassicalFPP.SectionNineAngular

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra LieModule
open Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open ABPTV RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀}
  {ι κ : Type} [Fintype ι] {Λ a : ι → ℝ}
local notation "𝔤" => ℂ ⊗[ℝ] g₀


namespace Angular
variable {C : PositiveCartan (ℂ ⊗[ℝ] g₀)} {D : SpectralData Λ a κ} (F : Angular P C D)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (X : HC.{0} (ambient P ha))


/-- The entries in (25) may be listed in any order, and a common scalar
shift has no effect on adjacent differences. A strict gap in a decreasing
arrangement yields either a proper weakly good realization on the derived
group or a violation of the spherical bound in a single factor. -/
theorem alternative_of_decreasing {m : ℕ} (Λ₀ : Fin (m+1) → ℝ)
    (e : Fin (m+1) ≃ ι) (c : ℝ) (he : ∀ i, Λ₀ i = Λ (e i) + c)
    (hX : Simple X) (hi : GoodRangeSimple (P := P) ha)
    (hs : OuterStages ha X C F.H₀ F.parameter)
    (hΛ : Antitone Λ₀) (i : Fin m) (hgap : 1 < Λ₀ i.castSucc - Λ₀ i.succ) :
    HasProperWeaklyGood ha X ∨
      ∃ k, ∃ j : Fin (D.factor k).n, (D.factor k).kind.dimension <
        (D.factor k).ν j.castSucc - (D.factor k).ν j.succ := by
  rw [he, he, add_sub_add_right_eq_sub] at hgap
  have hem (j : ι) : Λ j ≤ Λ (e i.succ) ∨ Λ (e i.castSucc) ≤ Λ j := by
    obtain ⟨b,rfl⟩ := e.surjective j
    rcases le_or_gt b i.castSucc with h | h
    · have h' := hΛ h
      rw [he,he,add_le_add_iff_right] at h'
      exact .inr h'
    · have h' := hΛ (Fin.castSucc_lt_iff_succ_le.mp h)
      rw [he,he,add_le_add_iff_right] at h'
      exact .inl h'
  obtain ⟨G⟩ := exists_gap zero_le_one D.symmetric hgap ⟨_,rfl⟩ ⟨_,rfl⟩ hem
  by_cases hb : ∀ k, (D.factor k).Bounded
  · exact .inl (F.realization ha X hX hi hs (D.outer G hb))
  right
  by_contra! h
  exact hb h

end Angular
end ClassicalFPP.SectionNine
