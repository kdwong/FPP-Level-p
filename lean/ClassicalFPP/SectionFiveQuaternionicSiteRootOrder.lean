import ClassicalFPP.SectionFiveQuaternionicRootHalfSum
import ClassicalFPP.SectionFiveProjection

/-! Comparison of the original root orders defined by sites and contents. -/

noncomputable section

set_option maxHeartbeats 400000
set_option autoImplicit false

open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "H" => quaternionicFullCartan ε hε

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification

/-- The two shifted rows, in their original quaternionic coordinate order. -/
def quaternionicSiteCoordinates (α : Weight p) (β : Weight q) : Idx → ℝ :=
  fun i ↦ ((Sum.elim (site α) (site β) i : ℕ) : ℝ)

private theorem signedWeight_parameter (a : Idx → ℝ) (s : Idx ⊕ Idx) :
    (signedCoordinateVector (originalQuaternionicFullWeightBasis p q) s
      (quaternionicFullCartanParameter ε hε a)).re = Sum.elim a (fun i ↦ -a i) s := by
  cases s <;> simp only [signedCoordinateVector,
    Sum.elim_inl, Sum.elim_inr, originalQuaternionicFullWeightBasis_parameter,
    LinearMap.neg_apply, Complex.neg_re, Complex.ofReal_re]

/-- The site parabolic is contained in the content parabolic, root by root. -/
theorem quaternionicSite_nonnegative_implies_content_nonnegative
    {α : Weight p} {β : Weight q} (hα : Antitone α) (hβ : Antitone β)
    (γ : (H).root)
    (hγ : 0 ≤ (γ.val (quaternionicFullCartanParameter ε hε
      (quaternionicSiteCoordinates α β))).re) :
    0 ≤ (γ.val (quaternionicFullCartanParameter ε hε
      (quaternionicContentCoordinates α β))).re := by
  classical
  let s : Idx → ℕ := Sum.elim (site α) (site β)
  have hmem (i : Idx) : s i ∈ sites α β := by
    rw [← enumeration_sites α β finSumFinEquiv.symm]
    exact Multiset.mem_map.mpr ⟨finSumFinEquiv i,
      Finset.mem_val.mpr (Finset.mem_univ _), by simp [s]⟩
  have hmono (i j : Idx)
      (hij : quaternionicSiteCoordinates α β i ≤ quaternionicSiteCoordinates α β j) :
      quaternionicContentCoordinates α β i ≤ quaternionicContentCoordinates α β j := by
    apply content_monotone_on_sites hα hβ (hmem i) (hmem j)
    change (s i : ℝ) ≤ (s j : ℝ) at hij
    exact_mod_cast hij
  have hpos (i : Idx) : 0 < quaternionicSiteCoordinates α β i := by
    have hn : 0 < s i := by
      cases i with
      | inl i => have hi := i.isLt; dsimp [s, site]; omega
      | inr i => have hi := i.isLt; dsimp [s, site]; omega
    change (0 : ℝ) < (s i : ℝ)
    exact_mod_cast hn
  have hx : γ.val.toLinear ∈ symplecticCoordinateRoots
      (originalQuaternionicFullWeightBasis p q) := by
    rw [← originalQuaternionicFull_rootSystem_range]
    exact ⟨γ, rfl⟩
  obtain ⟨u, v, _, hroot⟩ := hx
  have heval (a : Idx → ℝ) :
      (γ.val (quaternionicFullCartanParameter ε hε a)).re =
        Sum.elim a (fun i ↦ -a i) u - Sum.elim a (fun i ↦ -a i) v := by
    have hh := congrArg Complex.re
      (LinearMap.congr_fun hroot (quaternionicFullCartanParameter ε hε a))
    simpa only [Weight.toLinear_apply, LinearMap.sub_apply, Complex.sub_re,
      signedWeight_parameter] using hh
  rw [heval] at hγ ⊢
  rcases u with u | u <;> rcases v with v | v <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at hγ ⊢
  · exact sub_nonneg.mpr (hmono v u (sub_nonneg.mp hγ))
  · linarith [quaternionicContentCoordinates_pos hα hβ u,
      quaternionicContentCoordinates_pos hα hβ v]
  · linarith [hpos u, hpos v]
  · have hc := hmono u v (by linarith)
    linarith

end ClassicalFPP.SectionFive
