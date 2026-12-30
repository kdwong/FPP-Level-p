import ClassicalFPP.SectionNineAngular
import ClassicalFPP.SimpleViolation

/-! Type A in arbitrary coordinates, including singular infinitesimal
characters. No sorting of the entries of the inducing parameter is needed. -/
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

namespace Angular
variable {C : PositiveCartan (ℂ ⊗[ℝ] g₀)} {D : SpectralData Λ a κ} (F : Angular P C D)

theorem difference (α : C.h.root) (i j : ι) (hij : i ≠ j)
    (hr : C.rootSystem.root α = F.e i - F.e j) :
    (C.rootSystem.coroot' α F.parameter).re = Λ i - Λ j := by
  rw [F.parameter_coroot α i j hij hr,Complex.sub_re,F.exponents,F.exponents,
    add_sub_add_right_eq_sub]

/-- A simple violation cannot have an intermediate coordinate, since
that would decompose the simple root as a sum of two positive roots. -/
theorem gap (ξ : C.DominantRealParameter) (hout : ξ.OutsideFPP)
    (hc : C.centralCharacter F.parameter = C.centralCharacter ξ.val.val) :
    Nonempty (Gap Λ 1) := by
  obtain ⟨α,p,h⟩ := SectionSix.character_simpleViolation C ξ F.parameter hc hout
  obtain ⟨i,j,hij,hr⟩ := F.roots α
  have hw := h.width
  rw [F.difference α i j hij hr] at hw
  apply exists_gap zero_le_one D.symmetric hw ⟨_,rfl⟩ ⟨_,rfl⟩
  intro k
  by_contra! hbetween
  have hik : i ≠ k := fun he ↦ hbetween.2.ne (congrArg Λ he.symm)
  have hkj : k ≠ j := fun he ↦ hbetween.1.ne (congrArg Λ he.symm)
  obtain ⟨β,hβ⟩ := F.differences i k hik
  obtain ⟨γ,hγ⟩ := F.differences k j hkj
  apply h.simple β γ
  · rw [hr,hβ,hγ]
    abel
  · exact h.positive _ (by rw [F.difference β i k hik hβ]; exact sub_pos.mpr hbetween.2)
  exact h.positive _ (by rw [F.difference γ k j hkj hγ]; exact sub_pos.mpr hbetween.1)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (X : HC.{0} (ambient P ha))

theorem violating_of_outside (hX : Simple X) (hi : GoodRangeSimple (P := P) ha)
    (hs : OuterStages ha X C F.H₀ F.parameter) (hno : ¬ HasProperWeaklyGood ha X)
    (ξ : C.DominantRealParameter) (hout : ξ.OutsideFPP)
    (hc : C.centralCharacter F.parameter = C.centralCharacter ξ.val.val) :
    ∃ k, ∃ j : Fin (D.factor k).n, (D.factor k).kind.dimension <
      (D.factor k).ν j.castSucc - (D.factor k).ν j.succ := by
  obtain ⟨G⟩ := F.gap ξ hout hc
  by_contra! h
  exact hno (F.realization ha X hX hi hs (D.outer G h))

end Angular
end ClassicalFPP.SectionNine
