import ClassicalFPP.SectionNineAngularCartan
import AlgebraicFPP.InductionInStages
import ClassicalFPP.SectionNineRange
import ClassicalFPP.NegativeRoot

/-! The outer cut on the derived group in Proposition 9.2.
Both the character and the angular grading permit a common central shift. -/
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

/-- The existence of an outer cut contradicts absence of a proper
weakly good realization, including on the walls of the first induction. -/
theorem realization (hX : Simple X) (hi : GoodRangeSimple (P := P) ha)
    (hs : OuterStages ha X C F.H₀ F.parameter) {z : ι → ℝ} (h : D.Outer z) :
    HasProperWeaklyGood ha X := by
  obtain ⟨H,T,s,hT,hH⟩ := F.compact z h.compact h.residual
  have he (α : C.h.root) (i j : ι) (hα : C.rootSystem.root α = F.e i - F.e j) :
      α.val H = ((z i : ℂ) - z j) := by
    change C.rootSystem.root α H = _
    rw [hα,LinearMap.sub_apply,hH,hH,add_sub_add_right_eq_sub]
  apply realization_of_outer ha X C F.H₀ F.parameter hX hi hs H ⟨T,hT⟩
  · intro α
    obtain ⟨i,j,_,hr⟩ := F.roots α
    rw [he α i j hr]
    simp
  · intro α h₀
    obtain ⟨i,j,_,hr⟩ := F.roots α
    change 0 ≤ (C.rootSystem.root α F.H₀).re at h₀
    rw [hr,LinearMap.sub_apply,Complex.sub_re,F.grades,F.grades] at h₀
    rw [he α i j hr,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
    exact sub_nonneg.mpr (h.contains i j (by linarith))
  · obtain ⟨i,j,hij⟩ := h.proper
    obtain ⟨α,hr⟩ := F.differences j i (fun e ↦ hij.ne (congrArg z e))
    apply SectionSix.negative_root_proper C H α
    rw [he α j i hr,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
    exact sub_neg.mpr hij
  intro α hα
  obtain ⟨i,j,hij,hr⟩ := F.roots α
  rw [he α i j hr,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re] at hα
  rw [F.parameter_coroot α i j hij hr,Complex.sub_re,F.exponents,F.exponents]
  linarith [h.positive i j (sub_pos.mp hα)]

theorem violating {m : ℕ} {Λ a : Fin (m+1) → ℝ} {D : SpectralData Λ a κ}
    (F : Angular P C D) (hX : Simple X) (hi : GoodRangeSimple (P := P) ha)
    (hs : OuterStages ha X C F.H₀ F.parameter) (hno : ¬ HasProperWeaklyGood ha X)
    (hΛ : Antitone Λ) (i : Fin m) (hgap : 1 < Λ i.castSucc - Λ i.succ) :
    ∃ k, ∃ j : Fin (D.factor k).n, (D.factor k).kind.dimension <
      (D.factor k).ν j.castSucc - (D.factor k).ν j.succ :=
  D.violating hΛ i hgap fun _ ho ↦ hno (F.realization ha X hX hi hs ho)

end Angular
end ClassicalFPP.SectionNine
