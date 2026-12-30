import AlgebraicFPP.GradedCoefficientEmbedding
import AlgebraicFPP.HighestGradeContraction

/-! Concentration of a compact tensor coefficient on the maximal line. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule Representations RationalCoinduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]
namespace InductionStage.NegativeGrading

variable [FiniteDimensional ℂ g] {I : InductionStage P B}
  (a : I.NegativeGrading) (U : Representations.{0} I.parabolicPair)
  (s : ℂ) (hs : ∀ v, U.action a.grading v = s • v)
  {E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [TauCeti.Comodule ℂ B E] [TauCeti.Comodule ℂ B V]
  {u : E} {v : V} {r t : ℂ}

local notation "Y" => I.coinduction.obj U
local notation "ε" => inducingEvaluation I.parabolic U I.ambientPresentation.preservesBracket
local notation:max "ρ" W:arg => RationalComodule.lieAction (B := B) W

include hs in
/-- A nonzero compact tensor coefficient has nonzero evaluation on
the two maximal vectors. The restriction to the first maximal vector
then factors through the highest functional on the second factor. -/
theorem highest_coefficient
    (hu : HighestGrade (ρ E a.tangent) r u)
    (hv : HighestGrade (ρ V a.tangent) t v) (he : r+t = s) :
    letI := tensor ℂ B E V
    letI := (Y).coaction
    ∀ z : Hom ℂ B (E ⊗[ℂ] V) (Y).V, z ≠ 0 →
      (ε) (z (u ⊗ₜ[ℂ] v)) ≠ 0 ∧
      (∃ φ : Module.Dual ℂ V, HighestGrade.IsDual (ρ V a.tangent) t v φ ∧
        ∀ y, z (u ⊗ₜ[ℂ] y) = φ y • z (u ⊗ₜ[ℂ] v)) ∧
      ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x y : ℂ),
        ρ E D u = x • u → ρ V D v = y • v →
        U.action (I.parabolicPair.inclusion D) ((ε) (z (u ⊗ₜ[ℂ] v))) =
          (x+y) • (ε) (z (u ⊗ₜ[ℂ] v)) := by
  letI := tensor ℂ B E V
  letI := (Y).coaction
  intro z hz
  have ht := HighestGrade.compact_tensor hu hv
  rw [he] at ht
  obtain ⟨F,hF,hε,_,hD⟩ := a.coefficient_embedding_eval U s hs ht
  have h₀ : (ε) (z (u ⊗ₜ[ℂ] v)) ≠ 0 :=
    fun h ↦ hz (hF ((hε z).trans (h.trans (map_zero F).symm)))
  have hmul (D : AlgebraicGroupLieAlgebra ℂ B) (x y : ℂ) (w : V)
      (hx : ρ E D u = x • u) (hy : ρ V D w = y • w) :
      ρ (E ⊗[ℂ] V) D (u ⊗ₜ[ℂ] w) = (x+y) • (u ⊗ₜ[ℂ] w) := by
    change coactComponent (tangentFunctional B D) (u ⊗ₜ[ℂ] w) = _
    rw [differential_tensor D]
    change ρ E D u ⊗ₜ[ℂ] w + u ⊗ₜ[ℂ] ρ V D w = _
    rw [hx,hy]
    simp only [TensorProduct.smul_tmul',TensorProduct.tmul_smul,add_smul]
  refine ⟨h₀,?_,?_⟩
  · let f := z.toLinearMap.comp (TensorProduct.mk ℂ E V u)
    have hn : f v ≠ 0 := fun h ↦ h₀ ((congrArg (ε) h).trans (map_zero _))
    apply hv.factor f hn
    intro b hb y hy
    have hlt : (r+b).re < s.re := by
      rw [← he,Complex.add_re,Complex.add_re]
      exact add_lt_add_of_le_of_lt le_rfl hb
    have hh := hmul a.tangent r b y hu.1 hy
    apply a.vanishing_below U s hs hlt
    exact (LinearMap.congr_fun ((Y).differential a.tangent) (f y)).trans
      ((differential_natural a.tangent z (u ⊗ₜ[ℂ] y)).trans
        ((congrArg z hh).trans (map_smul z _ _)))
  · intro D x y hx hy
    rw [← hε z]
    exact hD D (x+y) (hmul D x y v hx hy) z

include hs in
/-- If the top exterior grade is absent, no compact tensor coefficient
can occur at the boundary of the grading inequality. -/
theorem zero_of_absent_grade
    (hu : HighestGrade (ρ E a.tangent) r u)
    (hv : HighestGrade (ρ V a.tangent) t v) (he : r+t = s) (h₀ : u = 0) :
    letI := tensor ℂ B E V
    letI := (Y).coaction
    ∀ z : Hom ℂ B (E ⊗[ℂ] V) (Y).V, z = 0 := by
  letI := tensor ℂ B E V
  letI := (Y).coaction
  intro z
  by_contra hz
  apply (a.highest_coefficient U s hs hu hv he z hz).1
  rw [h₀,TensorProduct.zero_tmul,map_zero,map_zero]

end InductionStage.NegativeGrading

end ClassicalFPP
