import AlgebraicFPP.CompactCochainGeneration
import AlgebraicFPP.GradedCoefficientContraction

/-! Compact generation at the maximal exterior grade of cohomological induction. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 2750000
set_option maxRecDepth 5400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule RationalCoinduction
namespace InductionStage.NegativeGrading
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
local notation "C" => ℂ ⊗[ℝ] A
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "Res" => P.compactRestrictionFunctor
variable [FiniteDimensional ℂ g] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : InductionStage P B} (a : Q.NegativeGrading) (d : ℕ)
local notation "hC" => R.separates
local notation "dp" => R.adjoint_differential
local notation "E" => envelopingPBWPair P R.preservesBracket hC dp d
local notation "Eₖ" => (Res).obj E
variable (U : Representations.{0} Q.parabolicPair)
local notation "Y" => Q.coinduction.obj U
local notation "ε" => inducingEvaluation Q.parabolic U Q.ambientPresentation.preservesBracket
local notation "j" => envelopingPBWEmbedding P R.preservesBracket hC dp d
local notation "ρ" => (UniversalEnvelopingAlgebra.lift ℂ (Y).action).toLinearMap.comp j
local notation:max "Eᶜ" n:arg => ⋀[ℂ]^n Q.compactDirections
local notation:max "Bᶜ" τ:arg => corestrictRationalComodule Q.compact.coordinate.toCoalgHom (τ).action
local notation:max "τact" τ:arg => RationalComodule.lieAction (B := B) (Fin (τ).dim → ℂ)

/-- The evaluation criterion on the two highest compact grading lines.
The operator must act nontrivially on coefficients of the prescribed
tangent character. -/
theorem generates_of_contraction
    (n : ℕ) (τ σ : CompactType A) (s r t t' : ℂ)
    (hs : ∀ y, U.action a.grading y = s • y)
    (he : r+t = s) (he' : r+t' = s)
    (hc : ∀ D : AlgebraicGroupLieAlgebra ℂ B, ⁅a.tangent,D⁆ = 0)
    {u : Eᶜ n} {v : Fin τ.dim → ℂ} {v' : Fin σ.dim → ℂ}
    (hu : HighestGrade (LieCochain.exteriorAction (Q.compactGrade a.tangent) n) r u)
    (hprev : ∀ i, i + 1 = n →
      HighestGrade (LieCochain.exteriorAction (Q.compactGrade a.tangent) i) r 0)
    (hv : letI := Bᶜ τ
      HighestGrade (τact τ a.tangent) t v)
    (hv' : letI := Bᶜ σ
      HighestGrade (τact σ a.tangent) t' v')
    (b : σ.tangentObject P ⟶ tensorProduct (τ.tangentObject P) Eₖ hC)
    (hact :
      letI := Bᶜ τ
      ∀ w : (Y).V, (ε) w ≠ 0 →
        (∀ D, ∃ z : ℂ, U.action (Q.parabolicPair.inclusion D) ((ε) w) = z • (ε) w) →
        (∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x y : ℂ),
          LieCochain.exteriorAction (Q.compactGrade D) n u = x • u →
          τact τ D v = y • v →
          U.action (Q.parabolicPair.inclusion D) ((ε) w) = (x+y) • (ε) w) →
        ∀ φ : Module.Dual ℂ (Fin τ.dim → ℂ), HighestGrade.IsDual (τact τ a.tangent) t v φ →
          ∃ y : Fin σ.dim → ℂ, (ρ) (HighestGrade.contract φ (linearMap b y)) w ≠ 0) :
    τ.Generates σ (Q.induced n U) := by
  refine Q.generates_of_cochains d U n τ σ b ?_ ?_
  · intro i hi
    letI := Q.exteriorCompact i
    letI := Bᶜ σ
    have hi' : HighestGrade (RationalComodule.lieAction (B := B) (Eᶜ i) a.tangent) r 0 := by
      rw [Q.exteriorCompact_action]
      exact hprev i hi
    exact a.zero_of_absent_grade U s hs hi' hv' he' rfl
  letI := Q.exteriorCompact n
  letI := Bᶜ τ
  letI := tensor ℂ B (Eᶜ n) (Fin τ.dim → ℂ)
  letI := (Y).coaction
  intro z hz
  have hu' : HighestGrade (RationalComodule.lieAction (B := B) (Eᶜ n) a.tangent) r u := by
    rw [Q.exteriorCompact_action]
    exact hu
  obtain ⟨hn,⟨φ,hφ,hf⟩,hw⟩ := a.highest_coefficient U s hs hu' hv he z hz
  let w := z (u ⊗ₜ[ℂ] v)
  have hc' (D : AlgebraicGroupLieAlgebra ℂ B) :
      ∃ c : ℂ, U.action (Q.parabolicPair.inclusion D) ((ε) w) = c • (ε) w := by
    obtain ⟨x,hx⟩ := HighestGrade.scalar_of_central
      (RationalComodule.lieAction (B := B) (Eᶜ n)) hu' D (hc D)
    obtain ⟨y,hy⟩ := HighestGrade.scalar_of_central (τact τ) hv D (hc D)
    exact ⟨x+y,hw D x y hx hy⟩
  have hd (D : AlgebraicGroupLieAlgebra ℂ B) (x y : ℂ)
      (hx : LieCochain.exteriorAction (Q.compactGrade D) n u = x • u)
      (hy : τact τ D v = y • v) :
      U.action (Q.parabolicPair.inclusion D) ((ε) w) = (x+y) • (ε) w := by
    apply hw D x y _ hy
    rw [Q.exteriorCompact_action]
    exact hx
  obtain ⟨y,hy⟩ := hact w hn hc' hd φ hφ
  refine ⟨u,y,fun h ↦ hy ?_⟩
  let f := z.toLinearMap.comp (TensorProduct.mk ℂ (Eᶜ n) (Fin τ.dim → ℂ) u)
  exact (HighestGrade.contract_evaluation (v := v) (ρ) f φ hf (linearMap b y)).symm.trans h

end InductionStage.NegativeGrading

end ClassicalFPP
