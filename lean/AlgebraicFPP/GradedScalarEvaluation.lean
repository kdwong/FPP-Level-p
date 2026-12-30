import AlgebraicFPP.CompactGradedGeneration
import AlgebraicFPP.InductionStageScalarOnType

/-! Scalar evaluation on the highest compact line. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups WithConv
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
  {Q : InductionStage P B} (a : Q.NegativeGrading)
local notation "hC" => R.separates
local notation "dp" => R.adjoint_differential
variable (U : Representations.{0} Q.parabolicPair)
local notation "Y" => Q.coinduction.obj U
local notation "ε" => inducingEvaluation Q.parabolic U Q.ambientPresentation.preservesBracket
local notation:max "Eᶜ" n:arg => ⋀[ℂ]^n Q.compactDirections
local notation:max "Bᶜ" τ:arg => corestrictRationalComodule Q.compact.coordinate.toCoalgHom (τ).action
local notation:max "τact" τ:arg => RationalComodule.lieAction (B := B) (Fin (τ).dim → ℂ)

/-- Return scalars detected at an initial vector. Neither the vector nor
the dual functional depends on the intermediate type or operator. -/
theorem graded_scalar_evaluation
    (n : ℕ) (τ : CompactType A) (s r t : ℂ)
    (hs : ∀ y, U.action a.grading y = s • y)
    (he : r+t = s)
    (hc : ∀ D : AlgebraicGroupLieAlgebra ℂ B, ⁅a.tangent,D⁆ = 0)
    {u : Eᶜ n} {v : Fin τ.dim → ℂ}
    (hu : HighestGrade (LieCochain.exteriorAction (Q.compactGrade a.tangent) n) r u)
    (hprev : ∀ i, i + 1 = n →
      HighestGrade (LieCochain.exteriorAction (Q.compactGrade a.tangent) i) r 0)
    (hv : letI := Bᶜ τ
      HighestGrade (τact τ a.tangent) t v)
    (f : τ.tangentObject P ⟶ (Res).obj (Q.induced n U)) (hf : f ≠ 0) :
    letI := Bᶜ τ
    ∃ w : (Y).V, (Y).action (Q.ambientPair.inclusion a.tangent) w = s • w ∧
      (ε) w ≠ 0 ∧
      (∀ D, ∃ z : ℂ, U.action (Q.parabolicPair.inclusion D) ((ε) w) = z • (ε) w) ∧
      (∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x y : ℂ),
        LieCochain.exteriorAction (Q.compactGrade D) n u = x • u →
        τact τ D v = y • v →
        U.action (Q.parabolicPair.inclusion D) ((ε) w) = (x+y) • (ε) w) ∧
      ∃ φ : Module.Dual ℂ (Fin τ.dim → ℂ), HighestGrade.IsDual (τact τ a.tangent) t v φ ∧
        Q.ScalarEvaluation (Y) n τ f (φ.smulRight w) := by
  have hp : ∀ i, i + 1 = n →
      letI := Q.exteriorCompact i
      letI := Bᶜ τ
      letI := tensor ℂ B (Eᶜ i) (Fin τ.dim → ℂ)
      letI := (Y).coaction
      ∀ z : Hom ℂ B ((Eᶜ i) ⊗[ℂ] (Fin τ.dim → ℂ)) (Y).V, z = 0 := by
    intro i hi
    letI := Q.exteriorCompact i
    letI := Bᶜ τ
    have hi' : HighestGrade (RationalComodule.lieAction (B := B) (Eᶜ i) a.tangent) r 0 := by
      rw [Q.exteriorCompact_action]
      exact hprev i hi
    exact a.zero_of_absent_grade U s hs hi' hv he rfl
  letI := Q.exteriorCompact n
  letI := Bᶜ τ
  letI := tensor ℂ B (Eᶜ n) (Fin τ.dim → ℂ)
  letI := (Y).coaction
  obtain ⟨z,hz,hz'⟩ := Q.scalar_on_type (Y) n τ hp f hf
  have hu' : HighestGrade (RationalComodule.lieAction (B := B) (Eᶜ n) a.tangent) r u := by
    rw [Q.exteriorCompact_action]
    exact hu
  obtain ⟨hn,⟨φ,hφ,hf⟩,hw⟩ := a.highest_coefficient U s hs hu' hv he z hz
  let w := z (u ⊗ₜ[ℂ] v)
  have hc' (D : AlgebraicGroupLieAlgebra ℂ B) :
      ∃ c : ℂ, U.action (Q.parabolicPair.inclusion D) ((ε) w) = c • (ε) w := by
    obtain ⟨x,hx⟩ := HighestGrade.scalar_of_central (V := Eᶜ n)
      (l := AlgebraicGroupLieAlgebra ℂ B) (H := a.tangent) (s := r) (v := u)
      (RationalComodule.lieAction (B := B) (Eᶜ n)) hu' D (hc D)
    obtain ⟨y,hy⟩ := HighestGrade.scalar_of_central (V := Fin τ.dim → ℂ)
      (l := AlgebraicGroupLieAlgebra ℂ B) (H := a.tangent) (s := t) (v := v) (τact τ) hv D (hc D)
    exact ⟨x+y,hw D x y hx hy⟩
  have hd (D : AlgebraicGroupLieAlgebra ℂ B) (x y : ℂ)
      (hx : LieCochain.exteriorAction (Q.compactGrade D) n u = x • u)
      (hy : τact τ D v = y • v) :
      U.action (Q.parabolicPair.inclusion D) ((ε) w) = (x+y) • (ε) w := by
    apply hw D x y _ hy
    rw [Q.exteriorCompact_action]
    exact hx
  have ht := HighestGrade.compact_tensor hu' hv
  rw [he] at ht
  have hg : (Y).action (Q.ambientPair.inclusion a.tangent) w = s • w :=
    (LinearMap.congr_fun ((Y).differential a.tangent) w).trans
      ((differential_natural a.tangent z (u ⊗ₜ[ℂ] v)).trans
        ((congrArg z ht.1).trans (map_smul z _ _)))
  refine ⟨w,hg,hn,hc',hd,φ,hφ,?_⟩
  have hl : z.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ u = φ.smulRight w := LinearMap.ext hf
  rw [← hl]
  exact hz' u

end InductionStage.NegativeGrading

end ClassicalFPP
