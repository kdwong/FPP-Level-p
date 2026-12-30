import SharedGK.Modules.Basic
import AlgebraicFPP.ProductKillingNorm
import AlgebraicFPP.FiniteProduct
import AlgebraicFPP.CoveringChoices

/-! The compact Cartans of the simple factors may be normalized independently. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule

namespace ProductFactor

variable (F G : ProductFactor)

/-- Choose a common Killing normalization without altering either pair
or the system of positive roots of the complexified product. -/
theorem product_killing_assertion (E : CompactWeightData G.P)
    (hF : F.D.HasKillingNorm) (hG : E.HasKillingNorm)
    (f : FirstLevelAssertion F.K.linearlyReductive F.D F.C)
    (g : FirstLevelAssertion G.K.linearlyReductive E G.C) :
    let M := F.product G (one_pos : (0 : ℝ) < 1) one_pos
    ∃ D : CompactWeightData M.P, D.HasKillingNorm ∧
      FirstLevelAssertion M.K.linearlyReductive D M.C := by
  intro M
  letI := product_killing F G
  letI := product_finite_type F.A G.A
  letI := ambientPresentation F.P F.K.linearlyReductive
  letI := ambientPresentation G.P G.K.linearlyReductive
  obtain ⟨a,b,ha,hb,hD⟩ := product_killing_norm F.D E hF hG
  refine ⟨productCompactWeightData F.D E ha hb,hD,?_⟩
  exact firstLevel_product F.D E F.C G.C F.K G.K ha hb F.K.linearlyReductive
    G.K.linearlyReductive (F.K.product G.K).linearlyReductive F.adjoint G.adjoint f g

/-- The first-level assertion holds with a Killing norm on every
nonempty finite product of factors satisfying the assertion. -/
theorem finite_product_killing_assertion (L : List ProductFactor)
    (h : ∀ M ∈ F :: L, M.D.HasKillingNorm ∧
      FirstLevelAssertion M.K.linearlyReductive M.D M.C) :
    let M := finiteProduct F L
    ∃ D : CompactWeightData M.P, D.HasKillingNorm ∧
      FirstLevelAssertion M.K.linearlyReductive D M.C := by
  induction L generalizing F with
  | nil => exact ⟨F.D,h F (by simp)⟩
  | cons G L ih =>
    obtain ⟨hF,f⟩ := h F (by simp)
    obtain ⟨E,hE,g⟩ := ih G (fun M hM ↦ h M (List.mem_cons_of_mem _ hM))
    exact F.product_killing_assertion (finiteProduct G L) E hF hE f g

end ProductFactor

/-- Corollary 10.2 with arbitrary positive Cartans on the quotient.
There is no requirement that the chosen positive systems coincide
under pullback, or that the factor norms have the same scale. -/
theorem corollary102_of_killing (F : ProductFactor) (L : List ProductFactor)
    (h : ∀ M ∈ F :: L, M.D.HasKillingNorm ∧
      FirstLevelAssertion M.K.linearlyReductive M.D M.C)
    {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) :
    let M := ProductFactor.finiteProduct F L
    ∀ (P : CartanPair A M.g) (p : Inflation A M.A)
      (_ : SectionTen.CentralQuotient (p.compact ha M.K.linearlyReductive P)),
      p.upstairs P = M.P → P.CompactOrbits →
      ∀ D : CompactWeightData P, D.HasKillingNorm →
      ∀ C : PositiveCartan (ℂ ⊗[ℝ] M.g), FirstLevelAssertion ha D C := by
  intro M P p c e hP D hD C
  have hM : ∃ E : CompactWeightData (p.upstairs P), E.HasKillingNorm ∧
      FirstLevelAssertion M.K.linearlyReductive E M.C := by
    rw [e]
    exact F.finite_product_killing_assertion L h
  obtain ⟨E,hE,hu⟩ := hM
  exact p.firstLevelAssertion_of_cover ha M.K.linearlyReductive c hE hu hP D hD C

end ClassicalFPP.ABPTV
