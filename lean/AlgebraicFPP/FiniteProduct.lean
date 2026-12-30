import AlgebraicFPP.Corollary102
import AlgebraicFPP.Lemma101

/-! Corollary 10.2 for any finite number of factors and a central quotient. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule

namespace ProductFactor

variable (F G : ProductFactor)

/-- The first-level assertion passes to products for any two positive
scales of the weight forms. No regularity of either parameter is needed. -/
theorem product_assertion {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : FirstLevelAssertion F.K.linearlyReductive F.D F.C)
    (g : FirstLevelAssertion G.K.linearlyReductive G.D G.C) :
    FirstLevelAssertion (F.product G ha hb).K.linearlyReductive
      (F.product G ha hb).D (F.product G ha hb).C := by
  letI := product_killing F G
  letI := product_finite_type F.A G.A
  letI := ambientPresentation F.P F.K.linearlyReductive
  letI := ambientPresentation G.P G.K.linearlyReductive
  exact firstLevel_product F.D G.D F.C G.C F.K G.K ha hb F.K.linearlyReductive
      G.K.linearlyReductive (F.K.product G.K).linearlyReductive F.adjoint G.adjoint f g

/-- The assertion for a nonempty finite product with the orthogonal sum
of the chosen forms on the compact weight spaces. -/
theorem finite_product_assertion (L : List ProductFactor)
    (h : ∀ M ∈ F :: L, FirstLevelAssertion M.K.linearlyReductive M.D M.C) :
    FirstLevelAssertion (finiteProduct F L).K.linearlyReductive
      (finiteProduct F L).D (finiteProduct F L).C := by
  induction L generalizing F with
  | nil => exact h F (by simp)
  | cons G L ih =>
    have f := h F (by simp)
    have g := ih G (fun M hM ↦ h M (List.mem_cons_of_mem _ hM))
    exact product_assertion F (finiteProduct G L) one_pos one_pos f g

end ProductFactor

private theorem transport_compact_weights {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
    [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
    {P Q : CartanPair A g} (e : P = Q) (D : CompactWeightData P) (D' : CompactWeightData Q)
    (hD : (e ▸ D) = D') (hA : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (C : PositiveCartan (ℂ ⊗[ℝ] g)) :
    FirstLevelAssertion hA D' C → FirstLevelAssertion hA D C := by
  cases e
  cases hD
  exact id

/-- Corollary 10.2. For a compact central quotient of a finite product,
the given pair and weight data pull back to those of the product. The
only first-level assumptions concern the individual factors. -/
theorem corollary102 (F : ProductFactor) (L : List ProductFactor)
    (h : ∀ M ∈ F :: L, FirstLevelAssertion M.K.linearlyReductive M.D M.C)
    {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) :
    let M := ProductFactor.finiteProduct F L
    ∀ (P : CartanPair A M.g) (D : CompactWeightData P) (p : Inflation A M.A)
      (c : SectionTen.CentralQuotient (p.compact ha M.K.linearlyReductive P))
      (e : p.upstairs P = M.P), (e ▸ p.weights D) = M.D → FirstLevelAssertion ha D M.C := by
  intro M P D p c e hD
  apply p.firstLevelAssertion ha M.K.linearlyReductive c D M.C
  apply transport_compact_weights e (p.weights D) M.D hD M.K.linearlyReductive M.C
  exact F.finite_product_assertion L h

end ClassicalFPP.ABPTV
