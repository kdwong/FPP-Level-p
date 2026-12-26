import ClassicalFPP.SectionSixActualMetricProjection

/-! The contents in the actual matrix Cartan chambers for arbitrary positive invariant forms. -/

noncomputable section
open Module LieAlgebra Langlands.ClassicalAndExceptionalGroups
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] isCartanSubalgebra_typeDDiagonalCartan
  isTriangularizable_typeDDiagonalCartan isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan

theorem mixed_actual_invariant_contents {p q n ε δ : ℕ} {α : Weight p} {β : Weight q}
    [IsKilling ℝ (LieAlgebra.Orthogonal.typeB (Fin (n + 1)) ℝ)]
    (F : (IsKilling.rootSystem (typeBDiagonalCartan (ι := Fin (n + 1)))).InvariantForm)
    (hF : ∀ x, x ≠ 0 → 0 < F.form x x)
    (hα : Antitone α) (hβ : Antitone β) (hparity : ε + δ = 1)
    (s : Fin (n + 1) ≃ Fin p ⊕ Fin q)
    (hs : Antitone (fun i ↦ Sum.elim (site α ε) (site β δ) (s i))) (t : ℝ) :
    let e := typeBDiagonalDualBasis (ι := Fin (n + 1))
    let b := fun i ↦ Sum.elim (site α ε) (site β δ) (s i)
    let c := fun i ↦ content (sites α β ε δ) (1 / 2 - t) (b i)
    IsRootSystemProjection (IsKilling.rootSystem (typeBDiagonalCartan (ι := Fin (n + 1)))) F
      (fun r ↦ 0 < r.val (typeBPositiveCartanElement (n + 1)))
      (e.equivFun.symm (fun i ↦ (b i : ℝ) + t) - orthogonalShortLongRho e) (e.equivFun.symm c) := by
  intro e b c
  apply typeB_actual_invariant_projection (n + 1) F hF
  exact mixed_content_root_projection hα hβ hparity s hs t e

theorem evenEven_actual_invariant_contents {p q n : ℕ} {α : Weight p} {β : Weight q}
    [IsKilling ℝ (LieAlgebra.Orthogonal.typeD (Fin (n + 1)) ℝ)]
    (F : (IsKilling.rootSystem (typeDDiagonalCartan (ι := Fin (n + 1)))).InvariantForm)
    (hF : ∀ x, x ≠ 0 → 0 < F.form x x)
    (hα : Antitone α) (hβ : Antitone β)
    (s : Fin (n + 1) ≃ Fin p ⊕ Fin q)
    (hs : Antitone (fun i ↦ Sum.elim (site α 0) (site β 0) (s i)))
    (t : ℝ) (ht : 0 ≤ t) :
    let e := typeDDiagonalDualBasis (ι := Fin (n + 1))
    let b := fun i ↦ Sum.elim (site α 0) (site β 0) (s i)
    let c := fun i ↦ content (sites α β 0 0) (-t) (b i)
    IsRootSystemProjection (IsKilling.rootSystem (typeDDiagonalCartan (ι := Fin (n + 1)))) F
      (fun r ↦ 0 < r.val (typeDPositiveCartanElement (n + 1)))
      (e.equivFun.symm (fun i ↦ (b i : ℝ) + t) - orthogonalLongRho e) (e.equivFun.symm c) := by
  intro e b c
  apply typeD_actual_invariant_projection (n + 1) F hF
  exact evenEven_content_root_projection hα hβ s hs t ht e

theorem oddOdd_actual_invariant_contents {p q n : ℕ} {α : Weight p} {β : Weight q}
    [IsKilling ℝ (LieAlgebra.Orthogonal.typeD (Fin (n + 2)) ℝ)]
    (F : (IsKilling.rootSystem (typeDDiagonalCartan (ι := Fin (n + 2)))).InvariantForm)
    (hF : ∀ x, x ≠ 0 → 0 < F.form x x)
    (hα : Antitone α) (hβ : Antitone β)
    (s : Fin (n + 1) ≃ Fin p ⊕ Fin q)
    (hs : Antitone (fun i ↦ Sum.elim (site α 1) (site β 1) (s i))) (t : ℝ) :
    let e := typeDDiagonalDualBasis (ι := Fin (n + 2))
    let b := fun i ↦ Sum.elim (site α 1) (site β 1) (s i)
    let c := fun i ↦ content (sites α β 1 1) (1 - t) (b i)
    let sites' := Fin.snoc (fun i ↦ (b i : ℝ) + t) 0
    let contents' := Fin.snoc c 0
    IsRootSystemProjection (IsKilling.rootSystem (typeDDiagonalCartan (ι := Fin (n + 2)))) F
      (fun r ↦ 0 < r.val (typeDPositiveCartanElement (n + 2)))
      (e.equivFun.symm sites' - orthogonalLongRho e) (e.equivFun.symm contents') := by
  intro e b c sites' contents'
  apply typeD_actual_invariant_projection (n + 2) F hF
  exact oddOdd_content_root_projection hα hβ s hs t e

end ClassicalFPP.SectionSix
