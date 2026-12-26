import ClassicalFPP.SplitAssociatedSeries
import ClassicalFPP.SectionFourLemma47CompactKernel
import ClassicalFPP.PairTensorFactorAction

/-! Comparing the same tensor in different presentations of a split Levi. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 85000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

section Comparison

variable {A B g h : Type} [CommRing A] [CommRing B] [HopfAlgebra ℂ A] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : PairCoordinates A g} {Q : PairCoordinates B h}
    {K : (A →ₐ[ℂ] ℂ) → (B →ₐ[ℂ] ℂ) → Prop} {R : h → g → Prop}
    {U U' : GKModule.{0} P} {V V' : GKModule.{0} Q}

/-- Equivalence between two modules when compact points are matched
by `K` and Lie algebra elements by `R`. -/
def MatchThrough (K : (A →ₐ[ℂ] ℂ) → (B →ₐ[ℂ] ℂ) → Prop) (R : h → g → Prop)
    (U : GKModule.{0} P) (V : GKModule.{0} Q) : Prop :=
  ∃ f : U.V ≃ₗ[ℂ] V.V,
    (∀ p q, K p q → ∀ z, atPoint q V.coaction (f z) = f (atPoint p U.coaction z)) ∧
    (∀ Y X, R Y X → ∀ z, V.action Y (f z) = f (U.action X z))

namespace MatchThrough

theorem tensor (h : MatchThrough K R U V) (h' : MatchThrough K R U' V') :
    MatchThrough K R (U.rationalTensorProduct U') (V.rationalTensorProduct V') := by
  obtain ⟨f, fp, fl⟩ := h
  obtain ⟨g, gp, gl⟩ := h'
  refine ⟨TensorProduct.congr f g, ?_, ?_⟩
  · intro p q he z
    change U.V ⊗[ℂ] U'.V at z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b =>
      rw [TensorProduct.congr_tmul, pairTensor_atPoint, pairTensor_atPoint,
        TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.congr_tmul,
        fp p q he, gp p q he]
  · intro Y X he z
    change U.V ⊗[ℂ] U'.V at z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b =>
      rw [TensorProduct.congr_tmul, GKModule.rationalTensorProduct_action_tmul,
        GKModule.rationalTensorProduct_action_tmul, map_add, TensorProduct.congr_tmul,
        TensorProduct.congr_tmul, fl Y X he, gl Y X he]

theorem product {m : ℕ} {U₀ : Fin m → GKModule.{0} P} {V₀ : Fin m → GKModule.{0} Q}
    (h : ∀ i, MatchThrough K R (U₀ i) (V₀ i)) (h' : MatchThrough K R U V) :
    MatchThrough K R ((List.ofFn U₀).foldr GKModule.rationalTensorProduct U)
      ((List.ofFn V₀).foldr GKModule.rationalTensorProduct V) := by
  induction m with
  | zero => simpa using h'
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.foldr_cons, List.foldr_cons]
    exact tensor (h 0) (ih (U₀ := fun i ↦ U₀ i.succ) (V₀ := fun i ↦ V₀ i.succ) (fun i ↦ h i.succ))

end MatchThrough
end Comparison

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a

variable {x y : Fin n → ℝ}

/-- Compact points and Lie algebra elements match in the ambient group. -/
abbrev SameSplitCoefficient (U : GKModule.{0} (L x)) (V : GKModule.{0} (L y)) : Prop :=
  MatchThrough (fun p q ↦ p.comp (res x).toAlgHom = q.comp (res y).toAlgHom)
    (fun Y X ↦ Y.val = X.val) U V

namespace SameSplitCoefficient

variable {U : GKModule.{0} (L x)} {V : GKModule.{0} (L y)}

theorem identifies (h : SameSplitCoefficient U V)
    (he : ∀ i j, w x i = w x j ↔ w y i = w y j) :
    ∃ j, (fullLeviFibre x U).Identifies (fullLeviFibre y V) j := by
  obtain ⟨e, ep, el⟩ := h
  obtain ⟨f, hf⟩ := exists_lemma47SplitCompactRestriction_of_refinement y x
    (fun i j ↦ (he i j).mpr)
  refine ⟨e.symm, he, ?_, el⟩
  intro q
  have hc := point_comp_restriction hf q
  exact ⟨_, hc, ep _ _ hc.symm⟩

end SameSplitCoefficient
end ClassicalFPP.SectionFour
