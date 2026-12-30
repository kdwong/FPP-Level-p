import ClassicalFPP.PairTensorNonemptyCoordinates
import ClassicalFPP.SectionFourLemma47StandardModule

/-! The indexed tensor of the actual inducing factors in the enlarged family. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n m R j b : ℕ}
  (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ x, 0 < d x) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d
local notation "L" => lemma47SplitLeviPair w
local notation "M" => (originalSymplecticCartanPair m).pairCoordinates

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp

/-- The inducing factors in their prescribed order are the discrete
planes, the two families of parity lines, and the residual symplectic module. -/
def lemma47SplitInducingFactors (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations M) : Fin (R + j + b + 1) → Representations L :=
  Fin.snoc (Fin.append (Fin.append (lemma47SplitInducingPlane e d hd he k hk)
      (fun i : Fin j ↦ lemma47SplitInducingLine e d hd he A (.inl i)))
    (fun i : Fin b ↦ lemma47SplitInducingLine e d hd he A (.inr i)))
    (lemma47SplitResidualModule (@lemma47SplitBlockAxes R j b) e d hd he (Equiv.refl (Fin m)) H)

/-- The indexed tensor retains exactly the full inducing coefficient of
the enlarged normalized standard module. -/
theorem lemma47SplitInducingCoefficient_eq_nonemptyPairTensor
    (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (H : Representations M) :
    lemma47SplitInducingCoefficient e d hd he A k hk H =
      nonemptyPairTensor (lemma47SplitInducingFactors e d hd he A k hk H) := by
  simp only [lemma47SplitInducingCoefficient, lemma47SplitInducingFactors, nonemptyPairTensor,
    Fin.snoc_castSucc, Fin.snoc_last, List.ofFn_fin_append, List.foldr_append]

/-- The compact and Lie actions on the specified full inducing coefficient
are the product of the compact actions and the sum of the Lie actions in
the indexed tensor of its prescribed factors. -/
def lemma47SplitInducingCoefficient_indexedCoordinates
    (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (H : Representations M) :
    let X := lemma47SplitInducingFactors e d hd he A k hk H
    let Z := lemma47SplitInducingCoefficient e d hd he A k hk H
    { E : Z.V ≃ₗ[ℂ] (⨂[ℂ] i, (X i).V) //
      (∀ (p : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w) →ₐ[ℂ] ℂ) (v : Z.V),
        E (RationalComodule.atPoint p Z.coaction v) =
          PiTensorProduct.map (fun i ↦ RationalComodule.atPoint p (X i).coaction) (E v)) ∧
      ∀ x v, E (Z.action x v) =
        piTensorProductDifferential (fun i ↦ (X i).action.toLinearMap) x (E v) } := by
  intro X Z
  have hZ : Z = nonemptyPairTensor X :=
    lemma47SplitInducingCoefficient_eq_nonemptyPairTensor e d hd he A k hk H
  rw [hZ]
  let E := nonemptyPairTensorEquivariantCoordinates X (fun i ↦ (X i).V)
    (fun i ↦ LinearEquiv.refl ℂ (X i).V)
  refine ⟨E.val, ?_, ?_⟩
  · intro p v
    exact LinearMap.congr_fun
      (E.property.1 p (fun i ↦ RationalComodule.atPoint p (X i).coaction) (fun _ _ ↦ rfl)) v
  · exact E.property.2 (fun i ↦ (X i).action.toLinearMap) (fun _ _ _ ↦ rfl)



end ClassicalFPP.SectionFour
