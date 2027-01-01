import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagCompactWeights
import AlgebraicFPP.IntegralTorusPoint

/-! Simultaneous algebraic rotations in the two defining rows of the residual orthogonal group. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups Representation
open ClassicalFPP.RationalComodule WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 710000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix
open SectionSeven VectorIndex

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n s δ : ℕ}


structure PolarAction (L : Module.End ℂ V) (x y : V) (z : ℂ) : Prop where
  positive : L (x + Complex.I • y) = z • (x + Complex.I • y)
  negative : L (x - Complex.I • y) = z⁻¹ • (x - Complex.I • y)

def RotatesPairs (L : Module.End ℂ V) (b : Basis (VectorIndex s δ) ℂ V)
    (n : ℕ) (z : ℂ) : Prop :=
  (∀ i : Fin s, PolarAction L (b (.inl i)) (b (.inr (.inl i)))
    (if i.val < n then z else 1)) ∧
  ∀ i, L (b (.inr (.inr i))) = b (.inr (.inr i))

variable {A g K : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P}
  [Group K] {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {ρ : Representation ℂ K V} {X : RationalAction κ ρ}
  {e : Fin s → Dual ℂ D.h} {b : Basis (VectorIndex s δ) ℂ V}
local notation "B" => ℂ ⊗[ℝ] A

private theorem product_coord (z : ℂˣ) (i : Fin s) (a : ℤ) :
    (∏ j : Fin n, ((z ^ (if i.val = j.val then a else 0) : ℂˣ) : ℂ)) =
      if i.val < n then ((z ^ a : ℂˣ) : ℂ) else 1 := by
  split
  next hi =>
    rw [Finset.prod_eq_single (⟨i.val,hi⟩ : Fin n)]
    · simp
    · intro j _ hj
      rw [if_neg (fun h ↦ hj (Fin.ext h.symm)),zpow_zero,Units.val_one]
    simp
  next hi =>
    apply Finset.prod_eq_one
    intro j _
    rw [if_neg (by omega),zpow_zero,Units.val_one]

theorem RealRow.rotate (h : RealRow P (D := D) e X b)
    (f : (ℂ ⊗[ℝ] A) →ₐc[ℂ] DiagonalLaurentCoordinate (Fin n))
    (u : Fin n → D.h)
    (hu : ∀ i, coordinateTangentMap f (diagonalLaurentTangent i) = P.compactTangentEquiv (u i))
    (he : ∀ i j, e i (u j) = if i.val = j.val then 1 else 0)
    (z : ℂˣ) :
    RotatesPairs (pointRepresentation X.action (compactEvaluation f (fun _ ↦ z))) b n z := by
  have hh (y : VectorIndex s δ) (m : Fin n → ℤ)
      (hm : ∀ j, orientedValue (fun i ↦ e i (u j)) δ false y = (m j : ℂ)) :
      pointRepresentation X.action (compactEvaluation f (fun _ ↦ z)) (eigenBasis b y) =
        (∏ j, ((z ^ m j : ℂˣ) : ℂ)) • eigenBasis b y := by
    apply compactEvaluation_on_weight
    intro j
    dsimp only
    rw [hu,← hm]
    exact h (u j) y
  constructor
  · intro i
    constructor
    · have hp := hh (.inl i) (fun j ↦ if i.val = j.val then 1 else 0) (by
        intro j
        simp [orientedValue,endSign,he, apply_ite])
      rw [product_coord z i 1] at hp
      simpa only [eigenBasis_apply,eigenvectors,polar,reflectVector,Bool.false_eq_true,
        if_false,zpow_one] using hp
    have hp := hh (.inr (.inl i)) (fun j ↦ if i.val = j.val then -1 else 0) (by
      intro j
      simp [orientedValue,endSign,he]; split <;> simp)
    rw [product_coord z i (-1)] at hp
    simpa [eigenvectors,polar,reflectVector,sub_eq_add_neg,apply_ite] using hp
  intro i
  simpa [eigenvectors] using hh (.inr (.inr i)) (fun _ ↦ 0) (by simp [orientedValue])

#print axioms RealRow.rotate
end ClassicalFPP.SectionSix
