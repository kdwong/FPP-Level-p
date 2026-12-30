import SharedGK.Modules.Basic
import AlgebraicFPP.MatrixSummandCoefficient
import AlgebraicFPP.UnitaryAngularLine

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)


variable {A₀ B₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B₀] [HopfAlgebra ℂ B₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P₀ : CartanPair A₀ g₀} [P₀.pairCoordinates.Presentation]
    {T : ProperThetaStableParabolic P₀ B₀} [T.ambientPair.Presentation] [IsLieAbelian T.C.h]
    {D₀ : CompactWeightData P₀} {S : Type} [LieRing S] [LieAlgebra ℂ S]

/-- In a direct product of Levi algebras, a compact highest vector
with equal angular weights on linked axes spans the corresponding
angular line for the first factor. -/
theorem angular_of_matrix_summand (V : BottomLayerCartan D₀ T)
    (E : (Q.levi × S) ≃ₗ⁅ℂ⁆ T.l) (a : Fin (p+q) → D₀.h)
    (ha : ∀ i, ∃ y : Q.levi, Q.blockRealization.matrix y = single i i 1 ∧
      LieSubalgebra.inclusion T.cartan_le_levi (V.includeCompact (a i)) = E (y,0))
    (X : Representations.{0} T.leviPair) (τ : LeviCompactType B₀) (ζ : Module.Dual ℂ D₀.h)
    (hτ : V.IsLeviLowest X τ ζ) (u : ℝ)
    (hw : ζ ∘ a = fun i ↦ (d.angularWeight (finSumFinEquiv.symm i) : ℂ) - (u : ℂ))
    (hlink : ∀ x : T.l, x.val ∈ P₀.k → ∀ i j,
      Q.blockRealization.matrix (E.symm x).1 i j ≠ 0 →
      d.angularWeight (finSumFinEquiv.symm i) = d.angularWeight (finSumFinEquiv.symm j))
    (hk : ∀ x : Q.levi, ∀ (a₁ : Matrix (Fin p) (Fin p) ℂ) (a₂ : Matrix (Fin q) (Fin q) ℂ),
      C.lie x.val = unitaryBlockDiagonal a₁ a₂ → (E (x,0)).val ∈ P₀.k) :
    Q.HasAngularLine u (X.action.comp (E.toLieHom.comp (LieHom.inl ℂ Q.levi S))) := by
  obtain ⟨v,hv,ht⟩ := Q.blockRealization.summand_compact_vector V E a ha X τ ζ hτ.1 hτ.2.1 (by
    intro x hx i j hn
    change (ζ ∘ a) i = (ζ ∘ a) j
    rw [hw]
    exact congrArg (fun t : ℝ ↦ (t : ℂ) - u) (hlink x hx i j hn))
  rw [hw] at ht
  exact ⟨v,hv,fun x b₁ b₂ hx ↦ ht x (hk x b₁ b₂ hx)⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates
end ClassicalFPP
