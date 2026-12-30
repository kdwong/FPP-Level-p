import ClassicalFPP.SectionEightPolarizedCoordinates
import ClassicalFPP.SectionEightRetainedEmbedding
import ClassicalFPP.SectionEightRealSupport

/-! Restriction of both involutions to a retained orthogonal space. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice

variable {d : ℕ} {m : Fin n → ℤ} {hm : Antitone m}
  {hp : ∀ i j, m i % 2 = m j % 2} {t : ℤ}
  (L : Retains (Sites.ofWeight m hm hp) d t)
local notation "I" => Fin d ⊕ Fin d
local notation "j₀" => Retains.doubleIndex L
local notation "o₀" => opposite (n := d)
local notation "R₀" => orthogonalPairingRootVector (o₀) opposite_twice
local notation "SO" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (o₀))

namespace Retains

theorem index_opposite (i : I) : (j₀) (opposite i) = opposite ((j₀) i) := by
  cases i <;> rfl

theorem index_side (i : I) : side ((j₀) i) = side i := by
  cases i <;> rfl

theorem index_axis (i : I) :
    ExtendsBlock (j₀) (R₀ i i).val (R ((j₀) i) ((j₀) i)).val := by
  rw [orthogonalPairingRootVector_eq_diagonal,orthogonalPairingRootVector_eq_diagonal]
  apply ExtendsBlock.diagonal_of_support L.doubleIndex_injective
  · intro k
    rw [← L.index_opposite]
    simp only [L.doubleIndex_injective.eq_iff]
  intro k hk
  by_cases he : k = (j₀) i
  · exact ⟨i,he.symm⟩
  by_cases he' : k = opposite ((j₀) i)
  · exact ⟨opposite i,(L.index_opposite i).trans he'.symm⟩
  exact (hk (by simp only [if_neg he,if_neg he',sub_zero])).elim

variable {A₁ l : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing l] [LieAlgebra ℝ l]
  [FiniteDimensional ℝ l] [IsSemisimple ℝ l] [IsKilling ℂ (ℂ ⊗[ℝ] l)]
  (P₁ : CartanPair A₁ l)
  (ψ : (ℂ ⊗[ℝ] l) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra
    (orthogonalPairingMatrix (opposite (n := d))))
  (f : (ℂ ⊗[ℝ] l) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g))
  (hf : Function.Injective f)
  (he : ∀ X, ExtendsBlock L.doubleIndex (ψ X).val (C.phi (f X)).val)

include he in
theorem axis_embedding (i : I) :
    f (ψ.symm (R₀ i i)) = C.phi.symm (R ((j₀) i) ((j₀) i)) := by
  have hy := he (ψ.symm (R₀ i i))
  rw [ψ.apply_symm_apply] at hy
  apply C.phi.injective
  change C.phi (f _) = C.phi (C.phi.symm _)
  rw [C.phi.apply_symm_apply]
  exact Subtype.ext (hy.unique (L.index_axis i))

include hD he hf in
theorem polarization
    (ht : ∀ X, f (complexificationLieEquiv P₁.theta X) =
      complexificationLieEquiv P.theta (f X))
    (hr : ∀ X, f (complexificationConjugation l X) = σ (f X)) :
    ∃ U : PolarizedCoordinates P₁ d, U.phi = ψ := by
  refine ⟨⟨ψ,?_,?_⟩,rfl⟩
  · intro X
    ext a b
    rw [← (he (complexificationLieEquiv P₁.theta X)).entry,ht,C.theta]
    change (rowSign (side ((j₀) a)) * rowSign (side ((j₀) b))) *
      (C.phi (f X)).val ((j₀) a) ((j₀) b) = _
    rw [L.index_side,L.index_side,(he X).entry]
    rfl
  intro i
  apply hf
  rw [hr,map_neg,L.axis_embedding C ψ f he,C.axis_imaginary hD]

end Retains

end ClassicalFPP.SectionEight
