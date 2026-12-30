import SharedGK.Modules.Basic
import AlgebraicFPP.CompactPointMinors
import AlgebraicFPP.StarCompactTriangular

noncomputable section
open CategoryTheory TauCeti.Comodule
open Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 410000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Representations SectionSix CompactWeightData Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "B" => ℂ ⊗[ℝ] A
local notation "K₀" => P.compactLiePair hA
local notation "𝔫" => positiveRootSubalgebra D.h D.positiveElement
local notation "Λ" => Module.Dual ℂ D.h

local notation "V₀" => Fin n → ℂ
local notation "e₀" => Pi.basisFun ℂ (Fin n)
local notation "opp" => opposite (n := n)

variable (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (Fin n → ℂ))
    (hp : atPoint p c = LinearMap.id)
    (hc : ∀ X, P.compactRationalAction c X = (C.upperBlock X).toLin')
    (hD : D.HasKillingNorm)

/-- The highest weight of the coordinate minor on the initial segment σ. -/
def minorWeight (σ : Finset (Fin n)) : Λ := ∑ i ∈ σ, C.basis i

theorem minorWeight_axes (σ : Finset (Fin n)) (i : Fin n) :
    C.minorWeight σ (C.axes i) = if i ∈ σ then 1 else 0 := by
  simp only [minorWeight,LinearMap.sum_apply,C.basis_axes]
  simp [eq_comm]

include hp hc hD in
theorem minor_point_weight (σ : Finset (Fin n))
    (hs : ∀ i j : Fin n, i ≤ j → j ∈ σ → i ∈ σ) :
    D.PointWeight hA p (C.minorWeight σ) 1 := by
  let e : σ ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  have hne (i : Fin n) (hi : i ∉ Set.range e) (b : σ) : e b < i := by
    apply lt_of_not_ge
    intro h
    exact hi ⟨⟨i,hs i b.val h b.property⟩,rfl⟩
  refine PointWeight.of_minor D hA p c hp e C.upperBlock hc _ ?_ ?_ ?_ ?_
  · intro T i hi b
    change (C.compact T.val).val (.inl i) (.inl (e b)) = 0
    rw [C.compact_diagonal,Matrix.diagonal_apply_ne]
    exact fun he ↦ (hne i hi b).ne' (Sum.inl.inj he)
  · intro X i hi b
    exact C.compact_strict_upper hD X i _ (hne i hi b).le
  · intro T
    change ∑ b : σ, (C.compact T.val).val (.inl b.val) (.inl b.val) = _
    simp only [C.compact_diagonal,Matrix.diagonal_apply_eq,minorWeight,LinearMap.sum_apply]
    exact Finset.sum_attach σ (fun i ↦ C.basis i T)
  · intro X b
    exact C.compact_strict_upper hD X _ _ le_rfl

end ClassicalFPP.SectionEight.StarCoordinates
