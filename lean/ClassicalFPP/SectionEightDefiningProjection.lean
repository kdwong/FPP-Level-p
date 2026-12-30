import AlgebraicFPP.StarLattice

/-! The compact matrix projection and its differential. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
open RationalComodule WithConv
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "opp" => opposite (n := n)
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "V" => Fin n → ℂ
local notation "e" => Pi.basisFun ℂ (Fin n)

/-- The defining representation on the first isotropic half of the
compact group. Its kernel is trivial for the linear group and has
exponent two for the connected spin cover. -/
structure DefiningProjection (P : CartanPair A g) (φ : (𝔤) ≃ₗ⁅ℂ⁆ L) where
  action : TauCeti.Comodule ℂ (B₀) (V)
  differential : letI := action
    ∀ (t : AlgebraicGroupLieAlgebra ℂ (B₀)) (i j : Fin n),
      lieAction (V) t ((e) j) i = (φ (P.inclusion t)).val (.inl i) (.inl j)
  kernel : ∀ p : WithConv ((B₀) →ₐ[ℂ] ℂ), pointRepresentation action p = 1 → p ^ 2 = 1

namespace StarCoordinates

variable (C : StarCoordinates D n) (p : DefiningProjection P C.phi)

/-- The upper left block determines all entries of a compact element. -/
theorem compact_top_injective (X Y : P.k)
    (h : ∀ i j : Fin n, (C.compact X).val (.inl i) (.inl j) =
      (C.compact Y).val (.inl i) (.inl j)) : X = Y := by
  apply C.compact_injective
  apply Subtype.ext
  have hx := (matrixTheta_eq_self_iff _ _).mp (C.compact_fixed X)
  have hy := (matrixTheta_eq_self_iff _ _).mp (C.compact_fixed Y)
  apply Matrix.ext
  intro u v
  rcases u with i|i <;> rcases v with j|j
  · exact h i j
  · exact (hx _ _ (by simp [side] : side (.inl i) ≠ side (.inr j))).trans
      (hy _ _ (by simp [side] : side (.inl i) ≠ side (.inr j))).symm
  · exact (hx _ _ (by simp [side] : side (.inr i) ≠ side (.inl j))).trans
      (hy _ _ (by simp [side] : side (.inr i) ≠ side (.inl j))).symm
  have ht (Z : P.k) : (C.compact Z).val (.inr i) (.inr j) =
      -(C.compact Z).val (.inl j) (.inl i) :=
    (mem_orthogonalPairingLieAlgebra_iff (opp) opposite_twice _).mp
      (C.compact Z).property (.inl j) (.inl i)
  rw [ht,ht,h]

theorem projection_differential_injective :
    letI := p.action
    Function.Injective (lieAction (B := ℂ ⊗[ℝ] A) (V)) := by
  letI := p.action
  intro t s he
  obtain ⟨X,rfl⟩ := P.compactTangentEquiv.surjective t
  obtain ⟨Y,rfl⟩ := P.compactTangentEquiv.surjective s
  apply congrArg P.compactTangentEquiv
  apply C.compact_top_injective
  intro i j
  have h := congrFun (LinearMap.congr_fun he ((e) j)) i
  rw [p.differential,p.differential] at h
  change (C.phi (P.inclusion (P.compactTangentEquiv X))).val (.inl i) (.inl j) =
    (C.phi (P.inclusion (P.compactTangentEquiv Y))).val (.inl i) (.inl j) at h
  rw [P.compactTangentEquiv_inclusion,P.compactTangentEquiv_inclusion] at h
  exact h

theorem defining_diagonal (i k : Fin n) :
    letI := p.action
    lieAction (V) (P.compactTangentEquiv (C.axes i)) ((e) k) =
      (if i = k then 1 else (0 : ℂ)) • (e) k := by
  letI := p.action
  funext j
  rw [p.differential,P.compactTangentEquiv_inclusion,C.diag]
  by_cases h : j = k
  · subst j
    by_cases hik : i = k
    · subst i
      simp [diagonalEntries]
    simp [diagonalEntries,Pi.single_eq_of_ne (Ne.symm hik),hik]
  simp [h,Pi.single_eq_of_ne h]

end StarCoordinates

end ClassicalFPP.SectionEight
