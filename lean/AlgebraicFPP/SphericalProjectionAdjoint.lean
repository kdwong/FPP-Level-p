import AlgebraicFPP.SphericalProjection
import ClassicalFPP.SphericalActiveFixedTraces

noncomputable section
open scoped Classical TensorProduct
open Langlands.RealCoveringGroups Langlands.HarishChandra WithConv
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock LieAlgebra ABPTV RationalComodule ReductiveGrading

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] [FiniteDimensional ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} [R : P.Presentation]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

local notation "axes" => fun i : Fin (n+1) ↦ L.symm (axis T i)
local notation "D" => familyStabilizer P.adjoint (axes)
local notation "r₀" => familyRestriction P.adjoint (axes)
local notation "O" => compactPullback P (r₀)
local notation "H" => standardSplit L
local notation "q" => nonnegativeAdjointSubalgebra (H)

variable (S : (compactPullback P (familyRestriction P.adjoint (fun i : Fin (n+1) ↦ L.symm (axis T i)))).Presentation)
local notation "hH" => axes_fix_split (P := P) L
local notation "G" => ReductiveGrading.leviPair (O) S (H) (hH)
local notation "Q" => ReductiveGrading.parabolicPair (O) S (H) (hH)
local notation "r" => compactPullbackMap P (r₀)

variable [Nonempty T]

theorem splitProjection_compact (k : R.K)
    (hk : ∀ j, R.pair.adjoint k (L.symm (axis T j)) = L.symm (axis T j)) (X : l) :
    blockCharacter L (R.pair.adjoint k X) = blockCharacter L X := by
  have hf (j : I) : matrixAdjoint R L k (axis T j) = axis T j :=
    (matrixAdjoint_fixed R L k _).mpr (hk j)
  have he := one_fixed_of_permutation (matrixAdjoint R L k) (Equiv.refl I) hf
  rw [blockCharacter_apply,blockCharacter_apply,← matrixAdjoint_image]
  exact funext fun j ↦ fixed_diagonal _ he j (hf j) (L X)

theorem axes_point (p : (D) →ₐ[ℂ] ℂ) (X : q) :
    (atPoint p (Q).adjoint X).val =
      atPoint (p.comp (r₀).toAlgHom) P.adjoint X.val := by
  have he := atPoint_natural p (q).incl.toLinearMap
    (ReductiveGrading.parabolic_adjoint (O) S (H) (hH)) X
  exact he.symm.trans (compactPullback_point P (r₀) (toConv p) X.val)

include R in
theorem splitProjection_atPoint (p : (D) →ₐ[ℂ] ℂ) (X : q) :
    splitProjection L (atPoint p (Q).adjoint X) = splitProjection L X := by
  obtain ⟨k,hk⟩ := R.point_surjective (p.comp (r₀).toAlgHom)
  have hf := (familyRestriction_points P.adjoint (axes) (R.point k)).mp ⟨p,hk.symm⟩
  have h : atPoint (R.point k) P.adjoint = R.pair.adjoint k := R.adjoint k
  rw [h] at hf
  change blockCharacter L (atPoint p (Q).adjoint X).val = blockCharacter L X.val
  rw [axes_point,← hk,h]
  exact splitProjection_compact L k hf _

include R in
/-- The compact stabilizer preserves the normalized diagonal traces,
including on its nonidentity components. -/
theorem splitProjection_adjoint (X : q) :
    (splitProjection L).rTensor (D) ((Q).adjoint.coact X) =
      splitProjection L X ⊗ₜ[ℂ] (1 : D) := by
  apply tensor_eq_of_separating_functionals (fun p : (D) →ₐ[ℂ] ℂ ↦ p.toLinearMap) S.separates
  intro p
  rw [LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]
  refine (LinearMap.tensorComponent_map p.toLinearMap (splitProjection L)
    LinearMap.id ((Q).adjoint.coact X)).trans ?_
  exact splitProjection_atPoint L S p X

end ClassicalFPP.SectionNine.CompactInduction
