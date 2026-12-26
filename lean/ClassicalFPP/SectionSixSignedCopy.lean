import ClassicalFPP.SectionSixRealStar
import ClassicalFPP.SectionSixOrientedProjection
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A signed realization on the tensor of columns at middle degree. -/

noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

variable {K L U V W : Type} [Group K] [Group L]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {δ : Representation ℂ K U}

/-- An endomorphism of the ambient module preserves the multiplicity
space. It therefore acts by a scalar on some copy of
any given irreducible type in that module. -/
theorem eigen_copy [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [IsIrreducible δ]
    {ρ : Representation ℂ K W} (ho : Occurs δ ρ) (T : ρ.IntertwiningMap ρ) :
    ∃ (c : ℂ) (j : δ.IntertwiningMap ρ), Function.Injective j ∧ ∀ v, T (j v) = c • j v := by
  obtain ⟨f, hf⟩ := ho
  let _ : Nontrivial (δ.IntertwiningMap ρ) := ⟨f, 0, hf⟩
  let A := IntertwiningMap.llcomp δ ρ ρ T
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A
  obtain ⟨j, hj⟩ := hc.exists_hasEigenvector
  refine ⟨c, j, (IsIrreducible.injective_or_eq_zero j).resolve_right hj.2, fun v ↦ ?_⟩
  exact congrArg (fun l : δ.IntertwiningMap ρ ↦ l v) hj.apply_eq_smul

namespace IntegralDatum
attribute [local instance] IntegralDatum.axisOrder
variable {R : IntegralDatum} {σ : Representation ℂ L V}
  {F : R.OrientedFibre σ} {ρ : Representation ℂ K R.SmallSpace} {φ : L →* K}

/-- The signed Hodge relation is deduced from occurrence in the column
tensor and the special orthogonal action on the defining space. -/
theorem signed_copy [FiniteDimensional ℂ U] [IsIrreducible δ]
    (hq : ∀ k x y, R.smallForm (ρ k x) (ρ k y) = R.smallForm x y)
    (hd : ∀ k, (ρ k).det = 1)
    (ho : Occurs (V := R.ColumnSpace R.odd.card) δ (R.columnRepresentation ρ R.odd.card))
    (planes : ∀ i a, ρ (φ (F.torus i)) (Pi.basisFun ℂ _ a) =
      rotationScalar (R.plusAxis i) (R.minusAxis i) a • Pi.basisFun ℂ _ a)
    (lines : ∀ s a, ρ (φ (F.sign s)) (Pi.basisFun ℂ _ a) =
      signScalar s a • Pi.basisFun ℂ _ a) :
    ∃ z : ℂ, Nonempty (HarmonicInclusion F δ ρ φ z) := by
  by_cases h : R.Mid
  · let n := R.r + R.odd.card
    let T : (columnAction ρ n).IntertwiningMap (columnAction ρ n) :=
      ⟨R.firstStar h, fun k ↦ LinearMap.ext
        (polarStar_commutes R.smallForm (R.full_degree h) (middleVolume (R.full_mid h))
          (R.full_volume_ne h) ρ hq hd k)⟩
    let _ : FiniteDimensional ℂ (R.ColumnSpace R.odd.card) := Module.Finite.of_basis R.tableauBasis
    obtain ⟨c, j, hj, he⟩ := eigen_copy (W := R.ColumnSpace R.odd.card) ho (T.rTensor (R.furtherAction ρ))
    obtain ⟨z, hz⟩ := R.real_hodge_eigenvalue h c
    exact ⟨z, ⟨⟨j, hj, planes, lines, fun _ v ↦ hz (j v) (he v)⟩⟩⟩
  obtain ⟨j, hj⟩ := ho
  exact ⟨0, ⟨⟨j, (IsIrreducible.injective_or_eq_zero (V := U) (W := R.ColumnSpace R.odd.card)
    (ρ := δ) (σ := R.columnRepresentation ρ R.odd.card) j).resolve_right hj, planes, lines,
    fun he ↦ (h he).elim⟩⟩⟩

end IntegralDatum
end ClassicalFPP.SectionSix
