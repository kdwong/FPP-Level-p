import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalLastAxis
import ClassicalFPP.RootGradingTransportComplex

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open CategoryTheory Langlands.HarishChandra ABPTV
variable (M : Matrices D (m+1) false)

theorem lastCartan_involutive : Function.Involutive M.lastCartan := by
  intro H
  apply M.q.injective
  rw [M.lastCartan_apply, M.lastCartan_apply]
  funext j
  rw [lastSign_apply, lastSign_apply]
  split <;> simp

/-- A reflection of the last plane in the defining representation. -/
def IsLastReflection (s : P.k ≃ₗ⁅ℂ⁆ P.k) : Prop :=
  ∀ X : P.k, M.compact (s X) =
    Matrix.reindexLieEquiv (lastPermutation (m := m)).symm (M.compact X)

variable {s : P.k ≃ₗ⁅ℂ⁆ P.k}

theorem lastReflection_cartan (hs : M.IsLastReflection s) (H : D.h) :
    s (H : P.k) = (M.lastCartan H : P.k) := by
  apply M.compact_injective
  rw [hs]
  change Matrix.reindexLieEquiv (lastPermutation (m := m)).symm
    (M.phi (H : P.k)) = M.phi (M.lastCartan H : P.k)
  rw [M.diagonal, M.diagonal, lastPermutation_diag, M.lastCartan_apply]

private theorem lastCartan_positive_le :
    positiveRootSubalgebra D.h D.positiveElement ≤
      positiveRootSubalgebra D.h (M.lastCartan D.positiveElement) := by
  change (positiveRootSubalgebra D.h D.positiveElement).toSubmodule ≤
    (positiveRootSubalgebra D.h (M.lastCartan D.positiveElement)).toSubmodule
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
  by_cases hspace : rootSpace D.h (χ : D.h → ℂ) = ⊥
  · simp [hspace]
  have hχ0 : χ ≠ 0 := by
    intro he
    simp [he] at hχ
  let w : LieModule.Weight ℂ D.h P.k := ⟨χ,hspace⟩
  have hw : w.IsNonZero := fun he ↦ hχ0 (DFunLike.coe_injective he)
  let α : D.h.root := ⟨w,by simpa [LieSubalgebra.root] using hw⟩
  have hα : 0 < (χ (M.lastCartan D.positiveElement)).re := M.positive_lastCartan α hχ
  exact le_iSup_of_le χ (le_iSup_of_le hα le_rfl)

/-- Interchanging the two last isotropic lines preserves the
positive root subalgebra of the connected compact group. -/
theorem lastReflection_positive (hs : M.IsLastReflection s)
    (Y : positiveRootSubalgebra D.h D.positiveElement) :
    s (Y : P.k) ∈ positiveRootSubalgebra D.h D.positiveElement := by
  have hmap : D.h.map s.toLieHom = D.h := by
    ext X
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (M.lastReflection_cartan hs ⟨y,hy⟩).symm ▸ (M.lastCartan ⟨y,hy⟩).property
    · intro hx
      let H : D.h := ⟨X,hx⟩
      refine ⟨(M.lastCartan H : P.k),(M.lastCartan H).property,?_⟩
      exact (M.lastReflection_cartan hs (M.lastCartan H)).trans
        (congrArg Subtype.val (M.lastCartan_involutive H))
  have hfix : s.ofSubalgebras D.h D.h hmap (M.lastCartan D.positiveElement) =
      D.positiveElement := Subtype.ext
    ((M.lastReflection_cartan hs (M.lastCartan D.positiveElement)).trans
      (congrArg Subtype.val (M.lastCartan_involutive D.positiveElement)))
  have hx := M.lastCartan_positive_le Y.property
  rw [positiveRootSubalgebra_comap_of_complex_lieEquiv s D.h D.h hmap, hfix] at hx
  exact hx

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
