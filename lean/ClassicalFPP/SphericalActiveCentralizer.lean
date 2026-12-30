import ClassicalFPP.SphericalActiveSpectrum
import ClassicalFPP.SymmetricSupportTrace

/-! The block diagonal Levi is unimodular, including its scalar center. -/
noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

variable [FiniteDimensional ℂ l]
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer (standardSplit L)

theorem split_levi_trace (X : Z) :
    LinearMap.trace ℂ (Z) (ad ℂ (Z) X) = 0 := by
  let φ := L.toLieHom.comp (Z).incl
  have hi : Function.Injective φ := fun _ _ h ↦ Subtype.ext (L.injective h)
  apply trace_ad_zero_of_symmetric_support φ hi (fun a b ↦ a.1 = b.1)
    (fun _ _ ↦ eq_comm)
  · exact fun Y ↦ (split_centralizer L Y.val).mp Y.property
  · intro a b h
    obtain ⟨Y,hY⟩ := L.surjective (Matrix.single a b 1)
    change L Y = Matrix.single a b 1 at hY
    refine ⟨⟨Y,(split_centralizer L Y).mpr ?_⟩,hY⟩
    intro i j hij
    rw [hY,Matrix.single_apply,if_neg]
    rintro ⟨rfl,rfl⟩
    exact hij h

end ClassicalFPP.SectionNine.CompactInduction
