import ClassicalFPP.RationalFirstLevel
import Mathlib.RingTheory.SimpleModule.Rank

noncomputable section
open scoped TensorProduct
set_option autoImplicit false
namespace ClassicalFPP.SectionFive

/-- The one-dimensional trivial rational compact type. -/
def trivialRationalCompactType (A : Type*) [CommRing A] [HopfAlgebra ℝ A] : CompactType A where
  dim := 1
  action := TauCeti.Comodule.trivial
  simple := by
    letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (Fin 1 → ℂ) := TauCeti.Comodule.trivial
    letI : IsSimpleModule ℂ (Fin 1 → ℂ) := isSimpleModule_iff_finrank_eq_one.mpr (by simp)
    refine ⟨inferInstance, fun S ↦ ?_⟩
    rcases eq_bot_or_eq_top S.carrier with hS | hS
    · left
      apply TauCeti.Subcomodule.ext
      intro v
      change v ∈ S.carrier ↔ v = 0
      simp only [hS, Submodule.mem_bot]
    · right
      apply TauCeti.Subcomodule.ext
      intro v
      change v ∈ S.carrier ↔ True
      simp only [hS, Submodule.mem_top, iff_true]

end ClassicalFPP.SectionFive
