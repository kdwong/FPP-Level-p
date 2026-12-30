import SharedGK.Modules.Basic
import SharedGK.LowestTypes.AlgebraicActions
import ClassicalFPP.SectionNineProjection

/-! Occurrence of a compact type after restriction along a group homomorphism. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
namespace ClassicalFPP.SectionNine

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} {Q : GKCoordinates (ℂ ⊗[ℝ] B) l}
  (R : P.Presentation) (S : Q.Presentation)

/-- Every constituent of a compact type occurs in a representation
containing the restriction of the original module. -/
theorem occurs_of_restricted_embedding
    (X : Representations.{0} (P := P) (R := R))
    (Y : Representations.{0} (P := Q) (R := S))
    (j : R.K →* S.K)
    (J : Representation.IntertwiningMap (Y.compactAction.comp j) X.compactAction)
    (hJ : Function.Injective J)
    (τ : CompactType B) (hτ : τ.Occurs Y.coaction) (δ : CompactType A)
    (f : Representation.IntertwiningMap (R.action δ.action) ((S.action τ.action).comp j))
    (hf : f.toLinearMap ≠ 0) : δ.Occurs X.coaction := by
  apply (δ.occurs_iff_containsType X).mpr
  obtain ⟨a,ha⟩ := (τ.occurs_iff_containsType Y).mp hτ
  letI := compact_irreducible S τ
  have hi : Function.Injective a :=
    (Representation.IsIrreducible.injective_or_eq_zero a).resolve_right
      fun e ↦ ha (congrArg Representation.IntertwiningMap.toLinearMap e)
  let b : Representation.IntertwiningMap ((S.action τ.action).comp j)
      (Y.compactAction.comp j) := ⟨a.toLinearMap,fun k ↦ a.isIntertwining' (j k)⟩
  refine ⟨J.comp (b.comp f),fun hz ↦ hf ?_⟩
  apply LinearMap.ext
  intro x
  apply hi
  apply hJ
  change J (a (f x)) = J (a 0)
  rw [map_zero,map_zero]
  exact LinearMap.congr_fun hz x

end ClassicalFPP.SectionNine
