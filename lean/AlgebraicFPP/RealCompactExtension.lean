import SharedGK.Modules.Basic
import AlgebraicFPP.CompactTypeDetection
import AlgebraicFPP.RealOrthogonalBranching

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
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
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {N : ℕ}

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : S.Presentation)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (C : ReflectionPair (ambient P ha) R.pair)
local notation "E₀" => ambientPresentation P ha

variable {π : (Fin N → ℕ) → CompactType A}

/-- Exhaustion of the irreducible rational representations of the
full orthogonal group by its admissible partitions. -/
def ExhaustiveLabels (R : S.Presentation) (π : (Fin N → ℕ) → CompactType A) : Prop :=
  ∀ τ : CompactType A, ∃ μ, Admissible N μ ∧
    Nonempty (Representation.Equiv (R.action (π μ).action) (R.action τ.action))

variable (X : HC.{0} (ambient P ha)) (Z : HC.{0} R.pair)
  (f : Representation.IntertwiningMap (Z.obj.compactAction.comp C.i) X.obj.compactAction)
  (δ : CompactType A₀)

/-- Every compact constituent of a quotient upon restriction is a
constituent of the restriction of some compact type occurring upstairs. -/
theorem exists_label_over (hA : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (he : ExhaustiveLabels R π) (hs : Function.Surjective f)
    (hd : δ.Occurs (Representations.coaction (P := P.pairCoordinates) (R := E₀) X.obj)) :
    ∃ μ, Admissible N μ ∧ (π μ).Occurs (inCoordinates R Z).coaction ∧
      ∃ j : Representation.IntertwiningMap ((E₀).action δ.action)
        ((R.action (π μ).action).comp C.i), j.toLinearMap ≠ 0 := by
  letI := ambientPresentation P ha
  letI := R
  letI : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
  letI := compact_irreducible (E₀) δ
  letI := compact_semisimple_gk (E₀) ha X.obj
  obtain ⟨a,ha'⟩ := (δ.occurs_iff_containsType (inCoordinates (P := P.pairCoordinates)
    (E₀) X)).mp hd
  obtain ⟨p,hp⟩ := split_simple a ha'
  let u := p.comp f
  obtain ⟨v,hv⟩ := exists_ne (0 : Fin δ.dim → ℂ)
  have hu : u.toLinearMap ≠ 0 := by
    obtain ⟨y,hy⟩ := hs (a v)
    intro e
    have h : p (f y) = 0 := LinearMap.congr_fun e y
    rw [hy,hp] at h
    exact hv h
  obtain ⟨τ,b,hb⟩ := exists_compact_detection R hA Z u.toLinearMap hu
  obtain ⟨μ,hm,⟨e⟩⟩ := he τ
  let w := b.comp e.toIntertwiningMap
  let W : Representation.IntertwiningMap ((R.action (π μ).action).comp C.i)
      (Z.obj.compactAction.comp C.i) :=
    ⟨w.toLinearMap,fun k ↦ w.isIntertwining' (C.i k)⟩
  let q := u.comp W
  have hq : q.toLinearMap ≠ 0 := by
    intro h
    apply hb
    apply LinearMap.ext
    intro y
    obtain ⟨z,rfl⟩ := e.toLinearEquiv.surjective y
    exact LinearMap.congr_fun h z
  have hr := rational_compact_restriction R (E₀) (ReflectionPair.coordinateMap (E₀) R C)
    C.i (ReflectionPair.coordinate_point (E₀) R C) (π μ).action
  have hq' := (Representation.IsIrreducible.surjective_or_eq_zero q).resolve_right
    (fun h ↦ hq (congrArg Representation.IntertwiningMap.toLinearMap h))
  obtain ⟨j,hj⟩ := exists_intertwining_lift_of_semisimple
    (compact_semisimple_rational (E₀) ha hr) q hq' (Representation.IntertwiningMap.id _)
  refine ⟨μ,hm,((π μ).occurs_iff_containsType (inCoordinates R Z)).mpr ⟨w,?_⟩,j,?_⟩
  · intro hw
    apply hq
    exact LinearMap.ext fun z ↦ show u (w z) = 0 from
      (congrArg u (show w z = 0 from LinearMap.congr_fun hw z)).trans (map_zero u)
  · intro h
    have hv' : q (j v) = v := hj v
    rw [show j v = 0 from LinearMap.congr_fun h v,map_zero] at hv'
    exact hv hv'.symm

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
