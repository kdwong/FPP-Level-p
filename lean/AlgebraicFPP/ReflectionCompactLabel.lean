import SharedGK.Modules.Basic
import AlgebraicFPP.RealCompactExtension
import ClassicalFPP.SectionNineOrthogonal
import AlgebraicFPP.ReflectionRestrictionHom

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
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {N : ℕ}

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : S.Presentation)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (C : ReflectionPair (ambient P ha) R.pair)
local notation "E₀" => ambientPresentation P ha

variable {π : (Fin N → ℕ) → CompactType A}


variable {W : Type} [AddCommGroup W] [Module ℂ W] {σ : RationalRepresentation A W}
  (T : OrthogonalTypes R σ N)

/-- A common irreducible constituent on the special orthogonal group
determines the orthogonal type up to column complementation. -/
theorem label_of_restriction (ht : T.det = C.cosets.det)
    (τ : CompactType A) (δ : CompactType A₀)
    (j : ((E₀).action δ.action).IntertwiningMap ((R.action τ.action).comp C.i))
    (hj : j.toLinearMap ≠ 0)
    (μ : Fin N → ℕ) (hm : Admissible N μ)
    (v : ((E₀).action δ.action).IntertwiningMap ((R.action (T.label μ).action).comp C.i))
    (hv : v.toLinearMap ≠ 0) :
    Nonempty (Representation.Equiv (R.action (T.label μ).action) (R.action τ.action)) ∨
    Nonempty (Representation.Equiv (R.action (T.label (complement μ)).action) (R.action τ.action)) := by
  letI := compact_irreducible (E₀) δ
  letI := compact_irreducible R τ
  letI := compact_irreducible R (T.label μ)
  letI := compact_irreducible R (T.label (complement μ))
  have hr := rational_compact_restriction R (E₀) (ReflectionPair.coordinateMap (E₀) R C)
    C.i (ReflectionPair.coordinate_point (E₀) R C) (T.label μ).action
  letI := compact_semisimple_rational (E₀) ha hr
  obtain ⟨p,hp⟩ := split_simple v hv
  let u := j.comp p
  have hu : u.toLinearMap ≠ 0 := by
    intro he
    apply hj
    apply LinearMap.ext
    intro x
    have h : j (p (v x)) = 0 := LinearMap.congr_fun he (v x)
    rw [hp] at h
    exact h
  have t := T.twist μ hm
  rw [ht] at t
  exact C.cosets.iso_or_twist (σ := R.action τ.action) t u.toLinearMap hu
    (fun k x ↦ LinearMap.congr_fun (u.isIntertwining' k) x)

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
