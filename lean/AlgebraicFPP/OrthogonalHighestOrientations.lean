import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalDefiningExtension
import AlgebraicFPP.OrthogonalReflectedBorel
import AlgebraicFPP.OrthogonalCompactDifferential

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
open WithConv
local notation "f₀" => ReflectionPair.coordinateMap (E₀) R C
local notation "J₀" => Fin 0 ⊕ Fin (m+1) ⊕ Fin (m+1)

/-- For an even-dimensional orthogonal group one obtains the
second highest vector of every full-length label by the same
reflection of the defining representation. -/
theorem opposite_orientation_of_label
    (M : Matrices D (m+1) false) (hn : m+1 ≤ N)
    (d : RationalRepresentation A₀ (J₀ → ℂ))
    (hd : letI := d
          ∀ X, (M.phi (P.inclusion X)).toLin' = lieAction (J₀ → ℂ) X)
    (hdef : LastPlaneExtension R ha C m false d)
    (hlabels : NonnegativeLabels R ha C T M hn)
    (μ : Fin N → ℕ) (hm : Admissible N μ) (hshort : column μ 1 ≤ m+1) :
    D.HasHighestVector (corestrictRationalComodule (f₀).toCoalgHom (T.label μ).action)
      (rowWeight (D := D) M.e (negative (restrictRow hn μ))) := by
  obtain ⟨b,p,he,hp⟩ := hdef
  have hmat (X : P.k) : P.compactRationalAction
      (corestrictRationalComodule (f₀).toCoalgHom b) X = (M.compact X).toLin' := by
    rw [he]
    have hx := hd (P.compactTangentEquiv X)
    rw [P.compactTangentEquiv_inclusion] at hx
    exact hx.symm
  obtain ⟨s,hs,hc⟩ := M.last_reflection_of_matrix (f₀)
    (ReflectionPair.coordinate_tangent_onto (E₀) R C) b hmat p hp
  exact M.reflected_highest_vector (f₀) (T.label μ).action p hs hc _
    (hlabels μ hm hshort)

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
