import SharedGK.Modules.Basic
import AlgebraicFPP.ReductiveLevis
import SharedGK.ParabolicPairs.InductionPairs
import AlgebraicFPP.OrthogonalHighestRestriction
import AlgebraicFPP.OrthogonalHighestOrientations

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
local notation "f₀" => ReflectionPair.coordinateMap (E₀) R C

/-- The occurrence direction of the orthogonal branching rule
follows from the usual labelling of the representations by the
nonnegative row and the matrix of one reflection. -/
theorem shortBranching_of_labels (M : Matrices D (m+1) odd)
    (hn : m+1 ≤ N) (hsize : 2 ≤ m+1 ∨ odd = true)
    (K : CompactRealization A₀) (hP : P.AdjointDefinedOverReal)
    (hk : ∀ x : ℂ ⊗[ℝ] A₀, x * x = x → x = 0 ∨ x = 1) (hD : D.HasKillingNorm)
    (d : RationalRepresentation A₀ ((Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)) → ℂ))
    (hd : letI := d
          ∀ X, (M.phi (P.inclusion X)).toLin' =
            lieAction ((Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)) → ℂ) X)
    (hdef : LastPlaneExtension R ha C m odd d)
    (hlabels : NonnegativeLabels R ha C T M hn) :
    ShortBranching R ha C T M hn := by
  letI := ambientPresentation P ha
  have hpos : ∃ i : Fin (m+1), 1 < (fun _ : Fin (m+1) ↦ (2 : ℝ)) i := ⟨0,one_lt_two⟩
  let Q := M.parabolic hD hsize antitone_const hpos
  letI := restrictedPresentation Q (K.reductiveLevis hP Q)
  let L := (M.chambers hD hsize antitone_const hpos).bottom hD hk hP
  intro μ hm hshort δ hδ
  have ho := occurrence_in_orthogonal_restriction R ha C L (T.label μ) δ
  cases odd with
  | true => exact ho _ hδ (hlabels μ hm hshort)
  | false =>
    change M.Constituent (restrictRow hn μ) δ at hδ
    rcases hδ with h|⟨_,h⟩
    · exact ho _ h (hlabels μ hm hshort)
    · exact ho _ h (opposite_orientation_of_label R ha C T M hn d hd hdef hlabels μ hm hshort)

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
