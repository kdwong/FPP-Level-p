import ClassicalFPP.SectionNineCanonicalOperators
import ClassicalFPP.SectionNineAdjoint
import ClassicalFPP.SectionNineImage
import AlgebraicFPP.Coordinates
import ClassicalFPP.GoodRangeUnitaryReflection

/-! The traceless diagonal multiplicity and the spherical algebraic quotient. -/
noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)
  (γ : PairConjugation P) (J : HC.{0} R.pair) (U τ : CompactType A)
  {n : ℕ}

namespace SectionNine

/-- The compact spherical vector and the maps of the traceless compact
type, with their trace pairing in the normalized principal series. -/
structure SphericalComparison (ν : Fin (n+1) → ℝ) (d : ℝ) where
  principal : HC.{0} R.pair
  quotient : principal ⟶ J
  form : (inCoordinates R J).InvariantHermitianForm γ
  base : U.isotypic (inCoordinates R J).coaction
  positive : 0 < (form.toForm base base).re
  dimension_pos : 0 < d
  reciprocity : Diagonal n → (R.action τ.action).IntertwiningMap principal.obj.compactAction
  scale : ℝ
  scale_pos : 0 < scale
  image (y : Diagonal n) :
    (∑ j : Fin τ.dim,
      let v := GK.linear quotient.hom (reciprocity y (Pi.single j 1))
      (form.toForm v v).re) =
      scale * traceForm n (normalizedProduct dimension_pos Fin.revPerm ν y) y

namespace SphericalComparison
variable {R γ J U τ} {ν : Fin (n+1) → ℝ} {d : ℝ} (M : SphericalComparison R γ J U τ ν d)

/-- On the multiplicity space the normalized operator is the product of
the explicit rank-one factors along any reduced expression. -/
def operators : SphericalOperators n d := SphericalOperators.canonical n M.dimension_pos

/-- A strict gap gives opposite signs in two rational compact types. -/
theorem signs (hd : 0 < d) (hw : ∀ j, ν (Fin.rev j) = -ν j) (hν : Antitone ν)
    (i : Fin n) (hi : d < ν i.castSucc - ν i.succ) :
    ∃ u : U.isotypic (inCoordinates R J).coaction, ∃ v : τ.isotypic (inCoordinates R J).coaction,
      (M.form.toForm u u).re * (M.form.toForm v v).re < 0 := by
  obtain ⟨v,hv,h⟩ := spherical_quotient M.quotient (R.action τ.action) M.form.toForm
    M.operators hd hw hν i hi (traceForm n) (traceForm_continuous n) traceForm_pos
    (fun _ h h' ↦ M.operators.reversal_adjoint hd h h') M.reciprocity
    (fun j : Fin τ.dim ↦ Pi.single j 1) M.scale_pos M.image
  rw [inCoordinates_isotypic R J τ] at hv
  exact ⟨M.base,⟨v,hv⟩,mul_neg_of_pos_of_neg M.positive h⟩

end SphericalComparison
end SectionNine
end ClassicalFPP
