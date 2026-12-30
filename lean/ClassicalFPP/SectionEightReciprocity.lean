import ClassicalFPP.SectionEightComplementary
import ClassicalFPP.SectionEightImage
import AlgebraicFPP.Coordinates
import ClassicalFPP.GoodRangeUnitaryReflection

/-! Compact reciprocity and the normalized Hermitian form on the residual module. -/
noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option Elab.async false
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

namespace SectionEight
open Signed


/-- The inducing object, its quotient map, the compact intertwining maps,
and the equality of the induced pairing with the trace over the compact type.
The reference vector fixes the scale of the form on the one-dimensional type. -/
structure PlaneComparison (x : (Fin (n+1) → ℝ)) (δ : ℕ) (t ε : ℝ) where
  principal : HC.{0} R.pair
  quotient : principal ⟶ J
  form : (inCoordinates R J).InvariantHermitianForm γ
  base : U.isotypic (inCoordinates R J).coaction
  positive : 0 < (form.toForm base base).re
  operators : PlaneOperators n (1/2 + δ + ε*t)
  end_line : operators.PreservesEndLine
  reciprocity : ((Fin (n+1) → ℝ)) → (R.action τ.action).IntertwiningMap principal.obj.compactAction
  scale : ℝ
  scale_pos : 0 < scale
  image (y : (Fin (n+1) → ℝ)) :
    (∑ j : Fin τ.dim,
      let v := GK.linear quotient.hom (reciprocity y (Pi.single j 1))
      (form.toForm v v).re) =
      scale * euclidean n (operators.normalized (longest n) x y) y

namespace PlaneComparison
variable {R γ J U τ} {x : (Fin (n+1) → ℝ)} {δ : ℕ} {ε t : ℝ} (M : PlaneComparison R γ J U τ x δ t ε)

/-- Opposite signatures in the two rational isotypic subspaces of the
same Harish-Chandra module. -/
theorem signs (ht : |t| ≤ 1/2) (hε : ε*t = -|t|) (hx : Antitone x) (hn : ∀ j, 0 ≤ x j)
    {S : Set (Fin (n+1))} (hm : Moving x (δ : ℝ) t S) :
    ∃ u : U.isotypic (inCoordinates R J).coaction, ∃ v : τ.isotypic (inCoordinates R J).coaction,
      (M.form.toForm u u).re * (M.form.toForm v v).re < 0 := by
  have hc : 0 ≤ 1/2 + (δ : ℝ) + ε*t := by
    rw [hε,← sub_eq_add_neg]
    exact sub_nonneg.mpr (ht.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hneg : ∃ v ∈ isotypic (R.action τ.action) J.obj.compactAction, (M.form.toForm v v).re < 0 :=
    moving_quotient (x := x) (d := δ) (ε := ε) (t := t) M.quotient (R.action τ.action) M.form.toForm ht hε
    M.operators hx hn hm (euclidean n) (euclidean_continuous n) euclidean_pos
    (M.operators.longest_adjoint hc M.end_line) M.reciprocity
    (fun j : Fin τ.dim ↦ Pi.single j 1) M.scale_pos M.image
  obtain ⟨v,hv,h⟩ := hneg
  rw [inCoordinates_isotypic R J τ] at hv
  exact ⟨M.base,⟨v,hv⟩,mul_neg_of_pos_of_neg M.positive h⟩

end PlaneComparison
end SectionEight
end ClassicalFPP
