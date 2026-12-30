import ClassicalFPP.SectionFourCentralOrdinaryFactorPoints
import ClassicalFPP.SectionFourSignPlaneMonomialPoint
import ClassicalFPP.SectionFourPlaneDiscreteRationalCompactPoints

/-! Diagonal and reflection actions on the prescribed inducing tensor. -/

noncomputable section

open Matrix ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n s : ℕ} (hs : 2 * s ≤ n)
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Line" => centralOrdinaryLineIndices (n := n) s
local notation "γ" => fun i : Fin s ↦ centralOrdinaryPlaneIsotropicCoordinate s hs
  (centralOrdinaryPairedAxis s hs i) i.isLt

/-- Prescribing a diagonal point or a reflection on each plane and a sign on
each line determines a compact point with the indicated action on every
basis vector of the inducing tensor. -/
theorem centralOrdinaryInducing_exists_monomialPoint
    {l : Type} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates O l} [P.Presentation]
    {Z : Representations P} {π : Fin s → l →ₗ⁅ℂ⁆ planeLie}
    (S : Finset Line)
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (γ) (centralOrdinarySubsetSign s hs S))
    (z : Fin s → ℂˣ) (flip : Fin s → Bool) (ε : Line → ℂ) (hε : ∀ q, ε q ^ 2 = 1) :
    let p (i : Fin s) := if flip i then planeOrthogonalReflectionPoint else planeOrthogonalDiagonalPoint (z i)
    let σ (i : Fin s) (a : Bool) := if flip i then !a else a
    let c (i : Fin s) (a : Bool) := if flip i then (1 : ℂ) else if a then ↑(z i) else ↑((z i)⁻¹)
    ∃ x : O →ₐ[ℂ] ℂ, (∀ i, x.comp ((γ) i).toAlgHom = p i) ∧
      (∀ q : Line, x (centralOrdinaryLineCharacter s hs q : O) = ε q) ∧
      ∀ u : Fin s → Bool × ℕ,
        atPoint x Z.coaction (R.basis u) =
          ((∏ q ∈ S, ε q) * ∏ i, c i (u i).1 ^ (2 + 2 * (u i).2)) •
            R.basis (fun i ↦ (σ i (u i).1, (u i).2)) := by
  intro p σ c
  obtain ⟨x, hx, hl⟩ := centralOrdinaryCompact_exists_factorPoint hs p ε hε
  refine ⟨x, hx, hl, ?_⟩
  intro u
  have hp (i : Fin s) (t a : Bool) :
      x ((γ) i (planeOrthogonalGenericMatrix (if t then 0 else 1) (if a then 0 else 1))) =
        if t = σ i a then c i a else 0 := by
    have he (j k : Fin 2) : x ((γ) i (planeOrthogonalGenericMatrix j k)) =
        (planeOrthogonalGenericMatrix.map (p i)) j k := by
      exact DFunLike.congr_fun (hx i) (planeOrthogonalGenericMatrix j k)
    rw [he]
    cases hs' : flip i
    · rw [show p i = planeOrthogonalDiagonalPoint (z i) by simp only [p, hs', Bool.false_eq_true, if_false],
        planeOrthogonalDiagonalPoint_matrix]
      cases t <;> cases a <;> simp [σ, c, hs', planeOrthogonalDiagonalMatrix]
    · rw [show p i = planeOrthogonalReflectionPoint by simp only [p, hs', if_true],
        planeOrthogonalReflectionPoint_matrix]
      cases t <;> cases a <;> simp [σ, c, hs', planeOrthogonalIsotropicForm]
  have hc : x (centralOrdinarySubsetSign s hs S : O) = ∏ q ∈ S, ε q := by
    rw [centralOrdinarySubsetSign]
    change x (GroupLike.valMonoidHom ℂ O (∏ q ∈ S, centralOrdinaryLineCharacter s hs q)) = _
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun q _ ↦ hl q
  rw [R.atPoint_basis_of_monomial (fun _ ↦ by decide) x σ c hp u, hc]

end ClassicalFPP.SectionFour
