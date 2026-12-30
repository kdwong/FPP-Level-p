import AlgebraicFPP.Symplectic.QuaternionicCompactTrace
import ClassicalFPP.SectionFiveQuaternionicCoordinateWeights

/-! The compact radical of the Siegel parabolic has trace
\(p+1\) on each top axis and \(q+1\) on each bottom axis. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Contents
attribute [local instance 100] LieRing.ofAssociativeRing

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "I" => Fin p ⊕ Fin q
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "H" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q
local notation "a₀" => originalQuaternionicCompactCartanBasis p q
local notation "b" => originalQuaternionicFullWeightBasis p q
private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

open SymplecticSum
local notation "f" => originalQuaternionicCompactCartanEquiv p q
local notation "g" => (originalQuaternionicCartanEquiv p q).symm
  (quaternionicFullCartanParameter ε hε (fun _ ↦ 1))
local notation "L" => (fun _ : Fin p ↦ (1 : ℝ))
local notation "R" => (fun _ : Fin q ↦ (1 : ℝ))

theorem constant_factors : (f) (g) =
    (symplecticDiagonalParameter (L),symplecticDiagonalParameter (R)) := by
  have he (i : I) := originalQuaternionicCompactCartanBasis_repr_parameter p q
    (fun _ ↦ 1) i
  apply Prod.ext
  · apply (minusculeCartanEquiv («I» := Fin p)).injective
    rw [symplecticDiagonalParameter_coordinates]
    funext i
    have hi := he (.inl i)
    rw [originalQuaternionicCompactCartanBasis_repr] at hi
    exact hi
  apply (minusculeCartanEquiv («I» := Fin q)).injective
  rw [symplecticDiagonalParameter_coordinates]
  funext i
  have hi := he (.inr i)
  rw [originalQuaternionicCompactCartanBasis_repr] at hi
  exact hi

private theorem constant_compact_sum (Y : T) :
    (∑ γ : (T).root, if 0 < (γ.val (g)).re then γ.val Y else 0) =
      compactRow (L) ((f) Y).1 + compactRow (R) ((f) Y).2 := by
  let F := fun γ : (T).root ↦ if 0 < (γ.val (g)).re then γ.val Y else 0
  rw [← Equiv.sum_comp (originalQuaternionicCompactRootEquiv p q) F,Fintype.sum_sum_type]
  simp only [F,originalQuaternionicCompactRoot_inl_apply,
    originalQuaternionicCompactRoot_inr_apply,constant_factors,compactRow]

theorem siegel_compact_trace (i : I) :
    (∑ γ : (T).root, if 0 < (γ.val (g)).re then γ.val ((a₀) i) else 0) =
      Sum.elim (fun _ : Fin p ↦ (p : ℂ) + 1) (fun _ : Fin q ↦ (q : ℂ) + 1) i := by
  rw [constant_compact_sum]
  have hl := congrArg Prod.fst (originalQuaternionicCompactCartanBasis_coordinates p q i)
  have hr := congrArg Prod.snd (originalQuaternionicCompactCartanBasis_coordinates p q i)
  cases i with
  | inl i =>
    let y := (f) ((a₀) (.inl i))
    rw [compactRow_single (L) (fun _ ↦ zero_lt_one) y.1 i hl,
      compactRow_zero (R) y.2 hr,add_zero]
    simp [traceEntry]
  | inr i =>
    let y := (f) ((a₀) (.inr i))
    rw [compactRow_zero (L) y.1 hl,
      compactRow_single (R) (fun _ ↦ zero_lt_one) y.2 i hr,zero_add]
    simp [traceEntry]

end ClassicalFPP.SectionFive.Contents
