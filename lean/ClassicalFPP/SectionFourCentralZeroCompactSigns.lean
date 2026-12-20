import ClassicalFPP.SectionFourCentralZeroCompactRestriction
import ClassicalFPP.SectionFourCentralZeroFibreLineWeight
import ClassicalFPP.SectionFourCentralResidualUniversalColumn
import ClassicalFPP.SectionFourCentralOrdinaryLineCharacters
import ClassicalFPP.SectionFourCentralResidualCompactMatrix

/-! The full common compact action on the prescribed zero-content
factor is the diagonal action of the actual line signs. -/

noncomputable section
open Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFour

variable {n s j b : ℕ} (mu : Fin n → ℤ)
  (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i =
    if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "c" => signedContent mu
local notation "e" => zeroContentProductAxes c
local notation "r" => (contentLevelIndexSet c 0).card
local notation "axes" => (fun i : Fin r ↦ (e).symm (.inr i))

include hlen hform

/-- Ordered zero-content axes are precisely the actual unpaired line
factors of the ordinary Levi. -/
def centralZeroLineEquiv : Fin r ≃ centralOrdinaryLineIndices (n := n) s :=
  (finCongr (central_normal_zero_fibre_counts mu hlen hform).2.2).trans
    (centralOrdinaryLineEquiv s (by omega) hlen)

theorem centralZeroLineEquiv_val (i : Fin r) :
    (centralZeroLineEquiv mu hlen hform i).val.val = s + i.val := by
  rfl

variable (hs : 2 * s ≤ n)
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "rho" => centralOriginalCommonOrdinaryComplexRestriction s hs mu

/-- The ith actual coordinate sign on the full common compact Cartan. -/
def centralZeroLineCharacter (i : Fin r) : GroupLike ℂ T :=
  let chi := centralOrdinaryLineCharacter s hs (centralZeroLineEquiv mu hlen hform i)
  ⟨(rho) (chi : O), chi.isGroupLikeElem_val.map (rho)⟩

theorem centralZeroLineCharacter_square (i : Fin r) :
    (centralZeroLineCharacter mu hlen hform hs i : T) ^ 2 = 1 := by
  change ((rho) (centralOrdinaryLineCharacter s hs (centralZeroLineEquiv mu hlen hform i) : O)) ^ 2 = 1
  rw [← map_pow, centralOrdinaryLineCharacter_square, map_one]

/-- The residual diagonal coefficient is the actual universal sign
coefficient on the corresponding original real line. -/
theorem centralZeroAxis_diagonal_eq_lineCharacter (i : Fin r) :
    centralOrdinaryCompactFiberAssembly s hs (centralOrdinaryComplexFiberCoefficient s hs)
      ((axes) i) ((axes) i) =
        (centralOrdinaryLineCharacter s hs (centralZeroLineEquiv mu hlen hform i) : O) := by
  let q := centralZeroLineEquiv mu hlen hform i
  let a := centralOrdinaryLineAxis s hs q
  have hpos : ((axes) i).val = s + i.val := by
    exact (congrArg Fin.val (zeroContentProductAxes_zero c i)).trans
      ((central_normal_zero_fibre_line_weight mu hlen hform).2 i).1
  have ha : a.val = (axes) i := by
    apply Fin.ext
    change q.val.val = ((axes) i).val
    exact (centralZeroLineEquiv_val mu hlen hform i).trans hpos.symm
  change centralOrdinaryCompactFiberAssembly s hs (centralOrdinaryComplexFiberCoefficient s hs)
      ((axes) i) ((axes) i) = centralOrdinaryComplexFiberCoefficient s hs q.val a a
  exact (congrArg (fun k : Fin n ↦
    centralOrdinaryCompactFiberAssembly s hs (centralOrdinaryComplexFiberCoefficient s hs) k k)
    ha).symm.trans (centralFiberAssembly_fiber_entry s hs
      (centralOrdinaryComplexFiberCoefficient s hs) q.val a a)

/-- The original defining representation of the zero-content compact
factor restricts to the diagonal family of the actual line characters. -/
theorem centralZeroCompactRestriction_native_diagonal :
    ((compactUniversalCayleyMatrix r).toBlocks₂₂).map (centralZeroCompactRestriction s hs mu) =
      Matrix.diagonal (fun i : Fin r ↦ (centralZeroLineCharacter mu hlen hform hs i : T)) := by
  rw [centralZeroCompactRestriction_nativeMatrix]
  ext i k
  let x := (compactUniversalCayleyMatrix n).toBlocks₂₂ ((axes) i) ((axes) k)
  have hpoint : (centralOriginalCommonComplexRestriction s hs mu) x =
      (rho) ((centralOriginalOrdinaryComplexRestriction s hs) x) :=
    (congrArg (fun f : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐc[ℂ] T ↦ f x)
      (centralOriginalCommonOrdinaryComplex_comp s hs mu)).symm
  have hkpos : ((axes) k).val = s + k.val := by
    exact (congrArg Fin.val (zeroContentProductAxes_zero c k)).trans
      ((central_normal_zero_fibre_line_weight mu hlen hform).2 k).1
  have hkbound : s ≤ ((axes) k).val ∧ ((axes) k).val < n - s := by
    have hcard := (central_normal_zero_fibre_counts mu hlen hform).2.2
    have hlt := k.isLt
    omega
  have hcol := centralOrdinaryUniversal_native_residual_column s hs ((axes) k) ((axes) i) hkbound
  have hsigne := centralZeroAxis_diagonal_eq_lineCharacter mu hlen hform hs k
  change (centralOriginalCommonComplexRestriction s hs mu) x = _
  calc
    _ = (rho) ((centralOriginalOrdinaryComplexRestriction s hs) x) := hpoint
    _ = (rho) (if (axes) i = (axes) k then
        centralOrdinaryCompactFiberAssembly s hs (centralOrdinaryComplexFiberCoefficient s hs)
          ((axes) k) ((axes) k) else 0) := congrArg (rho) hcol
    _ = _ := by
      rw [hsigne]
      by_cases hik : i = k
      · subst k
        simp [centralZeroLineCharacter, Matrix.diagonal_apply]
      · have haxes : (axes) i ≠ (axes) k :=
          fun he ↦ hik (Sum.inr.inj ((e).symm.injective he))
        simp [if_neg haxes, Matrix.diagonal_apply, hik]

end ClassicalFPP.SectionFour
