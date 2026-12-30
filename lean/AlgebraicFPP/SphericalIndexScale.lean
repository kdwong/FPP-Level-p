import AlgebraicFPP.SphericalSigns
import ClassicalFPP.SectionNineFactorIndex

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
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

open SectionFour
variable {Γ : PairConjugation P} {J : HC.{0} R.pair} {U : CompactType A}


/-- Two normalizations which are nonnegative on the fixed type differ
by a positive factor, since the comparison has a positive base vector. -/
theorem SphericalComparison.scale_pos_of_base (M : SphericalComparison R Γ J U τ ν d)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    {c : ℝ} (h : M.form = pairFormRealScale H c)
    (hpos : ∀ u ∈ U.isotypic (inCoordinates R J).coaction, 0 ≤ (H.toForm u u).re) :
    0 < c := by
  have h₀ := M.positive
  rw [h,pairFormRealScale_apply] at h₀
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h₀
  exact pos_of_mul_pos_left h₀ (hpos M.base M.base.property)

/-- The whole negative index on the multiplicity space survives passage
from the normalized trace pairing to the prescribed Hermitian form. -/
theorem SphericalComparison.transfer_index (M : SphericalComparison R Γ J U τ ν d)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    {c : ℝ} (h : M.form = pairFormRealScale H c)
    (hpos : ∀ u ∈ U.isotypic (inCoordinates R J).coaction, 0 ≤ (H.toForm u u).re)
    {r : ℕ} (hr : NegativeIndexAtLeast M.form.toForm J.obj.compactAction (R.action τ.action) r) :
    NegativeIndexAtLeast H.toForm J.obj.compactAction (R.action τ.action) r := by
  have hc := M.scale_pos_of_base H h hpos
  obtain ⟨f,hf⟩ := hr
  refine ⟨f,fun x hx ↦ ?_⟩
  have he : traceValue M.form.toForm (f x) = c * traceValue H.toForm (f x) := by
    rw [traceValue,traceValue,Finset.mul_sum,h]
    apply Finset.sum_congr rfl
    intro i _
    rw [pairFormRealScale_apply]
    simp
  have ht := hf x hx
  rw [he] at ht
  exact neg_of_mul_neg_right ht hc.le

end SectionNine
end ClassicalFPP
