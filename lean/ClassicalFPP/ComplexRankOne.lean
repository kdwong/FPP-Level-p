import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Tactic.Module

/-! Root vectors in the complex hyperbolic rank-one subalgebra. -/
noncomputable section
open LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP


/-- Root vectors for a complex hyperbolic factor in a Lie algebra with
invariant symmetric form. The vectors $e,f$ specify the split direction,
and the $e_i,f_i$ are the remaining root vectors in the same row.
Both the empty row and a nontrivial compact covering are allowed. -/
structure ComplexRankOne (g ι : Type) [LieRing g] [LieAlgebra ℂ g] where
  form : g →ₗ[ℂ] g →ₗ[ℂ] ℂ
  symm : ∀ X Y, form X Y = form Y X
  invariant : ∀ X Y Z, form X ⁅Y,Z⁆ = form ⁅X,Y⁆ Z
  e : g
  f : g
  ep : ι → g
  fp : ι → g
  pair : form e f = 1
  dual : ∀ i j, form (ep i) (fp j) = if i = j then 1 else 0
  triple : IsSl2Triple ⁅e,f⁆ e f
  positive : ∀ i, ⁅⁅e,f⁆,ep i⁆ = ep i
  negative : ∀ i, ⁅⁅e,f⁆,fp i⁆ = -fp i
  top : ∀ i, ⁅⁅ep i,fp i⁆,e⁆ = e
  bottom : ∀ i, ⁅⁅ep i,fp i⁆,f⁆ = -f
  commute_e : ∀ i, ⁅e,ep i⁆ = 0
  commute_f : ∀ i, ⁅f,fp i⁆ = 0
  vanish_e : ∀ i, ⁅⁅e,fp i⁆,e⁆ = 0
  vanish_f : ∀ i, ⁅⁅ep i,f⁆,f⁆ = 0

namespace ComplexRankOne
variable {g ι : Type} [LieRing g] [LieAlgebra ℂ g] (L : ComplexRankOne g ι)

def coroot := ⁅L.e,L.f⁆
def axis := L.e + L.f
def down (i : ι) := ⁅L.ep i,L.f⁆
def up (i : ι) := ⁅L.e,L.fp i⁆
def circle := (1/2 : ℂ) • L.coroot
local notation "E" => L.e
local notation "F" => L.f
local notation "H" => L.coroot
local notation "A" => L.axis
local notation "B" => L.form
local notation "P" i:arg => L.down i
local notation "Q" i:arg => L.up i

theorem coroot_e : ⁅H,E⁆ = (2:ℂ) • E := by
  rw [coroot,L.triple.lie_h_e_nsmul,two_smul,two_smul]

theorem coroot_f : ⁅H,F⁆ = -((2:ℂ) • F) := by
  rw [coroot,L.triple.lie_h_f_nsmul,two_smul,two_smul]

theorem circle_e : ⁅L.circle,E⁆ = E := by
  rw [circle,smul_lie,L.coroot_e,smul_smul]
  norm_num

theorem circle_f : ⁅L.circle,F⁆ = -F := by
  rw [circle,smul_lie,L.coroot_f,smul_neg,smul_smul]
  norm_num

theorem down_e (i : ι) : ⁅P i,E⁆ = L.ep i := by
  rw [down,← lie_skew,leibniz_lie,L.commute_e,zero_lie,zero_add,
    lie_skew,L.positive]

theorem up_f (i : ι) : ⁅Q i,F⁆ = -L.fp i := by
  rw [up,← lie_skew,leibniz_lie,L.commute_f,lie_zero,add_zero,
    ← lie_skew F E,neg_lie,L.negative,neg_neg]

theorem down_fp (i : ι) : ⁅P i,L.fp i⁆ = -F := by
  rw [down,← lie_skew,leibniz_lie,← lie_skew (L.fp i) F,L.commute_f,neg_zero,lie_zero,
    add_zero,← lie_skew (L.fp i) (L.ep i),neg_lie,L.bottom,neg_neg]

theorem up_ep (i : ι) : ⁅Q i,L.ep i⁆ = E := by
  rw [up,← lie_skew,leibniz_lie,← lie_skew (L.ep i) E,L.commute_e,neg_zero,zero_lie,
    zero_add,lie_skew,L.top]

end ComplexRankOne
end ClassicalFPP
