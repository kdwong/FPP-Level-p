import SharedGK.Modules.Basic
import AlgebraicFPP.CompactPointSurjection
import ClassicalFPP.SectionTenHaarPositive

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace CompactQuotient

open MeasureTheory TopologicalSpace SectionTen CompactHecke
variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  (K : CompactRealization B) (r : A →ₐc[ℝ] B)

local notation "s" => Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r
local notation "ε" => K.complexPoints

/-- The real point of the image of a compact element. -/
def imagePoint (k : K.K) : A →ₐ[ℝ] ℝ :=
  (K.point k).ofConv.comp r.toAlgHom

theorem image_eval (k : K.K) (z : ℂ) (a : A) :
    ((ε) k).ofConv ((s) (z ⊗ₜ[ℝ] a)) = z * (imagePoint K r k a : ℂ) := by
  change complexPoint B (K.point k).ofConv (z ⊗ₜ[ℝ] r a) = _
  rw [complexPoint_tmul]
  rfl

theorem image_points (k l : K.K) (h : imagePoint K r k = imagePoint K r l) :
    pointPullback (F := ℂ) (s) ((ε) k) = pointPullback (s) ((ε) l) := by
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  change ((ε) k).ofConv ((s) a) = ((ε) l).ofConv ((s) a)
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z x => rw [image_eval,image_eval,h]

end CompactQuotient
end ABPTV
end ClassicalFPP
