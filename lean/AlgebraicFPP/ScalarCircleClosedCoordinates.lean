import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleMatrixCharacter
import ClassicalFPP.SectionTenSubgroup

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
open Langlands.LinearAlgebraicGroups

open TauCeti.GeneralLinear Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K J : Type} [Group K] [Group J] (G : ComplexAffineGroup K)
  (F : ComplexAffineGroup J) (ρ : Representation ℂ K (Fin n → ℂ))
  (τ : Representation ℂ J (Fin n → ℂ))

/-- The representation is a closed immersion in the general linear
group. Equivalently, restriction of regular functions is surjective. -/
def ClosedColumns : Prop :=
  ∃ r : coordinateHopfAlgebra ℂ n →ₐc[ℂ] F.Coord, Function.Surjective r ∧
    ∀ j i k, F.point j (r (genericMatrix ℂ n i k)) = LinearMap.toMatrix' (τ j) i k

theorem ClosedColumns.faithful (h : ClosedColumns F τ) :
    Function.Injective τ := by
  obtain ⟨r,hr,he⟩ := h
  intro j k hj
  have e : (F.point j).comp r.toAlgHom = (F.point k).comp r.toAlgHom := by
    apply coordinateHopfAlgebra_algHom_ext ℂ n
    intro a b
    change F.point j (r (genericMatrix ℂ n a b)) = F.point k (r (genericMatrix ℂ n a b))
    rw [he,he,hj]
  apply F.point.injective
  apply AlgHom.ext
  intro b
  obtain ⟨a,rfl⟩ := hr b
  exact AlgHom.congr_fun e a

theorem ClosedColumns.restrict {B S : Type} [CommRing B] [HopfAlgebra ℂ B]
    (h : ClosedColumns F τ) (p : S → B →ₐ[ℂ] ℂ)
    (hB : ∀ x y, (∀ s, p s x = p s y) → x = y)
    (R : coordinateHopfAlgebra ℂ n →ₐc[ℂ] B) (f : S → J)
    (hf : ∀ s i k, p s (R (genericMatrix ℂ n i k)) = LinearMap.toMatrix' (τ (f s)) i k) :
    ∃ r : F.Coord →ₐc[ℂ] B,
      (Function.Surjective R → Function.Surjective r) ∧
      ∀ s b, p s (r b) = F.point (f s) b := by
  obtain ⟨u,hu,he⟩ := h
  have e (s) : (p s).comp R.toAlgHom = (F.point (f s)).comp u.toAlgHom := by
    apply coordinateHopfAlgebra_algHom_ext ℂ n
    intro a b
    change p s (R (genericMatrix ℂ n a b)) = F.point (f s) (u (genericMatrix ℂ n a b))
    rw [he,hf]
  have hk : RingHom.ker u.toAlgHom.toRingHom ≤ RingHom.ker R.toAlgHom.toRingHom := by
    intro x hx
    change u x = 0 at hx
    change R x = 0
    apply hB
    intro s
    have ht : p s (R x) = F.point (f s) (u x) := AlgHom.congr_fun (e s) x
    rw [ht,hx,map_zero,map_zero]
  obtain ⟨r,hr⟩ := SectionTen.bialgebra_factor u hu R hk
  have rh (x) : r (u x) = R x := DFunLike.congr_fun hr x
  refine ⟨r,?_,?_⟩
  · intro hR b
    obtain ⟨x,rfl⟩ := hR b
    exact ⟨u x,rh x⟩
  · intro s b
    obtain ⟨x,rfl⟩ := hu b
    rw [rh]
    exact AlgHom.congr_fun (e s) x

end ABPTV.ScalarCircle
end ClassicalFPP
