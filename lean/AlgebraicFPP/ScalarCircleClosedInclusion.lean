import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleClosedCoordinates
import AlgebraicFPP.ScalarCircleColumnLine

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

variable (hG : ClosedColumns G ρ) (hF : ClosedColumns F τ)

include hF in
theorem scalar_extension
    (hi : ∀ k, ∃ j, τ j = ρ k)
    (hs : ∀ t : ℂˣ, ∃ j, τ j = (t : ℂ) • 1) :
    ∃ q : K × ℂˣ →* J, ∀ k t, τ (q (k,t)) = (t : ℂ) • ρ k := by
  choose u hu using hi
  choose v hv using hs
  let f (w : K × ℂˣ) := v w.2 * u w.1
  have e (k) (t : ℂˣ) : τ (f (k,t)) = (t : ℂ) • ρ k := by
    change τ (v t * u k) = _
    rw [map_mul,hu,hv,smul_mul_assoc,one_mul]
  let q : K × ℂˣ →* J :=
    { toFun := f
      map_one' := by
        apply ClosedColumns.faithful F τ hF
        change τ (f (1,1)) = τ 1
        rw [e,Units.val_one,one_smul,map_one,map_one]
      map_mul' := by
        rintro ⟨k,t⟩ ⟨l,s⟩
        apply ClosedColumns.faithful F τ hF
        change τ (f (k*l,t*s)) = τ (f (k,t) * f (l,s))
        rw [e,map_mul τ,e,e,Units.val_mul,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul] }
  exact ⟨q,e⟩

variable (q : K × ℂˣ →* J) (hq : ∀ k t, τ (q (k,t)) = (t : ℂ) • ρ k)

include hG hF hq in
theorem closed_inclusion :
    ∃ r : F.Coord →ₐc[ℂ] G.Coord, Function.Surjective r ∧
      ∀ k b, G.point k (r b) = F.point (q (k,1)) b := by
  obtain ⟨R,hR,he⟩ := hG
  obtain ⟨r,hr,hi⟩ := ClosedColumns.restrict F τ hF G.point (fun _ _ h ↦ G.separates h) R
    (fun k ↦ q (k,1)) (fun k i j ↦ by rw [he,hq,Units.val_one,one_smul])
  exact ⟨r,hr hR,hi⟩

include hF hq in
theorem scalar_inclusion :
    ∃ s : F.Coord →ₐc[ℂ] DiagonalLaurentCoordinate (Fin 1),
      ∀ (z : Fin 1 → ℂˣ) b, SectionFour.diagonalLaurentEvaluation 1 z (s b) =
        F.point (q (1,z 0)) b := by
  obtain ⟨R,hR⟩ := scalar_coordinates n
  have hf (z : Fin 1 → ℂˣ) (i j : Fin n) :
      SectionFour.diagonalLaurentEvaluation 1 z (R (genericMatrix ℂ n i j)) =
        LinearMap.toMatrix' (τ (q (1,z 0))) i j := by
    rw [hR,hq,map_one,map_smul,LinearMap.toMatrix'_one,Matrix.smul_apply,smul_eq_mul]
  obtain ⟨s,_,hs⟩ := ClosedColumns.restrict F τ hF (SectionFour.diagonalLaurentEvaluation 1)
    (diagonalLaurentEvaluation_separating 1) R (fun z ↦ q (1,z 0)) hf
  exact ⟨s,hs⟩

end ABPTV.ScalarCircle
end ClassicalFPP
