import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleDifferential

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

open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I K J : Type} [Fintype I] [DecidableEq I] [Group K] [Group J]
  (F : ComplexAffineGroup J) (q : K × ℂˣ →* J)
  (ρ : Representation ℂ K (I → ℂ)) (τ : Representation ℂ J (I → ℂ))

def matrixCharacter : J →* ℂˣ :=
  (LinearMap.det.comp τ).toHomUnits

theorem regular_matrixCharacter (hr : F.IsRational τ) :
    F.Regular fun j ↦ (matrixCharacter τ j : ℂ) := by
  choose a ha using fun i k : I ↦
    hr.2 (Pi.single k 1) (LinearMap.proj i)
  let U : Matrix I I F.Coord := Matrix.of a
  refine ⟨U.det,fun j ↦ ?_⟩
  have e : (F.point j).mapMatrix U = LinearMap.toMatrix' (τ j) := by
    ext i k
    exact ha i k j
  rw [AlgHom.map_det,e,LinearMap.det_toMatrix']
  rfl

theorem matrixCharacter_degree
    (hq : ∀ k t, τ (q (k,t)) = (t : ℂ) • ρ k)
    (hd : ∀ k, LinearMap.det (ρ k) = 1) (k : K) (t : ℂˣ) :
    matrixCharacter τ (q (k,t)) = t ^ Fintype.card I := by
  apply Units.ext
  change LinearMap.det (τ (q (k,t))) = ((t ^ Fintype.card I : ℂˣ) : ℂ)
  rw [hq,LinearMap.det_smul,hd,Module.finrank_pi,mul_one,Units.val_pow_eq_pow_val]

end ABPTV.ScalarCircle
end ClassicalFPP
