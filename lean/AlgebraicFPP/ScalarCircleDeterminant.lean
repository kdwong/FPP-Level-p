import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleQuotient
import AlgebraicFPP.ScalarCircleGenerators
import AlgebraicFPP.ScalarCircleDifferential
import AlgebraicFPP.ScalarCircleSubgroup
import AlgebraicFPP.ScalarCircleKernel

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

variable {K J : Type} [Group K] [Group J]

/-- A compact complex group with its determinant character, its
determinant-one subgroup and its central scalar torus. The equations
are on the coordinate rings and their complex points. -/
structure Determinant (G : ComplexAffineGroup K) (F : ComplexAffineGroup J)
    (q : K × ℂˣ →* J) (n : ℕ) where
  det : J →* ℂˣ
  δ : F.Coordˣ
  value (j : J) : F.point j (δ : F.Coord) = (det j : ℂ)
  degree (k : K) (t : ℂˣ) : det (q (k,t)) = t ^ n
  r : F.Coord →ₐc[ℂ] G.Coord
  onto : Function.Surjective r
  subgroup (k : K) (b : F.Coord) : G.point k (r b) = F.point (q (k,1)) b
  kernel (x : F.Coord) : r x = 0 → ∃ b, x = ((δ : F.Coord) - 1) * b
  scalar : F.Coord →ₐc[ℂ] DiagonalLaurentCoordinate (Fin 1)
  axis_value (z : Fin 1 → ℂˣ) (b : F.Coord) :
    SectionFour.diagonalLaurentEvaluation 1 z (scalar b) = F.point (q (1,z 0)) b
  generators : Set F.Coord
  generate : Algebra.adjoin ℂ generators = ⊤
  weight : ∀ b ∈ generators, Homogeneous F q b

namespace Determinant
variable {G : ComplexAffineGroup K} {F : ComplexAffineGroup J} {q : K × ℂˣ →* J}
  {n : ℕ} (E : Determinant G F q n)

include E in
theorem injective : Function.Injective (fun k ↦ q (k,1)) :=
  (point_kernel G F q E.r E.onto E.subgroup E.δ E.kernel).1

theorem det_one (j : J) (hj : E.det j = 1) : ∃ k, q (k,1) = j :=
  (point_kernel G F q E.r E.onto E.subgroup E.δ E.kernel).2 j (by
    rw [E.value,hj,Units.val_one])

include E in
theorem regular_power (b : ℤ) :
    ∃ x : F.Coord, ∀ k t, F.point (q (k,t)) x = (((t ^ n) ^ b : ℂˣ) : ℂ) := by
  refine ⟨↑(E.δ ^ b),fun k t ↦ ?_⟩
  let u := Units.map (F.point (q (k,t))).toMonoidHom
  have h : u E.δ = t ^ n := Units.ext ((E.value _).trans (congrArg Units.val (E.degree k t)))
  change ((u (E.δ ^ b) : ℂˣ) : ℂ) = _
  rw [map_zpow,h]

variable [NeZero n]

include E in
theorem surjective : Function.Surjective q := onto_of_determinant q E.det E.degree E.det_one

include E in
theorem central {ζ : ℂˣ} (hζ : IsPrimitiveRoot ζ n) :
    ∃ z : K, q (z,1) = q (1,ζ) ∧ (∀ k, z * k = k * z) ∧ z ^ n = 1 ∧
      ∀ (k : K) (t : ℂˣ), q (k,t) = 1 → ∃ i : ℕ, k = z ^ i ∧
        (t : ℂ) * (ζ : ℂ) ^ i = 1 :=
  cyclic_kernel q hζ E.det E.degree E.injective E.det_one

include E in
theorem quotient {ζ : ℂˣ} (hζ : IsPrimitiveRoot ζ n) : Quotient G F q := by
  obtain ⟨z,hz,_⟩ := E.central hζ
  refine quotient_of_determinant F q G hζ E.surjective (fun b ↦ ⟨E.r b,fun k ↦ E.subgroup k b⟩)
    ?_ ⟨z,hz⟩ E.regular_power (homogeneous_span F q E.generators E.generate E.weight)
  intro c
  obtain ⟨b,rfl⟩ := E.onto c
  exact ⟨b,fun k ↦ (E.subgroup k b).symm⟩

end Determinant

end ABPTV.ScalarCircle
end ClassicalFPP
