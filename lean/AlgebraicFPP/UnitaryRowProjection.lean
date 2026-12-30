import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixCompactUnitaryDefining
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open Matrix TauCeti.GeneralLinear

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
  (r : coordinateHopfAlgebra ℂ n →ₐ[ℂ] A)
  (hr : Function.Surjective r)
  (U : Matrix (Fin n) (Fin n) A)
  (hu : (genericMatrix ℂ n).map r = U)

include hr hu in
/-- The matrix coefficients of a closed linear representation determine
a morphism out of its coordinate algebra. -/
theorem column_point_ext {C : Type} [CommRing C] [Algebra ℂ C]
    (p q : A →ₐ[ℂ] C) (h : U.map p = U.map q) : p = q := by
  have he : p.comp r = q.comp r := by
    apply coordinateHopfAlgebra_algHom_ext ℂ n
    intro i j
    rw [← hu] at h
    exact congrArg (fun Z : Matrix (Fin n) (Fin n) C ↦ Z i j) h
  apply AlgHom.ext
  intro a
  obtain ⟨z,rfl⟩ := hr a
  exact AlgHom.congr_fun he z

include hr hu in
/-- A polynomial matrix with determinant one which carries a separating
family of points into the group gives a regular self-map of the group. -/
theorem column_restriction {X : Type} (p : X → A →ₐ[ℂ] ℂ)
    (hp : ∀ a b, (∀ x, p x a = p x b) → a = b)
    (T : Matrix (Fin n) (Fin n) A) (ht : T.det = 1)
    (h : ∀ x, ∃ q : A →ₐ[ℂ] ℂ, T.map (p x) = U.map q) :
    ∃ f : A →ₐ[ℂ] A, U.map f = T := by
  let L := Matrix.GeneralLinearGroup.mk'' T (by rw [ht]; exact isUnit_one)
  let F := (generalLinearToPoint (R := ℂ) n L).ofConv
  have hf (i j) : F (genericMatrix ℂ n i j) = T i j :=
    generalLinearToPoint_apply (R := ℂ) n L i j
  have hk : RingHom.ker r.toRingHom ≤ RingHom.ker F.toRingHom := by
    intro a ha
    change r a = 0 at ha
    change F a = 0
    apply hp
    intro x
    obtain ⟨q,hq⟩ := h x
    have he : (p x).comp F = q.comp r := by
      apply coordinateHopfAlgebra_algHom_ext ℂ n
      intro i j
      change p x (F (genericMatrix ℂ n i j)) = q (r (genericMatrix ℂ n i j))
      rw [hf]
      rw [← hu] at hq
      exact congrArg (fun Z : Matrix (Fin n) (Fin n) ℂ ↦ Z i j) hq
    exact (AlgHom.congr_fun he a).trans (by rw [AlgHom.comp_apply,ha,map_zero,map_zero])
  let f := r.liftOfSurjective hr F hk
  refine ⟨f,?_⟩
  rw [← hu]
  ext i j
  exact (AlgHom.congr_fun (AlgHom.liftOfSurjective_comp r hr F hk)
    (genericMatrix ℂ n i j)).trans (hf i j)

end ClassicalFPP.CompactFactor
