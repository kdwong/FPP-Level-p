import SharedGK.Modules.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import AlgebraicFPP.ScalarCircleDeterminant
import AlgebraicFPP.ScalarCircleIsotropy
import AlgebraicFPP.ScalarCircleRealPoint
import AlgebraicFPP.ScalarCircleTangent
import AlgebraicFPP.ScalarCircleFirstLevel

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory LieAlgebra
namespace ABPTV.ScalarCircle
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g J l C : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} (R : P.pairCoordinates.Presentation)
  [Group J] [Group C] [LieRing l] [LieAlgebra ℝ l]
  {Q : HarishChandraPair J (ℂ ⊗[ℝ] l)} (j : C →* J)
  (q : R.K × ℂˣ →* J) (p : (ℂ ⊗[ℝ] l) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g))
  (d : (ℂ ⊗[ℝ] l) →ₗ⁅ℂ⁆ ℂ)

/-- Extension of a simple Hermitian module across the central scalars of
a determinant-one pair. Every compact isotypic space on the first
noncompact level is transported with its Hermitian form. -/
theorem firstLevel_of_determinant {n : ℕ} [NeZero n]
    (E : Determinant R.pair.group Q.group q n)
    (D : CompactWeightData P)
    (hsur : Function.Surjective p)
    (hp : ∀ k t x, p (Q.adjoint (q (k,t)) x) = R.pair.adjoint k (p x))
    (hd : ∀ j x, d (Q.adjoint j x) = d x)
    (hpT : ∀ X, p (Q.embedding (coordinateTangentMap E.r X)) = R.pair.embedding X)
    (hdT : ∀ X, d (Q.embedding (coordinateTangentMap E.r X)) = 0)
    (hps : p (Q.embedding (axis Q.group E.scalar)) = 0)
    (hds : d (Q.embedding (axis Q.group E.scalar)) = 1)
    (hu : ∀ c, star (E.det (j c) : ℂ) * (E.det (j c) : ℂ) = 1)
    (σ : J →* J) (hj : ∀ c, σ (j c) = j c)
    (he : ∀ k, σ (q (k,1)) = q (R.pointsEquiv.symm
      ((CoordinateConjugation.complexification A).point (R.pointsEquiv k)),1))
    (hs : ∀ t : ℂˣ, star (t : ℂ) * (t : ℂ) = 1 → σ (q (1,t)) = q (1,t))
    (hpr : ∀ x : l, ∃ x' : g, p (1 ⊗ₜ[ℝ] x) = 1 ⊗ₜ[ℝ] x')
    (hdr : ∀ x : l, star (d (1 ⊗ₜ[ℝ] x)) = -d (1 ⊗ₜ[ℝ] x))
    (X : HC.{0} R.pair) (hX : Simple X)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn (P := P) R X H)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g)) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction χ) :
    ∃ γ : Representation ℂ J D.noncompact,
    (∀ k t, γ (q (k,t)) = isotropyRepresentation R D k) ∧
    ∃ a : ℕ, a < n ∧ ∃ Y : HC.{0} Q, Simple Y ∧ ∃ e : X.obj.V ≃ₗ[ℂ] Y.obj.V,
      Extends q a X.obj.compactAction Y.obj.compactAction e ∧
      (∀ x v, Y.obj.lieAction x (e v) =
        e (X.obj.lieAction (p x) v) + ((a : ℂ) * d x) • e v) ∧
      HasInfinitesimalCharacter Y.obj.lieAction (χ.comp (centerProjection p d a hsur)) ∧
      (letI : Module ℝ Y.obj.V := Module.restrictScalars ℝ ℂ Y.obj.V
       letI : IsScalarTower ℝ ℂ Y.obj.V := IsScalarTower.restrictScalars ℝ ℂ Y.obj.V
       IsHermitianHarishChandraModule Q j Y.obj.compactAction Y.obj.lieAction (transport e H)) ∧
      ∀ c : ℝ, level R D q a Y γ c = (firstLevel R D X).map e.toLinearMap ∧
        (IndefiniteOn (transport e H) (level R D q a Y γ c) ↔
          IndefiniteOn H (firstLevel R D X)) := by
  let ζ := ((Complex.isPrimitiveRoot_exp n (NeZero.ne n)).isUnit (NeZero.ne n)).unit
  have hζ : IsPrimitiveRoot ζ n := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).isUnit_unit
    (NeZero.ne n)
  obtain ⟨z,hzq,hz,hn,hker⟩ := E.central hζ
  have had (x) : R.pair.adjoint z x = x := by
    obtain ⟨y,rfl⟩ := hsur x
    rw [← hp z 1 y,hzq,hp,map_one]
    rfl
  obtain ⟨γ,hγ⟩ := isotropy_extension R q D E.surjective z (ζ : ℂ) had hker
  have hδ (t : ℂˣ) : Q.group.point (q (1,t)) (E.δ : Q.group.Coord) = (t : ℂ) ^ n := by
    rw [E.value, E.degree, Units.val_pow_eq_pow_val]
  have ht := tangents_of_determinant R.pair Q q p d E.r E.onto E.subgroup E.scalar
    E.axis_value E.δ hδ E.kernel hpT hdT hps hds
  have hreal := lift_real R j q E.surjective E.injective E.det E.degree hu σ hj he hs
  exact ⟨γ,hγ,firstLevel_extension (Q := Q) R j q p d D γ hγ (E.quotient hζ) ht
    hsur hp hd (IsPrimitiveRoot.coe_units_iff.mpr hζ) z hz had hn hker hreal
    hpr hdr X hX H hH χ hχ⟩

end ABPTV.ScalarCircle
end ClassicalFPP
