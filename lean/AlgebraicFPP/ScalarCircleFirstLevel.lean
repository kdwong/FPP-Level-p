import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleExtension
import AlgebraicFPP.ScalarCircleLevel
import AlgebraicFPP.ScalarCircleHermitian
import AlgebraicFPP.ScalarCircleInfinitesimal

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

/-- On passage to the extension the infinitesimal character is pulled
back by the projection of centers, and the Hermitian form on the whole
first level is carried to the corresponding form on the extended module. -/
theorem firstLevel_extension
    (D : CompactWeightData P)
    (γ : Representation ℂ J D.noncompact)
    (hγ : ∀ k t, γ (q (k,t)) = isotropyRepresentation R D k)
    (hq : Quotient R.pair.group Q.group q)
    (ht : Tangents R.pair Q q p d) (hs : Function.Surjective p)
    (hp : ∀ k t x, p (Q.adjoint (q (k,t)) x) = R.pair.adjoint k (p x))
    (hd : ∀ j x, d (Q.adjoint j x) = d x)
    {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (z : R.K) (hz : ∀ k, z * k = k * z)
    (had : ∀ x, R.pair.adjoint z x = x) (hn : z ^ n = 1)
    (hker : ∀ (k : R.K) (t : ℂˣ), q (k,t) = 1 →
      ∃ i : ℕ, k = z ^ i ∧ (t : ℂ) * ζ ^ i = 1)
    (hj : ∀ y, ∃ (k : WithConv (A →ₐ[ℝ] ℝ)) (t : ℂˣ),
      star (t : ℂ) * (t : ℂ) = 1 ∧ j y = q (realInclusion (P := P) R k,t))
    (hpr : ∀ x : l, ∃ x' : g, p (1 ⊗ₜ[ℝ] x) = 1 ⊗ₜ[ℝ] x')
    (hdr : ∀ x : l, star (d (1 ⊗ₜ[ℝ] x)) = -d (1 ⊗ₜ[ℝ] x))
    (X : HC.{0} R.pair) (hX : Simple X)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn (P := P) R X H)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g)) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction χ) :
    ∃ a : ℕ, a < n ∧ ∃ Y : HC.{0} Q, Simple Y ∧ ∃ e : X.obj.V ≃ₗ[ℂ] Y.obj.V,
      Extends q a X.obj.compactAction Y.obj.compactAction e ∧
      (∀ x v, Y.obj.lieAction x (e v) =
        e (X.obj.lieAction (p x) v) + ((a : ℂ) * d x) • e v) ∧
      HasInfinitesimalCharacter Y.obj.lieAction (χ.comp (centerProjection p d a hs)) ∧
      (letI : Module ℝ Y.obj.V := Module.restrictScalars ℝ ℂ Y.obj.V
       letI : IsScalarTower ℝ ℂ Y.obj.V := IsScalarTower.restrictScalars ℝ ℂ Y.obj.V
       IsHermitianHarishChandraModule Q j Y.obj.compactAction Y.obj.lieAction (transport e H)) ∧
      ∀ c : ℝ, level R D q a Y γ c = (firstLevel R D X).map e.toLinearMap ∧
        (IndefiniteOn (transport e H) (level R D q a Y γ c) ↔
          IndefiniteOn H (firstLevel R D X)) := by
  obtain ⟨a,ha,Y,hY,e,he,hl⟩ := exists_extension (P := P) (R := R) Q q p d
    hq ht hs hp hd hζ z hz had hn hker X hX
  refine ⟨a,ha,Y,hY,e,he,hl,infinitesimal_extension p d a _ _ e hl hs hχ,
    hermitian_extension (P := P) R j q p d hj hpr hdr X Y a e he hl H hH,?_⟩
  intro c
  have h := level_eq (P := P) (R := R) (D := D) (X := X) (Y := Y)
    (q := q) (e := e) (a := a) (γ := γ) he hq.onto hγ c
  exact ⟨h,by rw [h]; exact indefinite_iff e H _⟩

end ABPTV.ScalarCircle
end ClassicalFPP
