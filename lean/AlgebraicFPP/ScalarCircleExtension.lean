import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleAction
import AlgebraicFPP.ScalarCircleLie
import AlgebraicFPP.ExtensionMultiplicities
import AlgebraicFPP.ScalarCircleCharacter
import AlgebraicFPP.ScalarCircleRational

/-! Extension across the scalar circle in the category of Harish–Chandra modules. -/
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

variable {A g J l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} [R : P.pairCoordinates.Presentation]
  [Group J] [LieRing l] [LieAlgebra ℂ l] (Q : HarishChandraPair J l)
  (q : R.K × ℂˣ →* J) (p : l →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g)) (d : l →ₗ⁅ℂ⁆ ℂ)

/-- A simple Harish–Chandra module extends across a scalar circle whose
intersection with the original compact group is finite cyclic. The scalar
character may be chosen with exponent between zero and n − 1. -/
theorem exists_extension (hq : Quotient R.pair.group Q.group q)
    (ht : Tangents R.pair Q q p d) (hs : Function.Surjective p)
    (hp : ∀ k t x, p (Q.adjoint (q (k,t)) x) = R.pair.adjoint k (p x))
    (hd : ∀ j x, d (Q.adjoint j x) = d x)
    {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (z : R.K) (hz : ∀ k, z * k = k * z)
    (had : ∀ x, R.pair.adjoint z x = x) (hn : z ^ n = 1)
    (hker : ∀ (k : R.K) (t : ℂˣ), q (k,t) = 1 →
      ∃ i : ℕ, k = z ^ i ∧ (t : ℂ) * ζ ^ i = 1)
    (X : HC.{0} R.pair) (hX : Simple X) :
    ∃ a : ℕ, a < n ∧ ∃ Y : HC.{0} Q, Simple Y ∧ ∃ e : X.obj.V ≃ₗ[ℂ] Y.obj.V,
      (∀ k t v, Y.obj.compactAction (q (k,t)) (e v) =
        ((t : ℂ) ^ a) • e (X.obj.compactAction k v)) ∧
      ∀ x v, Y.obj.lieAction x (e v) =
        e (X.obj.lieAction (p x) v) + ((a : ℂ) * d x) • e v := by
  have hirr := (inCoordinates_simple (P := P.pairCoordinates) R X).mp hX
  obtain ⟨a,ha,haz⟩ := scalar_circle_exponent (P := P) (R := R) X hirr z hz had hn hζ
  obtain ⟨τ,hτ⟩ := extend q hq.onto z ζ hker X.obj.compactAction a haz
  have h₀ := compatible q p d X.obj.compactAction X.obj.lieAction τ a hτ hq ht hp hd X.obj.isGK
  have h₁ := simple q p d X.obj.compactAction X.obj.lieAction τ a hτ hs
    ((GK.simple_iff X.obj).mp ((HC.simple_iff X).mp hX))
  let i : R.K →* J := q.comp (MonoidHom.inl R.K ℂˣ)
  have h₂ := finite_multiplicities_of_extension (P := P.pairCoordinates) (R := R)
    Q.group i hq.restricts _ X.obj.isGK.1 (X.obj.isHC_iff.mp X.property).2.1
    τ (restrict_compact q X.obj.compactAction τ a hτ)
  let M : GK.{0} Q := ofActions h₀
  have hM := (isHarishChandraModule_iff_of_simple Q _ _ h₁).mpr ⟨h₀,h₂⟩
  let Y : HC.{0} Q := ⟨M,M.isHC_iff.mpr hM⟩
  refine ⟨a,ha,Y,(HC.simple_iff Y).mpr ((GK.simple_iff M).mpr h₁),
    LinearEquiv.refl ℂ X.obj.V,?_,?_⟩
  · intro k t v
    exact LinearMap.congr_fun (hτ k t) v
  · intro x v
    exact differential_apply p d X.obj.lieAction a x v

end ABPTV.ScalarCircle
end ClassicalFPP
