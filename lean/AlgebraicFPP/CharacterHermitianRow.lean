import AlgebraicFPP.FixedLineQuotient

/-! The functional associated to a compact character line. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open RationalComodule WithConv
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {γ : PairConjugation P}
  {X J : HC.{0} R.pair}
local notation "M" => inCoordinates R X
local notation "N" => inCoordinates R J

/-- A vector on a compact line of norm one gives a covariant
functional with precisely the same character. -/
theorem character_functional (H : (M).InvariantHermitianForm γ)
    (χ : R.K → ℂ) (u : X.obj.V) (hu : ∀ k, X.obj.compactAction k u = χ k • u)
    (hn : H.toForm u u = 1) (k : R.K) (v : X.obj.V) :
    H.toForm u (X.obj.compactAction k v) = χ k * H.toForm u v := by
  have hpoint (p : R.K) (w : X.obj.V) :
      atPoint (R.point p) (M).coaction w = X.obj.compactAction p w := by
    rw [← R.action_apply,show R.action (M).coaction = X.obj.compactAction from
      inCoordinates_compact R X]
  obtain ⟨p,hp⟩ := R.point_surjective (γ.coordinate.point (toConv (R.point k))).ofConv
  have h (x : X.obj.V) : conj (χ p) * H.toForm u (X.obj.compactAction k x) =
      H.toForm u x := by
    have e := H.compactInvariant (toConv (R.point k)) u x
    rw [← hp,hpoint,hu,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul] at e
    rw [← hpoint]
    exact e
  have he := h u
  rw [hu,map_smul,hn,smul_eq_mul,mul_one] at he
  have hc : conj (χ p) ≠ 0 := fun hz ↦ by rw [hz,zero_mul] at he; exact zero_ne_one he
  exact mul_left_cancel₀ hc (by rw [h,← mul_assoc,he,one_mul])

end ABPTV

end ClassicalFPP
