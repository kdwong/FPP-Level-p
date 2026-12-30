import AlgebraicFPP.SphericalMixedRow
import AlgebraicFPP.SphericalInvariant

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} [R : P.Presentation]

namespace SectionNine.CompactInduction
open RationalComodule SectionTen WithConv CompactMultiplicity SphericalInduction.CompactPicture
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing

variable {M M' : Subgroup R.K} {X Y : GK.{0} R.pair}
  (G : CompactInduction R M' Y) (F : CompactInduction R M X)
local notation "B₀" => ℂ ⊗[ℝ] A

variable (Γ : PairConjugation P)
  (y : Module.Dual ℂ (ℂ ⊗[ℝ] A))
  {K : Type} (p : K → Points (ℂ ⊗[ℝ] A))
  (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
  (hp : ∀ k, Γ.coordinate.point (p k) = p k)
  (hleft : CompactHecke.IsLeftIntegral (toConv y))
  [FiniteDimensional ℂ l] (q : LieSubalgebra ℂ l) (t : TraceCoordinates P q)

include hsep hp hleft t in
/-- Opposite exponents cancel in the product on the inducing line.
The sum of the two normalizing shifts gives the parabolic adjoint trace. -/
theorem mixedPair_lie
    (χ : q → ℂ)
    (h₁ : ∀ (U : q) v,
      G.value ((Y).lieAction (Γ.lie U.val) v) =
        conj (χ U) * G.value v)
    (h₂ : ∀ (U : q) w, F.value ((X).lieAction U.val w) =
      (LinearMap.trace ℂ q (LieAlgebra.ad ℂ q U) - χ U) * F.value w)
    (Z : l) (v : (Y).V) (w : (X).V) :
    G.mixedPair F Γ.coordinate y ((Y).lieAction Z v) w =
      G.mixedPair F Γ.coordinate y v (-(X).lieAction (Γ.lie Z) w) := by
  let a := q.incl.toLinearMap.comp t.projection
  let tr := (LinearMap.trace ℂ q).comp ((LieAlgebra.ad ℂ q).toLinearMap.comp t.projection)
  have hpar (U : q) (u : (Y).V) (z : (X).V) :
      lineForm (G.value ((Y).lieAction (Γ.lie U.val) u)) (F.value z) +
        lineForm (G.value u) (F.value ((X).lieAction U.val z)) =
      LinearMap.trace ℂ q (LieAlgebra.ad ℂ q U) *
        lineForm (G.value u) (F.value z) := by
    have hl (r s : ℂ) : lineForm r s = conj r * s := rfl
    rw [h₁,h₂,hl,hl,hl,map_mul,Complex.conj_conj]
    ring
  have h := GKCoordinates.algebraicMixedEvaluationForm_complex_invariant
    (P := P) Y X Γ R.separates (G.value) (F.value) lineForm y
    p hsep hp hleft t.tangent (fun i z ↦ R.adjoint_differential (t.tangent i) z)
    a t.coefficient tr t.decompose t.trace (Γ.lie Z) (fun z ↦ hpar (t.projection z)) v w
  rw [Γ.involutive] at h
  unfold mixedPair
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left h

end SectionNine.CompactInduction
end ClassicalFPP
