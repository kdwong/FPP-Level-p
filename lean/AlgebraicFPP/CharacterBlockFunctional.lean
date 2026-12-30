import AlgebraicFPP.CharacterMoments
import AlgebraicFPP.CharacterRestrictedAction
import ClassicalFPP.SphericalMomentsGroupIntegral

/-! The rank-one functional with a compact character, including genuine
characters of a cover. -/
noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} {R : P.Presentation} {X : HC.{0} R.pair}

namespace CharacterCoefficient
variable (F : CharacterCoefficient R X)
open RationalComodule
open SphericalMoments
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (hB : AlgebraicPointsSeparate B) (u : A →ₐc[ℂ] B)
  (κ : (B →ₐ[ℂ] ℂ) → R.K) (hκ : ∀ (p : B →ₐ[ℂ] ℂ) f, p (u f) = R.point (κ p) f)

local notation "Pts" => WithConv (B →ₐ[ℂ] ℂ)
open CompactHecke

/-- A functional transforming by the target inducing character on the
parabolic and retaining every normalized constant coefficient on the
active compact subgroup. -/
def HasBlockFunctional (M : Subgroup R.K) (q : LieSubalgebra ℂ g) (χ : q → ℂ)
    (κ : (B →ₐ[ℂ] ℂ) → R.K) : Prop :=
  ∃ φ : Module.Dual ℂ X.obj.V, φ F.vector = 1 ∧
    (∀ m ∈ M, ∀ v, φ (X.obj.compactAction m v) = F.character m * φ v) ∧
    (∀ (Z : q) v, φ (X.obj.lieAction Z.val v) = χ Z * φ v) ∧
    ∀ v, (∀ p, F.value (X.obj.compactAction (κ p) v) = F.character (κ p) * F.value v) →
      φ v = F.value v

include hB hκ in
theorem restricted_constant (v : X.obj.V)
    (hv : ∀ p, F.value (X.obj.compactAction (κ p) v) = F.character (κ p) * F.value v) :
    u (F.normalizedCoefficient v) = F.value v • (1 : B) := by
  apply hB
  intro p
  rw [hκ,F.normalized_at,hv,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul,
    map_smul,map_one,smul_eq_mul,mul_one]

include hB hκ in
/-- Rational continuation of the moment integral on a rank-one block.
The compact character need not extend to the ambient Lie algebra.
Its differential contributes the second summand in the scalar identity. -/
theorem block_functional {M : Subgroup R.K}
    (hm : ∀ m ∈ M, ∀ v, F.value (X.obj.compactAction m v) = F.character m * F.value v)
    (q : LieSubalgebra ℂ g) (src χ : q → ℂ)
    (he : ∀ (U : q) v, F.value (X.obj.lieAction U.val v) = src U * F.value v)
    (Λ : Module.Dual ℂ B) (h1 : Λ 1 = 1) (hΛ : IsLeftIntegral (toConv Λ))
    (z : B) {ι : Type} [Fintype ι] [Nonempty ι] (D : ι → AlgebraicGroupLieAlgebra ℂ B)
    (b : ι → B) (ha : ∀ i, compactLeftDifferential (D i) z = -(b i))
    (hb : ∑ i, b i * b i = z * (2-z))
    (hc : ∀ i, compactLeftDifferential (D i) (b i) = z-1)
    (hr : ∀ t : Pts, ∀ a, Λ (atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ B B) a) = Λ a)
    (hM : ∀ m ∈ M, ∃ t : Pts, (∀ p : Pts, (p*t).ofConv z = p.ofConv z) ∧
      ∀ p : Pts, ∃ r ∈ M, κ p.ofConv * m = r * κ (p*t).ofConv)
    {x : ℝ} (hx : 0 < x + Fintype.card ι)
    {J : Type} [Fintype J] (Y : J → AlgebraicGroupLieAlgebra ℂ B)
    (hq : ∀ Z : q, ∃ β : J → B, ∃ r : B,
      (∑ j, β j * compactLeftDifferential (Y j) z = z*r) ∧
      ∀ p : B →ₐ[ℂ] ℂ, ∃ U : q, R.pair.adjoint (κ p) Z.val =
        U.val + ∑ j, p (β j) • P.inclusion (coordinateTangentMap u (Y j)) ∧
        src U + ∑ j, p (β j) * F.weight (coordinateTangentMap u (Y j)) =
          p (χ Z • (1 : B) + (∑ j, compactLeftDifferential (Y j) (β j)) + (x : ℂ) • r)) :
    F.HasBlockFunctional M q χ κ := by
  obtain ⟨φ,hφ1,hφ⟩ := group_integral hB Λ h1 hΛ z D b ha hb hc hx
  refine ⟨φ.comp (u.toCoalgHom.toLinearMap.comp F.normalizedCoefficient),?_,?_,?_,?_⟩
  · change φ (u (F.normalizedCoefficient F.vector)) = 1
    rw [F.vector_coefficient,map_one,hφ1]
  · intro m h v
    obtain ⟨t,hz,ht⟩ := hM m h
    exact F.integral_translate hB u κ hκ hm Λ hr z m t hz ht hφ v
  · intro Z v
    obtain ⟨β,r,hz,h⟩ := hq Z
    change φ (u (F.normalizedCoefficient (X.obj.lieAction Z.val v))) =
      χ Z * φ (u (F.normalizedCoefficient v))
    rw [F.restricted_action hB u κ hκ src he Y Z.val β _ h]
    exact integrate_field hB Λ hΛ z hφ Y β r hz (χ Z) (u (F.normalizedCoefficient v))
  intro v hv
  change φ (u (F.normalizedCoefficient v)) = F.value v
  rw [F.restricted_constant hB u κ hκ v hv,map_smul,hφ1,smul_eq_mul,mul_one]

end CharacterCoefficient
end ClassicalFPP.ABPTV
