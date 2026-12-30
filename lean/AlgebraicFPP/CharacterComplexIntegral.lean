import AlgebraicFPP.CharacterBlockFunctional
import ClassicalFPP.ComplexMomentsGroupIntegral

/-! A rank-one intertwining functional for a compact character and
a complex sphere, including the case of a circle. -/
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


include hB hκ in
/-- The two exponents describe the norm character and the differential
of the compact character. The compact character need only be defined on
the given compact group. -/
theorem complex_integral {M : Subgroup R.K}
    (hm : ∀ m ∈ M, ∀ v, F.value (X.obj.compactAction m v) = F.character m * F.value v)
    (q : LieSubalgebra ℂ g) (src χ : q → ℂ)
    (he : ∀ (U : q) v, F.value (X.obj.lieAction U.val v) = src U * F.value v)
    (Λ : Module.Dual ℂ B) (h1 : Λ 1 = 1) (hΛ : IsLeftIntegral (toConv Λ))
    (z w : B) {ι : Type} [Fintype ι] (T : AlgebraicGroupLieAlgebra ℂ B)
    (E G : ι → AlgebraicGroupLieAlgebra ℂ B) {a : ℝ}
    (hc : ComplexMoments.Coordinates z w (rotation hB T) (fun i ↦ rotation hB (E i))
      (fun i ↦ rotation hB (G i)) a) (ha : 0 ≤ a)
    (hr : ∀ t : Pts, ∀ b, Λ (atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ B B) b) = Λ b)
    (hM : ∀ m ∈ M, ∃ t : Pts, (∀ p : Pts, (p*t).ofConv z = p.ofConv z) ∧
      (∀ p : Pts, (p*t).ofConv w = p.ofConv w) ∧
      ∀ p : Pts, ∃ r ∈ M, κ p.ofConv * m = r * κ (p*t).ofConv)
    {x y : ℝ} (hx : 0 < x + (a+1)) (hy : 0 < y + (a+1))
    {J : Type} [Fintype J] (Y : J → AlgebraicGroupLieAlgebra ℂ B)
    (hq : ∀ Z : q, ∃ β : J → B, ∃ r s : B,
      (∑ j, β j * compactLeftDifferential (Y j) z = z*r) ∧
      (∑ j, β j * compactLeftDifferential (Y j) w = w*s) ∧
      ∀ p : B →ₐ[ℂ] ℂ, ∃ U : q, R.pair.adjoint (κ p) Z.val =
        U.val + ∑ j, p (β j) • P.inclusion (coordinateTangentMap u (Y j)) ∧
        src U + ∑ j, p (β j) * F.weight (coordinateTangentMap u (Y j)) =
          p (χ Z • (1 : B) + (∑ j, compactLeftDifferential (Y j) (β j)) + (x : ℂ) • r + (y : ℂ) • s)) :
    F.HasBlockFunctional M q χ κ := by
  obtain ⟨φ,hφ1,hφ⟩ := ComplexMoments.group_integral hB Λ h1 hΛ z w T E G hc ha hx hy
  refine ⟨φ.comp (u.toCoalgHom.toLinearMap.comp F.normalizedCoefficient),?_,?_,?_,?_⟩
  · change φ (u (F.normalizedCoefficient F.vector)) = 1
    rw [F.vector_coefficient,map_one,hφ1]
  · intro m h v
    obtain ⟨t,hz,hw,ht⟩ := hM m h
    change φ (u (F.normalizedCoefficient (X.obj.compactAction m v))) =
      F.character m * φ (u (F.normalizedCoefficient v))
    apply (hφ _).unique
    apply ((ComplexMoments.Value.const (x:ℂ) y (F.character m)).mul
      (hφ (u (F.normalizedCoefficient v)))).congr
    intro k l
    have hk (p : Pts) : (p*t).ofConv (ComplexMoments.kernel z w k l) =
        p.ofConv (ComplexMoments.kernel z w k l) := by
      rw [ComplexMoments.kernel,map_mul,map_pow,map_pow,map_mul,map_pow,map_pow,hz,hw]
    simpa only [average_apply,pow_one,ComplexMoments.normalized_apply] using
      (F.average_translate hB u κ hκ hm Λ hr (ComplexMoments.kernel z w k l) m t hk ht 1 v).symm
  · intro Z v
    obtain ⟨β,r,s,hz,hw,h⟩ := hq Z
    change φ (u (F.normalizedCoefficient (X.obj.lieAction Z.val v))) =
      χ Z * φ (u (F.normalizedCoefficient v))
    rw [F.restricted_action hB u κ hκ src he Y Z.val β _ h]
    exact ComplexMoments.integrate_field hB Λ hΛ z w hφ Y β r s hz hw (χ Z) (u (F.normalizedCoefficient v))
  intro v hv
  change φ (u (F.normalizedCoefficient v)) = F.value v
  rw [F.restricted_constant hB u κ hκ v hv,map_smul,hφ1,smul_eq_mul,mul_one]

end CharacterCoefficient
end ClassicalFPP.ABPTV
