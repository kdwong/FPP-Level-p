import AlgebraicFPP.CharacterCoefficient
import ClassicalFPP.SphericalMomentsWeights

/-! The right action on moments after division by the compact character. -/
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


variable {M : Subgroup R.K}
  (hm : ∀ m ∈ M, ∀ v, F.value (X.obj.compactAction m v) = F.character m * F.value v)

include hm in
theorem left_invariant (m : R.K) (h : m ∈ M) (k : R.K) (v : X.obj.V) :
    R.point (m * k) (F.normalizedCoefficient v) = R.point k (F.normalizedCoefficient v) := by
  rw [F.normalized_at,F.normalized_at,mul_inv_rev,map_mul,map_mul,Module.End.mul_apply,
    hm m h,mul_assoc,← mul_assoc (F.character m⁻¹),← map_mul,inv_mul_cancel,map_one,one_mul]

variable (Λ : Module.Dual ℂ B)
  (hr : ∀ t : WithConv (B →ₐ[ℂ] ℂ), ∀ a, Λ (atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ B B) a) = Λ a)
  (z : B) (g₀ : R.K) (t : WithConv (B →ₐ[ℂ] ℂ))
  (hz : ∀ p : WithConv (B →ₐ[ℂ] ℂ), (p*t).ofConv z = p.ofConv z)
  (ht : ∀ p : WithConv (B →ₐ[ℂ] ℂ), ∃ m ∈ M, κ p.ofConv * g₀ = m * κ (p*t).ofConv)

include hB hκ hm hr hz ht
theorem average_translate (n : ℕ) (v : X.obj.V) :
    average Λ z n (u (F.normalizedCoefficient (X.obj.compactAction g₀ v))) =
      F.character g₀ * average Λ z n (u (F.normalizedCoefficient v)) := by
  have he : z^n * u (F.normalizedCoefficient (X.obj.compactAction g₀ v)) =
      F.character g₀ • atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ B B)
        (z^n * u (F.normalizedCoefficient v)) := by
    apply hB
    intro p
    rw [map_smul,regular_eval_atPoint]
    change p (z^n * u (F.normalizedCoefficient (X.obj.compactAction g₀ v))) =
      F.character g₀ • (toConv p * t).ofConv (z^n * u (F.normalizedCoefficient v))
    obtain ⟨m,h,heq⟩ := ht (toConv p)
    rw [map_mul,map_pow,hκ,map_mul,map_pow,hz,hκ,F.translate,
      show κ p * g₀ = m * κ (toConv p * t).ofConv from heq,
      F.left_invariant hm m h,smul_eq_mul,mul_left_comm]
  rw [average_apply,average_apply,he,map_smul,hr,smul_eq_mul,mul_left_comm]

/-- The same compact character acts after rational continuation. -/
theorem integral_translate {x : ℂ} {φ : Module.Dual ℂ B}
    (hφ : ∀ f, HasValue x (fun n ↦ average Λ z n f) (φ f))
    (v : X.obj.V) :
    φ (u (F.normalizedCoefficient (X.obj.compactAction g₀ v))) =
      F.character g₀ * φ (u (F.normalizedCoefficient v)) := by
  apply (hφ _).unique
  refine ((HasValue.const x (F.character g₀)).mul
    (hφ (u (F.normalizedCoefficient v)))).congr ?_
  exact fun n ↦ (F.average_translate hB u κ hκ hm Λ hr z g₀ t hz ht n v).symm

end CharacterCoefficient
end ClassicalFPP.ABPTV
