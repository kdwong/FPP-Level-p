import SharedGK.Modules.Basic
import SharedGK.RationalRepresentations.Points
import SharedGK.ParabolicPairs.InductionPairs
import ClassicalFPP.ProductCoordinateTangent
import AlgebraicFPP.VanishingCotangent
import AlgebraicFPP.IsolatedPoint

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace CompactQuotient

open Langlands.LinearAlgebraicGroups
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  (r : A →ₐc[ℂ] B)

local instance : Algebra B ℂ := counitAlgebra ℂ B

private theorem no_vertical_tangent (ht : Function.Injective (coordinateTangentMap r))
    (f : Module.Dual ℂ B) (hf : ∀ b c, f (b*c) =
      Bialgebra.counitAlgHom ℂ B b * f c + Bialgebra.counitAlgHom ℂ B c * f b)
    (hr : ∀ a, f (r a) = 0) : f = 0 := by
  let d : Derivation ℂ B ℂ := Derivation.mk' f hf
  let i := identityDerivationEquivLeftInvariant ℂ B
  have hd : tangentFunctional B (i d) = f := by
    apply LinearMap.ext
    intro b
    exact LinearMap.congr_fun (congrArg (fun v : Derivation ℂ B ℂ ↦ v.toLinearMap)
      (i.symm_apply_apply d)) b
  have hz : coordinateTangentMap r (i d) = 0 := by
    apply tangentFunctional_injective
    rw [coordinateTangentMap_functional,hd]
    apply LinearMap.ext
    intro a
    change f (r a) = Coalgebra.counit (R := ℂ) (0 : A)
    rw [hr,map_zero]
  rw [← hd,ht (hz.trans (map_zero _).symm)]
  apply LinearMap.ext
  intro x
  change Coalgebra.counit (R := ℂ) (0 : B) = 0
  exact map_zero _

/-- An injective differential supplies a regular function whose
restriction to the kernel is the characteristic function of the identity. -/
theorem identity_on_kernel [Algebra.FiniteType ℂ B]
    (ht : Function.Injective (coordinateTangentMap r)) :
    ∃ b : B, (1 : Points B).ofConv b = 1 ∧ ∀ p : Points B,
      pointPullback r p = (1 : Points A) → p ≠ 1 → p.ofConv b = 0 := by
  let ε := Bialgebra.counitAlgHom ℂ B
  let I : Ideal B := ⨅ y : (pointPullback (F := ℂ) r).ker, RingHom.ker y.val.ofConv
  have hi : I ≤ RingHom.ker ε := by
    exact iInf_le (fun y : (pointPullback (F := ℂ) r).ker ↦ RingHom.ker y.val.ofConv) 1
  have hI : RingHom.ker ε ≤ I ⊔ RingHom.ker ε * RingHom.ker ε := by
    apply vanishing_cotangent ε I hi
    intro f hf h
    apply no_vertical_tangent r ht f hf
    intro a
    have hz : f (1*1) = ε 1 * f 1 + ε 1 * f 1 := hf 1 1
    rw [one_mul,map_one ε,one_mul] at hz
    have hz₀ : f 1 = 0 := add_left_cancel (hz.symm.trans (add_zero _).symm)
    have hu : r a - ε (r a) • (1 : B) ∈ I := by
      apply Ideal.mem_iInf.mpr
      intro y
      change y.val.ofConv (r a - ε (r a) • (1 : B)) = 0
      have h₁ : y.val.ofConv (r a) = ε (r a) := by
        have h' : pointPullback r y.val = pointPullback r (1 : Points B) :=
          y.property.trans (map_one _).symm
        exact congrArg (fun k : Points A ↦ k.ofConv a) h'
      rw [map_sub,h₁,map_smul,map_one,smul_eq_mul,mul_one,sub_self]
    have he := h _ hu
    simpa only [map_sub,map_smul,hz₀,smul_zero,sub_zero] using he
  obtain ⟨b,hb,h⟩ := isolated_point ε I hI
  refine ⟨b,hb,fun p hp he ↦ h p.ofConv ?_ (fun e ↦ he (WithConv.ext e))⟩
  exact iInf_le (fun y : (pointPullback (F := ℂ) r).ker ↦ RingHom.ker y.val.ofConv) ⟨p,hp⟩

end CompactQuotient
end ABPTV
end ClassicalFPP
