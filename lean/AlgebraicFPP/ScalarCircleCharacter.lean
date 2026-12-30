import SharedGK.Modules.Basic
import AlgebraicFPP.HCAdmissibleSchur
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The scalar character on a finite cyclic central intersection. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory LieAlgebra Representations
namespace ABPTV

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} [R : P.pairCoordinates.Presentation]

/-- A compact central element acting trivially on the Lie algebra acts by
a scalar on any irreducible Harish–Chandra module. -/
theorem compact_central_scalar (X : HC.{0} R.pair)
    (hX : (inCoordinates (P := P.pairCoordinates) R X).IsIrreducible)
    (z : R.K) (hz : ∀ k, z * k = k * z)
    (had : ∀ x, R.pair.adjoint z x = x) :
    ∃ a : ℂ, ∀ v, X.obj.compactAction z v = a • v := by
  let f : X.obj ⟶ X.obj := GK.ofLinear (X.obj.compactAction z)
    (fun k v ↦ by
      rw [← Module.End.mul_apply,← map_mul,hz k,map_mul,Module.End.mul_apply])
    (fun x v ↦ by rw [X.obj.isGK.2.1,had])
  obtain ⟨a,ha⟩ := endomorphism_scalar (P := P) (ρX := R) X hX R.separates f
  exact ⟨a,fun v ↦ LinearMap.congr_fun ha v⟩

/-- On the finite common center, the central character equals the
restriction of a power of the scalar-circle character. -/
theorem scalar_circle_exponent (X : HC.{0} R.pair)
    (hX : (inCoordinates (P := P.pairCoordinates) R X).IsIrreducible)
    (z : R.K) (hz : ∀ k, z * k = k * z)
    (had : ∀ x, R.pair.adjoint z x = x)
    {n : ℕ} [NeZero n] (hn : z ^ n = 1)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ∃ a < n, ∀ i : ℕ, ∀ v, X.obj.compactAction (z ^ i) v = (ζ ^ i) ^ a • v := by
  obtain ⟨c,hc⟩ := compact_central_scalar (P := P) (R := R) X hX z hz had
  have hpow (i : ℕ) (v : X.obj.V) : X.obj.compactAction (z ^ i) v = c ^ i • v := by
    induction i with
    | zero => rw [pow_zero,pow_zero,map_one,Module.End.one_apply,one_smul]
    | succ i ih =>
      rw [pow_succ',map_mul,Module.End.mul_apply,hc,ih,smul_smul,pow_succ']
  haveI : Nontrivial X.obj.V := hX.1
  obtain ⟨w,hw⟩ := exists_ne (0 : X.obj.V)
  have hroot : c ^ n = 1 := by
    apply smul_left_injective ℂ hw
    change c ^ n • w = (1 : ℂ) • w
    rw [← hpow,hn,map_one,Module.End.one_apply,one_smul]
  obtain ⟨a,ha,hac⟩ := hζ.eq_pow_of_pow_eq_one hroot
  refine ⟨a,ha,fun i v ↦ ?_⟩
  rw [hpow,← hac,← pow_mul,← pow_mul,Nat.mul_comm a]

end ABPTV
end ClassicalFPP
