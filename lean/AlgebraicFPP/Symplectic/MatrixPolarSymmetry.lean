import AlgebraicFPP.Symplectic.MatrixPolarAction

/-! Reflection symmetry of the fine infinitesimal character on a
general linear factor whose compact type is a character on each row. -/

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped TensorProduct Matrix Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 840000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ProperThetaStableParabolic.leviDerived_isKilling
  ProperThetaStableParabolic.leviDerivedCartan_isCartan

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  (Q : ProperThetaStableParabolic P B)
  {S : Type} [LieRing S] [LieAlgebra ℂ S] (n : ℕ) [Nonempty (Fin n)]
  (e : (Matrix (Fin n) (Fin n) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
  (r : Q.C.h →ₗ⁅ℂ⁆ matrixDiagonalLie n)
  (hr : (matrixDiagonalLie n).incl.comp r =
    ((LieHom.fst ℂ (Matrix (Fin n) (Fin n) ℂ) S).comp e.symm.toLieHom).comp
      (LieSubalgebra.inclusion Q.cartan_le_levi))

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "a" => axis e
local notation "H" => productMatrixCartanInclusion Q n e r hr
local notation "Z" => productMatrixScalarCenter Q n e r hr
local notation "z" => Q.leviCenterCartanInclusion (Z)
local notation "E" => matrixDiagonalUnit n

namespace Frame
variable {s : Fin n → Bool} (D : Frame s) (b : Bool)
local notation "k" => D.onFactor e b
local notation "π" => D.permutation b

variable [Q.ambientPair.Presentation]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (X : Representations.{0} Q.leviPair)
  (lam : Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter X lam)
  (v : X.V) (p : X.V →ₗ[ℂ] V) (hn : p v ≠ 0)
  (w : Fin n → ℂ) (m : ℂ)
  (hw : ∀ i, w i + w (D.permutation b i) = 2*m)
  (hdiag : ∀ i, ScalarOn X.action v p (axis e (single i i 1)) (w i))

include hχ hn hw hdiag in
theorem matrix_centre :
    (2 / (n : ℂ)) * lam (z) = 2*m := by
  have hv : v ≠ 0 := fun h ↦ hn (by rw [h,map_zero])
  have hone : ScalarOn X.action v p ((a) 1) (∑ i, w i) := by
    rw [← Matrix.sum_single_one,map_sum]
    exact ScalarOn.sum hdiag
  have ht := (Q.hasLeviInfinitesimalCharacter_restrictions X lam hχ).2 (Z) v
  have he : lam (z) = ∑ i, w i := smul_left_injective ℂ hv (ht.symm.trans hone.1)
  rw [he]
  simpa only [Fintype.card_fin] using twice_mean (π) w m hw

local notation "l" => productMatrixParameterRow Q n e r hr lam
local notation "K" => cartanAction Q (k) (D.preserves_cartan Q n e r hr b)

include hχ hn hw hdiag in
/-- Let the compact character and its reflection have constant sum
twice m. The infinitesimal character of this very module, including
the central coordinate, is symmetric about m as a multiset. -/
theorem symmetric_parameter (hb : b = true → ∀ i, D.mate i ≠ i)
    (hoff : ∀ i j, i ≠ j → s i = s j → ScalarOn X.action v p ((a) (single i j 1)) 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, (l) (σ i) = 2*m - (l) i := by
  have ht := D.transverse_of_character e X.action v p b hb w m hw hdiag hoff
  have hd := derived_character Q (k) (D.preserves_cartan Q n e r hr b)
    X lam hχ ((a) D.rotation) v p hn ht
  let η := lam.comp (K)
  have hz : lam (z) = η (z) := by
    rw [show η (z) = lam ((K) (z)) from rfl,D.cartan_scalar]
  obtain ⟨σ,hσ⟩ := productMatrixParameterRow_permutation_of_derivedCharacter_and_center
    Q n e r hr lam η hd hz
  have hm := D.matrix_centre Q n e r hr b X lam hχ v p hn w m hw hdiag
  refine ⟨(π).symm.trans σ,fun i ↦ ?_⟩
  change (l) (σ ((π).symm i)) = _
  rw [hσ]
  change lam ((K) ((H) ((E) ((π).symm i)))) = _
  rw [D.cartan_unit,map_sub,map_smul,smul_eq_mul,hm,Equiv.apply_symm_apply]
  rfl

end Frame
end ClassicalFPP.PolarRestriction
