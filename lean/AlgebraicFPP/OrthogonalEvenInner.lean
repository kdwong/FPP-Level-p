import AlgebraicFPP.OrthogonalRotation
import AlgebraicFPP.CompactTorusRotation

/-! Innerness of the Cartan involution in the presence of an even
orthogonal row. The result is valid on either compact torus. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) (D : CompactWeightData P)
  (hθ : P.theta = signatureRealCartan E I F K)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

local notation "J" => OrthogonalCompactIndex E I F K
local notation "color" => orthogonalRowColor E I F K
local notation "coords" => signatureChosenCompactCartanEquiv E I F K P D hθ hD


variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]


local notation "B" => Module.Basis.ofEquivFun (coords)

omit [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)] in
private theorem sum_rotation_basis (S : Finset (I ⊕ K)) (k : I ⊕ K) :
    (coords) (∑ i ∈ S, (B) i) k = if k ∈ S then 1 else 0 := by
  rw [map_sum, Finset.sum_apply]
  have ht (i : I ⊕ K) : coords ((B) i) k = if i = k then 1 else 0 := by
    rw [← Module.Basis.ofEquivFun_repr_apply,Module.Basis.repr_self,Finsupp.single_apply]
  simp only [ht,Finset.sum_ite_eq',ite_true]

theorem inner_of_even_row [P.pairCoordinates.Presentation] {d : ℤ} (R : CompactTorusMap D (B) (d : ℂ))
    (z : ℂ) (hz : z ≠ 0) (hd : z ^ d = -1)
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hc : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (he : IsEmpty E ∨ IsEmpty F) : Inner P := by
  rcases he with h | h
  · let S := Finset.univ.filter (fun i : I ⊕ K ↦ i.isLeft)
    let w : J → ℤ := signatureCartanWeight (fun _ ↦ 1) (fun _ ↦ 0)
    refine inner_of_rotations R hB hc S z hz
      (signature_rotation_eigen E I F K P D hθ hD _ w ?_ (-1) (by norm_num) ?_ d z hz hd)
    · rintro ((t|i|i)|(u|k|k))
      · exact h.false t |>.elim
      all_goals simp [w,signatureCartanDiagonalCoordinate,signatureCartanWeight,
        compactRowCartanWeight,sum_rotation_basis,S]
    rintro ((t|i|i)|(u|k|k))
    · exact h.false t |>.elim
    all_goals norm_num [w,signatureCartanWeight,compactRowCartanWeight,
      orthogonalRowColor,rowSign]
  let S := Finset.univ.filter (fun i : I ⊕ K ↦ i.isRight)
  let w : J → ℤ := signatureCartanWeight (fun _ ↦ 0) (fun _ ↦ 1)
  refine inner_of_rotations R hB hc S z hz
    (signature_rotation_eigen E I F K P D hθ hD _ w ?_ 1 (by norm_num) ?_ d z hz hd)
  · rintro ((t|i|i)|(u|k|k))
    all_goals try exact (h.false u).elim
    all_goals simp [w,signatureCartanDiagonalCoordinate,signatureCartanWeight,
      compactRowCartanWeight,sum_rotation_basis,S]
  rintro ((t|i|i)|(u|k|k))
  all_goals try exact (h.false u).elim
  all_goals norm_num [w,signatureCartanWeight,compactRowCartanWeight,
    orthogonalRowColor,rowSign]

/-- A lift of a half-turn is available on the genuine torus. -/
theorem inner_of_spin_torus [P.pairCoordinates.Presentation] (R : SpinTorus D (B))
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hc : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (he : IsEmpty E ∨ IsEmpty F) : Inner P := by
  have hR : CompactTorusMap D (B) ((2 : ℤ) : ℂ) := by
    rw [Int.cast_ofNat]
    exact R.toTorusMap
  exact inner_of_even_row E I F K P D hθ hD hR Complex.I Complex.I_ne_zero
    (by norm_num) hB hc he

end ClassicalFPP.SectionSeven
