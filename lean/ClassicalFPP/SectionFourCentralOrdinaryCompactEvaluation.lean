import ClassicalFPP.SectionFourCentralOrdinaryCompact
import ClassicalFPP.SectionFourCompactCoordinateEvaluation

/-! Evaluation of the full central compact stabilizer over real algebras. -/

noncomputable section

open Matrix Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem centralOrdinaryFormIdeal_le_ker
    {k : ℕ} {S : Type} [CommRing S] [Algebra ℝ S]
    (J : Matrix (Fin k) (Fin k) ℝ)
    (g : Matrix.GeneralLinearGroup (Fin k) S)
    (hg : g.val * J.map (algebraMap ℝ S) * g.val.transpose = J.map (algebraMap ℝ S)) :
    (bilinearStabilizerHopfIdeal J).toIdeal ≤
      RingHom.ker (generalLinearToPoint (R := ℝ) k g).ofConv.toRingHom := by
  let q := Ideal.Quotient.mkₐ ℝ (bilinearStabilizerHopfIdeal J).toIdeal
  let ev := bilinearStabilizerEval S J g hg
  let f := (generalLinearToPoint (R := ℝ) k g).ofConv
  have he : ev.comp q = f := by
    apply coordinateHopfAlgebra_algHom_ext ℝ k
    intro i j
    rw [← genericMatrix_apply]
    have h := congrArg (fun M : Matrix (Fin k) (Fin k) S ↦ M i j)
      (map_bilinearStabilizerGenericMatrix_eval S J g hg)
    change ev (q (genericMatrix ℝ k i j)) = g.val i j at h
    change ev (q (genericMatrix ℝ k i j)) = f (genericMatrix ℝ k i j)
    exact h.trans (by simpa only [genericMatrix_apply] using
      (generalLinearToPoint_apply (R := ℝ) k g i j).symm)
  intro x hx
  change f x = 0
  rw [← AlgHom.congr_fun he x]
  change ev (q x) = 0
  rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
  {S : Type} [CommRing S] [Algebra ℝ S]

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Idx" => Fin n ⊕ Fin n
local notation "F" => toSymplecticBlocks n S
  ((centralOriginalOrdinarySplitForm s hs).map (algebraMap ℝ S))

private theorem centralOrdinaryIdeal_le_ker
    (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin n) S)
    (hO : X.transpose * X = 1)
    (hF : X * F * X.transpose = F) :
    (centralOriginalOrdinaryCompactHopfIdeal s hs).toIdeal ≤
      RingHom.ker
        (generalLinearToPoint (R := ℝ) (n + n)
          (compactCoordinateFullUnit n X hX)).ofConv.toRingHom := by
  let ev := compactCoordinateEval n X hX hO
  let f := (generalLinearToPoint (R := ℝ) (n + n)
    (compactCoordinateFullUnit n X hX)).ofConv
  have he : ev.comp (compactSymplecticQuotient n).hom.toAlgHom = f := by
    unfold ev compactCoordinateEval compactSymplecticQuotient
    exact Ideal.Quotient.liftₐ_comp _ _ _
  rw [centralOriginalOrdinaryCompactHopfIdeal, TauCeti.HopfIdeal.sup_toIdeal]
  refine sup_le ?_ ?_
  · intro x hx
    change f x = 0
    rw [← AlgHom.congr_fun he x]
    change ev ((Ideal.Quotient.mkₐ ℝ (compactSymplecticHopfIdeal n).toIdeal) x) = 0
    rw [show (Ideal.Quotient.mkₐ ℝ (compactSymplecticHopfIdeal n).toIdeal) x = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  · apply centralOrdinaryFormIdeal_le_ker
    let E := toSymplecticBlocks n S
    have ht : E (compactCoordinateFullUnit n X hX).val.transpose =
        (E (compactCoordinateFullUnit n X hX).val).transpose :=
      (Matrix.transpose_reindex _ _ _).symm
    apply E.injective
    rw [map_mul, map_mul, ht, compactCoordinateFullUnit_blocks]
    exact hF

/-- Every symplectic orthogonal matrix preserving the selected real
split form defines a point of the full compact stabilizer quotient. -/
def centralOriginalOrdinaryCompactEval
    (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin n) S)
    (hO : X.transpose * X = 1)
    (hF : X * F * X.transpose = F) : O →ₐ[ℝ] S :=
  Ideal.Quotient.liftₐ (centralOriginalOrdinaryCompactHopfIdeal s hs).toIdeal
    (generalLinearToPoint (R := ℝ) (n + n)
      (compactCoordinateFullUnit n X hX)).ofConv
    (centralOrdinaryIdeal_le_ker s hs X hX hO hF)

theorem centralOriginalOrdinaryCompactEval_matrix
    (X : Matrix Idx Idx S)
    (hX : X ∈ Matrix.symplecticGroup (Fin n) S)
    (hO : X.transpose * X = 1)
    (hF : X * F * X.transpose = F) :
    (centralOriginalOrdinaryGenericMatrix s hs).map
      (centralOriginalOrdinaryCompactEval s hs X hX hO hF) = X := by
  ext i j
  change (centralOriginalOrdinaryCompactEval s hs X hX hO hF)
    ((centralOriginalOrdinaryCompactQuotient s hs).hom
      (genericMatrix ℝ (n + n) (finSumFinEquiv i) (finSumFinEquiv j))) = X i j
  change (generalLinearToPoint (R := ℝ) (n + n)
    (compactCoordinateFullUnit n X hX)).ofConv
      (genericMatrix ℝ (n + n) (finSumFinEquiv i) (finSumFinEquiv j)) = X i j
  rw [genericMatrix_apply, generalLinearToPoint_apply]
  exact congrArg (fun M : Matrix Idx Idx S ↦ M i j)
    (compactCoordinateFullUnit_blocks n X hX)

end ClassicalFPP.SectionFour
