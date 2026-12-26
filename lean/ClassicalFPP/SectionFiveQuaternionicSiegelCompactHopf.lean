import ClassicalFPP.SectionFiveQuaternionicSiegelCompactComparison
import ClassicalFPP.SectionSixCompactUnitaryDefining
import Mathlib.RingTheory.Bialgebra.Equiv

/-! Hopf compatibility of the actual compact Siegel coordinate comparison. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open Matrix ClassicalFPP.SectionFour ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "Idx" => Fin p ⊕ Fin q
local notation "Coord" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "Q" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
local notation "S" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q
local notation "r" => quaternionicSiegelCompactLeviRestriction p q
local notation "U" => quaternionicSiegelLeviUniversalMatrix p q
local notation "G" => quaternionicSiegelLeviUniversalFinGL p q
local notation "V" => compactUnitaryFactorUniversal p q
local notation "F" => quaternionicSiegelCompactForward p q
local notation "c" => compactFactorSignedLevel p q 1

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicCompactProductMatrix quaternionicSiegelCompactForward

private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : CommRing Q := inferInstance
private local instance : Algebra ℂ Q := inferInstance
private local instance : Module ℂ Q := Algebra.toModule
private local instance : HopfAlgebra ℂ Q := inferInstance

private theorem siegelUniversal_comul (i j : Idx ⊕ Idx) :
    Coalgebra.comul (R := ℂ) (U i j) = ∑ k, U i k ⊗ₜ[ℂ] U k j := by
  letI := quaternionicCompactProductDefining p q
  have hc : coefficientMatrix (C := Coord) (Pi.basisFun ℂ (Idx ⊕ Idx)) =
      quaternionicCompactProductMatrix p q := quaternionicCompactProductDefining_coefficients p q
  have hm := comul_coefficientMatrix_eq_sum (C := Coord) (Pi.basisFun ℂ (Idx ⊕ Idx)) i j
  rw [hc] at hm
  change Coalgebra.comul (R := ℂ) ((r).hom (quaternionicCompactProductMatrix p q i j)) =
    ∑ k, (r).hom (quaternionicCompactProductMatrix p q i k) ⊗ₜ[ℂ]
      (r).hom (quaternionicCompactProductMatrix p q k j)
  have hs : TensorProduct.map (r).hom.toLinearMap (r).hom.toLinearMap
      (∑ k, quaternionicCompactProductMatrix p q i k ⊗ₜ[ℂ]
        quaternionicCompactProductMatrix p q k j) =
      ∑ k, (r).hom (quaternionicCompactProductMatrix p q i k) ⊗ₜ[ℂ]
        (r).hom (quaternionicCompactProductMatrix p q k j) := by
    exact (map_sum (TensorProduct.map (r).hom.toLinearMap (r).hom.toLinearMap) _ _).trans
      (Finset.sum_congr rfl (fun _ _ ↦ TensorProduct.map_tmul _ _ _ _))
  exact (CoalgHomClass.map_comp_comul_apply (r).hom _).symm.trans
    ((congrArg (TensorProduct.map (r).hom.toLinearMap (r).hom.toLinearMap) hm).trans hs)

private theorem siegelUniversal_counit (i j : Idx ⊕ Idx) :
    Coalgebra.counit (R := ℂ) (U i j) = if i = j then 1 else 0 := by
  letI := quaternionicCompactProductDefining p q
  have hc : coefficientMatrix (C := Coord) (Pi.basisFun ℂ (Idx ⊕ Idx)) =
      quaternionicCompactProductMatrix p q := quaternionicCompactProductDefining_coefficients p q
  have hm := counit_coefficientMatrix (C := Coord) (Pi.basisFun ℂ (Idx ⊕ Idx)) i j
  rw [hc] at hm
  exact (CoalgHomClass.counit_comp_apply (r).hom _).trans hm

theorem quaternionicSiegelLeviUniversalFinGL_comul (i j : Fin (p + q)) :
    Coalgebra.comul (R := ℂ) ((G).val i j) = ∑ k, (G).val i k ⊗ₜ[ℂ] (G).val k j := by
  let a := finSumFinEquiv.symm i
  let b := finSumFinEquiv.symm j
  have hu := siegelUniversal_comul p q (.inl a) (.inl b)
  have hz (k : Idx) : U (.inl a) (.inr k) = 0 :=
    congrArg (fun M ↦ M (.inl a) (.inr k))
      (quaternionicSiegelLeviUniversalMatrix_block_diagonal p q)
  rw [Fintype.sum_sum_type] at hu
  simp only [hz, TensorProduct.zero_tmul, Finset.sum_const_zero, add_zero] at hu
  change Coalgebra.comul (R := ℂ) (U (.inl a) (.inl b)) = _
  refine hu.trans (Fintype.sum_equiv finSumFinEquiv _ _ (fun k ↦ ?_))
  change U (.inl a) (.inl k) ⊗ₜ[ℂ] U (.inl k) (.inl b) =
    U (.inl a) (.inl (finSumFinEquiv.symm (finSumFinEquiv k))) ⊗ₜ[ℂ]
      U (.inl (finSumFinEquiv.symm (finSumFinEquiv k))) (.inl b)
  rw [finSumFinEquiv.symm_apply_apply]

theorem quaternionicSiegelLeviUniversalFinGL_counit (i j : Fin (p + q)) :
    Coalgebra.counit (R := ℂ) ((G).val i j) = if i = j then 1 else 0 := by
  change Coalgebra.counit (R := ℂ)
    (U (.inl (finSumFinEquiv.symm i)) (.inl (finSumFinEquiv.symm j))) = _
  simpa only [Sum.inl.injEq, finSumFinEquiv.symm.injective.eq_iff] using
    siegelUniversal_counit p q (.inl (finSumFinEquiv.symm i)) (.inl (finSumFinEquiv.symm j))

private theorem siegelCompactForward_entry (i j : Fin (p + q)) : F ((V).val i j) = (G).val i j :=
  congrArg (fun M ↦ M i j) (quaternionicSiegelCompactForward_upper p q)

theorem quaternionicSiegelCompactForward_counit :
    (Bialgebra.counitAlgHom ℂ Q).comp F = Bialgebra.counitAlgHom ℂ S := by
  apply compactLeviBlockCoordinate_ext (p + q) c ℂ
  ext i j
  change Coalgebra.counit (R := ℂ) (F ((V).val i j)) =
    Coalgebra.counit (R := ℂ) ((V).val i j)
  exact (congrArg (fun x : Q ↦ Coalgebra.counit (R := ℂ) x)
    (siegelCompactForward_entry p q i j)).trans
      ((quaternionicSiegelLeviUniversalFinGL_counit p q i j).trans
        (compactUnitaryFactorUniversal_counit p q i j).symm)

theorem quaternionicSiegelCompactForward_comul :
    (Algebra.TensorProduct.map F F).comp (Bialgebra.comulAlgHom ℂ S) =
      (Bialgebra.comulAlgHom ℂ Q).comp F := by
  apply compactLeviBlockCoordinate_ext (p + q) c (Q ⊗[ℂ] Q)
  ext i j
  change (Algebra.TensorProduct.map F F) (Coalgebra.comul (R := ℂ) ((V).val i j)) =
    Coalgebra.comul (R := ℂ) (F ((V).val i j))
  have hs : (Algebra.TensorProduct.map F F)
      (∑ k, (V).val i k ⊗ₜ[ℂ] (V).val k j) =
      ∑ k, (G).val i k ⊗ₜ[ℂ] (G).val k j := by
    exact (map_sum (Algebra.TensorProduct.map F F) _ _).trans
      (Finset.sum_congr rfl (fun k _ ↦ (Algebra.TensorProduct.map_tmul F F _ _).trans
        (congrArg₂ (fun x y : Q ↦ x ⊗ₜ[ℂ] y)
          (siegelCompactForward_entry p q i k) (siegelCompactForward_entry p q k j))))
  exact (congrArg (Algebra.TensorProduct.map F F)
    (compactUnitaryFactorUniversal_comul p q i j)).trans
      (hs.trans ((quaternionicSiegelLeviUniversalFinGL_comul p q i j).symm.trans
        (congrArg (fun x : Q ↦ Coalgebra.comul (R := ℂ) x)
          (siegelCompactForward_entry p q i j).symm)))

/-- The compact coordinate equivalence preserves the actual comultiplication and counit. -/
def quaternionicSiegelCompactHopfEquiv : Q ≃ₐc[ℂ] S :=
  (BialgEquiv.ofAlgEquiv (quaternionicSiegelCompactCoordinateEquiv p q).symm
    (quaternionicSiegelCompactForward_counit p q)
    (quaternionicSiegelCompactForward_comul p q)).symm

theorem quaternionicSiegelCompactHopfEquiv_toAlgEquiv :
    (quaternionicSiegelCompactHopfEquiv p q).toAlgEquiv =
      quaternionicSiegelCompactCoordinateEquiv p q := rfl

end ClassicalFPP.SectionFive
