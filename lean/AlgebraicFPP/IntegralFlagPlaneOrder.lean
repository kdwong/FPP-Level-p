import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagEigenbasis
import AlgebraicFPP.IntegralFlagNumberedBases
import ClassicalFPP.SectionSixRetainedDatum

/-! The paired real axes following the initial isotropic planes. -/
noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 530000

namespace ClassicalFPP.SectionSix.IntegralDatum
open SectionSeven.Axes VectorIndex

variable {R : IntegralDatum} {s δ : ℕ}

structure PlaneOrder (R : IntegralDatum) (s δ : ℕ) where
  l : ℕ
  size : R.r + l = s
  a : VectorIndex l δ ≃ Fin R.f

def orderOfShape {u ε : ℕ} {lam : SectionFive.Weight s} (h : R.HasShape lam u ε δ) :
    PlaneOrder R s δ where
  l := s - R.r
  size := by have ht := h.length; unfold height at ht; omega
  a := Fintype.equivOfCardEq (by
    simp only [VectorIndex,Fintype.card_sum,Fintype.card_fin]
    have ht := h.length
    unfold height at ht
    have := h.line_number
    omega)

namespace PlaneOrder
variable (T : PlaneOrder R s δ)

def split : Fin R.r ⊕ Fin T.l ≃ Fin s := finSumFinEquiv.trans (finCongr T.size)

def indices : VectorIndex s δ ≃ R.Axis :=
  (Equiv.sumAssoc _ _ _).symm.trans <|
  (Equiv.sumCongr (Equiv.sumCongr T.split.symm T.split.symm) (Equiv.refl _)).trans <|
  (Equiv.sumCongr (Equiv.sumSumSumComm _ _ _ _) (Equiv.refl _)).trans <|
  (Equiv.sumAssoc _ _ _).trans <|
  Equiv.sumCongr (Equiv.refl _) ((Equiv.sumAssoc _ _ _).trans T.a)

def numbers : VectorIndex s δ ≃ Fin R.c := T.indices.trans R.realNumbering

def row : Basis (VectorIndex s δ) ℂ R.SmallSpace := R.initialBasis.reindex T.numbers.symm

theorem row_apply (j : VectorIndex s δ) : T.row j = R.euclidean (T.indices j) := by
  rw [row,Basis.reindex_apply,Equiv.symm_symm]
  exact R.numbered _

theorem head (i : Fin R.r) (j : Fin s) (h : j.val = i.val) :
    T.row (.inl j) = R.euclidean (R.plusAxis i) ∧
    T.row (.inr (.inl j)) = R.euclidean (R.minusAxis i) := by
  have e : j = T.split (.inl i) := Fin.ext h
  rw [e,row_apply,row_apply]
  simp only [indices,Equiv.trans_apply,Equiv.sumCongr_apply,
    Equiv.sumAssoc_symm_apply_inl,Equiv.sumAssoc_symm_apply_inr_inl,Sum.map_inl,Sum.map_inr,Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

theorem tail (i : Fin T.l) (j : Fin s) (h : j.val = R.r+i.val) :
    T.row (.inl j) = R.realVector (T.a (.inl i)) ∧
    T.row (.inr (.inl j)) = R.realVector (T.a (.inr (.inl i))) := by
  have e : j = T.split (.inr i) := Fin.ext h
  rw [e,row_apply,row_apply]
  simp only [indices,Equiv.trans_apply,Equiv.sumCongr_apply,
    Equiv.sumAssoc_symm_apply_inl,Equiv.sumAssoc_symm_apply_inr_inl,Sum.map_inl,Sum.map_inr,Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

theorem unpaired (z : Fin δ) :
    T.row (.inr (.inr z)) = R.realVector (T.a (.inr (.inr z))) := by
  rw [row_apply]
  rfl

#print axioms tail
end PlaneOrder
end ClassicalFPP.SectionSix.IntegralDatum
