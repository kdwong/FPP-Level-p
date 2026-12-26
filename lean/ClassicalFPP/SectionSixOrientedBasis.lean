import ClassicalFPP.SectionSixPositiveMatrix
import ClassicalFPP.SectionSixShapeTrace

/-! The positive root spaces on an oriented orthogonal weight basis. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  {H : LieSubalgebra ℂ L} [LieRing.IsNilpotent H] {H₀ : H}
  {Γ : L →ₗ⁅ℂ⁆ Module.End ℂ V}

variable {s δ : ℕ} {e : Fin s → Dual ℂ H} {neg : Bool}

/-- The two signs of each compact coordinate and the possible unpaired axis. -/
abbrev VectorIndex (s δ : ℕ) := Fin s ⊕ Fin s ⊕ Fin δ

def orientedValue (x : Fin s → ℂ) (δ : ℕ) (neg : Bool) : VectorIndex s δ → ℂ
  | .inl i => (endSign δ neg i : ℂ) * x i
  | .inr (.inl i) => -((endSign δ neg i : ℂ) * x i)
  | .inr (.inr _) => 0

structure RowOrder (H₀ : H) (e : Fin s → Dual ℂ H) : Prop where
  pos : ∀ i, 0 < (e i H₀).re
  anti : StrictAnti fun i ↦ (e i H₀).re

/-- An orthogonal weight basis in which the two vectors of the last
pair may have been interchanged in even dimension. The last condition
is the zero matrix entry imposed by skew symmetry. -/
structure OrthogonalWeightBasis (Γ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (e : Fin s → Dual ℂ H)
    (δ : ℕ) (neg : Bool) where
  b : Basis (VectorIndex s δ) ℂ V
  diagonal : ∀ (T : H) j, Γ T.val (b j) = orientedValue (fun i ↦ e i T) δ neg j • b j
  paired : ∀ (Y : L) i, b.coord (.inr (.inl i)) (Γ Y (b (.inl i))) = 0

namespace OrthogonalWeightBasis

variable (B : OrthogonalWeightBasis Γ e δ neg) (ord : RowOrder H₀ e)

private theorem oriented_re (x : ℂ) (i : Fin s) :
    ((endSign δ neg i : ℂ) * x).re =
      if δ = 0 ∧ i.val + 1 = s ∧ neg then -x.re else x.re := by
  simp only [endSign]
  split_ifs <;> simp

include ord in
omit [LieRing.IsNilpotent H] in
private theorem earlier {i : Fin s} {j : VectorIndex s δ}
    (hne : j ≠ .inr (.inl i))
    (h : (orientedValue (fun i ↦ e i H₀) δ neg (.inl i)).re <
      (orientedValue (fun i ↦ e i H₀) δ neg j).re) :
    ∃ k, k < i ∧ j = .inl k := by
  have hi := ord.pos i
  rcases j with k | k | z
  · refine ⟨k, ?_, rfl⟩
    rcases lt_trichotomy k i with hki | rfl | hik
    · exact hki
    · exact (lt_irrefl _ h).elim
    have hk := ord.pos k
    have hlt := ord.anti hik
    simp only [orientedValue, oriented_re] at h
    split_ifs at h <;> first | omega | linarith
  · have hki : k ≠ i := by intro he; subst k; exact hne rfl
    have hk := ord.pos k
    simp only [orientedValue, Complex.neg_re, oriented_re] at h
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · have he := ord.anti hlt
      split_ifs at h <;> first | omega | linarith
    · have he := ord.anti hgt
      split_ifs at h <;> first | omega | linarith
  · have hd : δ ≠ 0 := by have := z.isLt; omega
    simp only [orientedValue, oriented_re, if_neg (show ¬ (δ = 0 ∧ i.val + 1 = s ∧ neg) by
      simp [hd]), Complex.zero_re] at h
    linarith

include ord in
/-- The positive algebra is strictly triangular on the isotropic flag,
including the negative choice of the last type D coordinate. -/
theorem upper (Y : positiveRootSubalgebra H H₀) (i : Fin s) :
    Γ Y.val (B.b (.inl i)) ∈ Submodule.span ℂ
      ((fun j ↦ B.b (.inl j)) '' {j | j < i}) := by
  apply positive_in_span (B.diagonal H₀) Y
  intro j hj hn
  have hne : j ≠ .inr (.inl i) := by
    rintro rfl
    exact hn (B.paired Y.val i)
  obtain ⟨k, hk, rfl⟩ := earlier ord (neg := neg) hne hj
  exact ⟨k, hk, rfl⟩

include ord in
/-- A positive root sends the unpaired defining vector into the span
of the positive isotropic axes. -/
theorem unpaired (Y : positiveRootSubalgebra H H₀) (z : Fin δ) :
    Γ Y.val (B.b (.inr (.inr z))) ∈ Submodule.span ℂ
      (Set.range fun j ↦ B.b (.inl j)) := by
  apply positive_in_span (B.diagonal H₀) Y
  intro j hj _
  have hd : δ ≠ 0 := by have := z.isLt; omega
  rcases j with j | j | j
  · exact ⟨j, rfl⟩
  · have := ord.pos j
    simp [orientedValue, endSign, hd] at hj
    linarith
  · exact (lt_irrefl _ hj).elim

end OrthogonalWeightBasis
end ClassicalFPP.SectionSix
