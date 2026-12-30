import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryPacketCharacters

/-! Consecutive gaps in the dominant representative of the infinitesimal character. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}
open Representations UnitarySection

/-- The block gap has precisely the endpoints of a gap between consecutive
entries of the dominant infinitesimal character. Repetitions are allowed. -/
theorem PacketMember.gap_iff_consecutive (hX : C.PacketMember d X)
    (std : C.IsStandard) (hd : d.IsValid) {Λ : Fin (p + q) → ℝ}
    (ha : Antitone Λ) (hχ : C.HasMatrixInfinitesimalCharacter X Λ) (ℓ h : ℝ) :
    d.HasGap ℓ h ↔ ∃ i j : Fin (p + q), i.val + 1 = j.val ∧
      Λ i = h ∧ Λ j = ℓ ∧ 1 < Λ i - Λ j := by
  have hΛ := (hX.matrix_character_iff std hd Λ).mp hχ
  have hs (x : ℝ) : x ∈ d.spectrum ↔ ∃ i, Λ i = x := by
    rw [← d.mem_signedCoordinateList_iff,← hΛ.mem_iff,List.mem_ofFn]
  constructor
  · rintro ⟨hw,hℓ,hh,hgap⟩
    obtain ⟨l,hl⟩ := (hs ℓ).mp hℓ
    obtain ⟨k,hk⟩ := (hs h).mp hh
    let S := Finset.univ.filter (fun i ↦ Λ i = h)
    have hS : S.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
    let i := S.max' hS
    have hi : Λ i = h := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hil : i.val < l.val := by
      by_contra hle
      have he := ha (show l ≤ i from Nat.le_of_not_gt hle)
      rw [hi,hl] at he
      linarith
    let j : Fin (p + q) := ⟨i.val + 1,lt_of_le_of_lt hil l.isLt⟩
    have hij : i < j := Nat.lt_succ_self _
    have hj : Λ j < h := by
      refine lt_of_le_of_ne ((ha hij.le).trans_eq hi) (fun e ↦ ?_)
      exact hij.not_ge (Finset.le_max' S j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
    have he : Λ j = ℓ := le_antisymm
      ((hgap (Λ j) ((hs _).mpr ⟨j,rfl⟩)).resolve_right hj.not_ge)
      (hl ▸ ha (show j ≤ l from hil))
    exact ⟨i,j,rfl,hi,he,by rwa [hi,he]⟩
  rintro ⟨i,j,hij,rfl,rfl,hw⟩
  refine ⟨hw,(hs _).mpr ⟨j,rfl⟩,(hs _).mpr ⟨i,rfl⟩,?_⟩
  intro x hx
  obtain ⟨k,rfl⟩ := (hs x).mp hx
  rcases le_or_gt k i with h|h
  · exact Or.inr (ha h)
  · exact Or.inl (ha (show j.val ≤ k.val from hij ▸ (show i.val + 1 ≤ k.val from h)))

end UnitaryMatrixCoordinates

end ClassicalFPP
