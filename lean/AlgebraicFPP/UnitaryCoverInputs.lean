import AlgebraicFPP.UnitaryCoverContext
import AlgebraicFPP.CoveringForms
import AlgebraicFPP.CoveringIntertwiners
import AlgebraicFPP.CoveringTensor

/-! The unitary results of Section 3 under a covering and a character twist. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour SectionSeven

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) l} [Q.Presentation]
  {p q : ℕ} (F : UnitarySignatureContext P p q) {γ : PairConjugation Q}
  (L : PairCover F.conjugation γ)
  (χ : PairCharacter Q)
local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B

namespace UnitarySignatureContext

local notation "T" => UnitarySignatureContext.onCover F L χ

/-- The compact Pieri relation is unchanged by the common translation. -/
theorem cover_neighbor (w b : UnitaryWeight p q) (u : UnitaryDirection)
    (h : F.IsDirectionalNeighbor w b u) : (T).IsDirectionalNeighbor w b u := by
  obtain ⟨hw,hb,h⟩ := h
  exact ⟨hw,hb,(L.shifted_tensor χ (F.compactType b hb) (F.compactType w hw)
    (F.tangent u)).mpr h⟩

/-- The whole interval calculation and the contragredient sign
comparison descend to the covering group with a common twist. -/
theorem inputs_on_cover (pts : SectionFive.CompactRealization γ) (hχ : χ.IsUnitary γ)
    (h : F.UnitaryInputs) : (T).UnitaryInputs := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro w hw u i j hs
    exact F.cover_neighbor L χ _ _ _ (h.pieri w hw u i j hs)
  · intro d hd
    obtain ⟨M,hM⟩ := h.intervals d hd
    refine ⟨M,?_,hM.induction⟩
    intro H hH a b r hr i j hi hs v
    obtain ⟨G,he⟩ := L.form_of_shifted χ (F.representation d) pts hχ H
    have hG := (F.cover_normalized L χ d H G he.symm).mp hH
    obtain ⟨ht,w,hw,heq⟩ := hM.bottom G hG a b r hr i j hi hs v
    refine ⟨ht,w,?_,?_⟩
    · rwa [cover_weightSpace]
    rw [← he]
    exact heq
  · intro d k hd hk
    rw [cover_lowest]
    exact (L.shifted_iso_iff χ _ _).trans (h.selection d k hd hk)
  · intro d k hd hk
    rw [cover_lowest]
    exact h.orientations d k hd hk
  intro d hd H hH
  obtain ⟨G,he⟩ := L.form_of_shifted χ (F.representation d) pts hχ H
  have hG := (F.cover_normalized L χ d H G he.symm).mp hH
  obtain ⟨G',hG',hdual⟩ := h.duality d hd G hG
  obtain ⟨H',he'⟩ := L.form_to_shifted χ (F.representation d.dual) hχ G'
  refine ⟨H',(F.cover_normalized L χ d.dual H' G' he').mpr hG',?_⟩
  intro w hw v hv
  rw [cover_weightSpace] at hv
  obtain ⟨ht,u,hu,heq⟩ := hdual w hw v hv
  refine ⟨ht,u,?_,?_⟩
  · rwa [cover_weightSpace]
  rw [← he,he']
  exact heq

end UnitarySignatureContext

end ClassicalFPP
