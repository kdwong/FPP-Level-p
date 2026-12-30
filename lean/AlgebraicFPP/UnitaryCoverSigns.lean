import AlgebraicFPP.UnitaryChainSigns
import AlgebraicFPP.UnitaryCoverInputs

/-! The negative vectors in a covering unitary factor. -/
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

variable {d : UnitaryBlockDatum p q}
  {G : (F.representation d).InvariantHermitianForm F.conjugation}
  {H : ((UnitarySignatureContext.onCover F L χ).representation d).InvariantHermitianForm
    (UnitarySignatureContext.onCover F L χ).conjugation}

theorem cover_witness (he : G.toForm = H.toForm) {ε : UnitaryDirection}
    {i : Fin p} {j : Fin q} (h : F.DirectionalWitness d G ε i j) :
    (T).DirectionalWitness d H ε i j := by
  obtain ⟨⟨hw,v,hv,hn⟩,hn'⟩ := h
  refine ⟨⟨hw,v,?_,?_⟩,F.cover_neighbor L χ _ _ _ hn'⟩
  · rwa [cover_weightSpace]
  rw [← he]
  exact hn

theorem cover_at_ends (he : G.toForm = H.toForm) {a b : Fin d.length} {r : Bool}
    (h : F.AtEnds d G a b r) : (T).AtEnds d H a b r := by
  obtain ⟨i,j,hd,hs,hv⟩ := h
  exact ⟨i,j,hd,hs,F.cover_witness L χ he hv⟩

/-- The compact signs descend under the common character twist. -/
theorem chain_signs_on_cover (pts : SectionFive.CompactRealization γ) (hχ : χ.IsUnitary γ)
    (h : F.ChainSigns) : (T).ChainSigns := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro d H a r hd hH fit free all
    obtain ⟨G,he⟩ := L.form_of_shifted χ (F.representation d) pts hχ H
    have hG := (F.cover_normalized L χ d H G he.symm).mp hH
    exact F.cover_at_ends L χ he (h.balanced hd hG fit free all)
  · intro d H a b r hd hc hH ℓ z gap low ab reach flat free stop
    obtain ⟨G,he⟩ := L.form_of_shifted χ (F.representation d) pts hχ H
    have hG := (F.cover_normalized L χ d H G he.symm).mp hH
    exact F.cover_at_ends L χ he (h.crossing hd hc hG gap low ab reach flat free stop)
  · intro d H ℓ z hd hc hn hl hp gap
    obtain ⟨G,he⟩ := L.form_of_shifted χ (F.representation d) pts hχ H
    obtain ⟨hn',hl',hp'⟩ := (F.cover_normalized L χ d H G he.symm).mp ⟨hn,hl,hp⟩
    obtain ⟨ε,i,j,hv⟩ := h.fundamental d G ℓ z hd hc hn' hl' hp' gap
    exact ⟨ε,i,j,F.cover_witness L χ he hv⟩
  · intro w hw u i j hs
    exact F.cover_neighbor L χ _ _ _ (h.pieri w hw u i j hs)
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
