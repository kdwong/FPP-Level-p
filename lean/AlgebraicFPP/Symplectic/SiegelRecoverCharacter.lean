import AlgebraicFPP.Symplectic.SiegelBlockEnumeration
import AlgebraicFPP.Symplectic.QuaternionicRadicalShift
import AlgebraicFPP.Symplectic.QuaternionicLevis

/-! The inducing parameter for the unitary group, recovered before induction. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Contents
open PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "I" => Fin p ⊕ Fin q
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "H" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q
local notation "a₀" => originalQuaternionicCompactCartanBasis p q
local notation "b" => originalQuaternionicFullWeightBasis p q
private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "c" => quaternionicContentCoordinates α β
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "j" => LieSubalgebra.inclusion (Q).cartan_le_levi
local notation "a" => coordinateBasis p q
local notation "D" => realization α β hα hβ i₀
open Langlands.HarishChandra
open SiegelBlocks
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

theorem imaginary_shift_zero (i : I) : ((b).repr (Q).rhoU i).im = 0 := by
  rw [rho_repr]
  change (SymplecticSum.traceEntry (Rows.labels α β) i / 2).im = 0
  rw [trace_count]
  norm_num [Complex.div_im]

/-- The fine Levi parameter and the two compact rows determine a valid
unitary block datum. Its split character agrees on each factor, including
all multiplicities. The common translation is the determinant twist. -/
theorem recover_unitary_blocks (lam : Dual ℂ (Q).C.h)
    (hr : ∀ i, ((b).repr (lam + (Q).rhoU) i).im = 0)
    {f : CartanData} (rows : f.Rows (c))
    (spec : f.Spectrum (c) (fun i ↦ ((b).repr (lam + (Q).rhoU) i).re)) :
    ∃ d : UnitaryBlockDatum p q, d.IsValid ∧ d.lowestWeight = quaternionicUnitaryWeight α β ∧
      BlockCharacter d (p + q + 1) (fun i ↦ (b).repr lam i) ∧
        f.Describes (offset p q) d := by
  obtain ⟨d,hd,he,hf⟩ := exists_datum hα hβ rows
  refine ⟨d,hd,he,?_,hf ▸ SiegelBlocks.describes d hd (offset p q)⟩
  apply of_labels d hd he
  · intro i
    have hi := hr i
    rw [map_add,Finsupp.add_apply,Complex.add_im,imaginary_shift_zero α β hα hβ i₀,add_zero] at hi
    exact hi
  · rw [hf]
    unfold CartanData.Spectrum at spec
    refine spec.trans (Multiset.map_congr rfl ?_)
    intro i _
    simp only [map_add,Finsupp.add_apply,Complex.add_re,centre_eq α β hα hβ i₀]
    congr 1
    ring

end ClassicalFPP.SectionFive.Contents
