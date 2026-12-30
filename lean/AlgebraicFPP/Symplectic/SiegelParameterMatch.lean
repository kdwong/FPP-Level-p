import AlgebraicFPP.Symplectic.SiegelBlockLabels
import AlgebraicFPP.Symplectic.FibreUniqueness
import AlgebraicFPP.Symplectic.QuaternionicRadicalShift
import AlgebraicFPP.Symplectic.QuaternionicLevis

/-! The quaternionic and unitary Cartan data obtained from the same
infinitesimal character, with no choice of a common Weyl representative. -/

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

/-- A choice of coordinates for the infinitesimal character on the
content Levi does not affect the resulting pairs or unmatched entries. -/
theorem siegel_parameter_match (X : Representations.{0} (Q).leviPair) (hn : Nontrivial X.V)
    (lam η : Dual ℂ (Q).C.h) (hχ : (Q).HasLeviInfinitesimalCharacter X lam)
    (hψ : (Q).HasLeviInfinitesimalCharacter X η)
    {f : CartanData} (rows : f.Rows (c))
    (spec : f.Spectrum (c) (fun i ↦ ((b).repr (lam + (Q).rhoU) i).re))
    {d : UnitaryBlockDatum p q} (hd : d.IsValid) (he : d.lowestWeight = quaternionicUnitaryWeight α β)
    (hη : BlockCharacter d (p + q + 1) (fun i ↦ (b).repr η i)) :
    f = SiegelBlocks.cartan d hd (offset p q) := by
  have hperm (x : ℝ) (n : ℕ) [Nonempty (Fin n)] (e : Fin n ≃ {i // (c) i = x}) :
      ∃ σ : Equiv.Perm (Fin n), ∀ i, (b).repr lam (e (σ i)).val =
        (b).repr η (e i).val :=
    (D).coordinate_permutation («Q» := Q) e (diagonal α β hα hβ i₀)
      (a) (matrix_unit α β hα hβ i₀) X hn lam η hχ hψ
  have ht := same_fibre_labels (c) (fun i ↦ (b).repr lam i) (fun i ↦ (b).repr η i)
    (fun x z ↦ (x, z.re - Rows.centre α β x)) hperm
  refine CartanData.eq_of_spectrum rows (block_rows α β hd he) spec ?_
  unfold CartanData.Spectrum
  refine (translated_labels α β hd he _ hη).trans (ht.symm.trans ?_)
  apply Multiset.map_congr rfl
  intro i _
  simp only [map_add,Finsupp.add_apply,Complex.add_re,centre_eq α β hα hβ i₀]
  congr 1
  ring

theorem siegel_describes (X : Representations.{0} (Q).leviPair) (hn : Nontrivial X.V)
    (lam : Dual ℂ (Q).C.h) (hχ : (Q).HasLeviInfinitesimalCharacter X lam)
    {f : CartanData} (rows : f.Rows (c))
    (spec : f.Spectrum (c) (fun i ↦ ((b).repr (lam + (Q).rhoU) i).re))
    {d : UnitaryBlockDatum p q} (hd : d.IsValid) (he : d.lowestWeight = quaternionicUnitaryWeight α β)
    (h : ∃ η, (Q).HasLeviInfinitesimalCharacter X η ∧
      BlockCharacter d (p + q + 1) (fun i ↦ (b).repr η i)) :
    f.Describes (((p : ℝ) + q + 1) / 2) d := by
  obtain ⟨η,hψ,hη⟩ := h
  rw [siegel_parameter_match α β hα hβ i₀ X hn lam η hχ hψ rows spec hd he hη]
  exact SiegelBlocks.describes d hd (offset p q)

end ClassicalFPP.SectionFive.Contents
