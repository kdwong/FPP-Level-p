import SharedGK.Modules.Basic
import AlgebraicFPP.SignedCartanWeyl
import ClassicalFPP.SectionFourFineStages

/-! The actual selected parameter of §4 and its ordinary inducing labels. -/

noncomputable section
open Langlands.HarishChandra

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 430000
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hδ : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hw : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))

local notation "c" => signedContent μ


/-- Compensation on every generating reflection, with simultaneous
multiplicities and continuous parameters. -/
def RealFineSupport.ordinaryLines (d : RealFineSupport) : Multiset (ℂ × ℝ) :=
  d.lines.map fun z ↦ (d.lineShift * (-1 : ℂ)^z.1.toNat, z.2)

theorem RealFineSupport.ordinaryLines_of_fine {d : RealFineSupport} {L : OrdinaryLines}
    (h : d.HasLines L) (I : Fintype L.ι) :
    d.ordinaryLines = (@Finset.univ _ I).val.map (fun i ↦
      ((-1 : ℂ)^(d.single.card + (decide (i ∈ L.sign)).toNat), L.x i)) := by
  obtain ⟨J,hJ⟩ := h
  obtain rfl := Subsingleton.elim J I
  rw [ordinaryLines,hJ,lineShift_eq,Multiset.map_map]
  simp only [Function.comp_def,pow_add]

/-- Fix a lowest type and the actual lowest-type correspondent. Any
representative of its fine character in the Weyl group of the Levi
recovers the same unmatched coordinates and the same planes. -/
theorem RealFineAt.discrete_labels {d g : RealFineSupport}
    (hd : RealFineAt μ hμ X δ hX hδ hw h23 d)
    (ξ ρ : Fin n → ℂ) (hg : g.FineCharacter (c) ξ ρ)
    (hr : ∀ i, (c) i ≠ 0 → (ξ i + ρ i).re = restoredFineRow μ hμ X δ hX hδ hw h23 i) :
    d.single = g.single ∧ d.planes = g.planes := by
  obtain ⟨hc,hv⟩ := RealFineSupport.FineCharacter.restored g hg
  refine d.discrete_eq_of_signed (hd.2.1.trans hc.symm) ?_
  rw [hd.2.2.1,hv]
  apply Multiset.map_congr rfl
  intro i hi
  rw [RealFineSupport.signedPair,RealFineSupport.signedPair,hr i (Finset.mem_filter.mp
    (Finset.mem_val.mp hi)).2]

/-- For a common choice of central ordinary quotient this identifies
the complete inducing data, including the finite line characters. -/
theorem RealFineAt.ordinary_labels {d g : RealFineSupport} {L : OrdinaryLines}
    (hd : RealFineAt μ hμ X δ hX hδ hw h23 d)
    (ξ ρ : Fin n → ℂ) (hg : g.FineCharacter (c) ξ ρ)
    (hr : ∀ i, (c) i ≠ 0 → (ξ i + ρ i).re = restoredFineRow μ hμ X δ hX hδ hw h23 i)
    (hl : d.HasLines L) (hl' : g.HasLines L) :
    d.single = g.single ∧ d.planes = g.planes ∧ d.ordinaryLines = g.ordinaryLines := by
  obtain ⟨hu,hp⟩ := RealFineAt.discrete_labels n μ hμ X δ hX hδ hw h23 hd ξ ρ hg hr
  refine ⟨hu,hp,?_⟩
  let I := hl'.choose
  rw [RealFineSupport.ordinaryLines_of_fine hl I,
    RealFineSupport.ordinaryLines_of_fine hl' I,hu]

#print axioms RealFineAt.ordinary_labels
end ClassicalFPP.SectionFour
