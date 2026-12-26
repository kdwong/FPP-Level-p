import ClassicalFPP.SectionFiveQuaternionicFactorHighestAllRanks
import ClassicalFPP.SectionFiveQuaternionicCompactDominantRows
import ClassicalFPP.SectionFiveQuaternionicProductDecompositionAllRanks

/-! Every original compact highest weight is a pair of dominant natural rows, in all ranks. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Highest equations for an original compact factor give a dominant
natural row, including the unique empty row in rank zero. -/
theorem originalCompactFactorHighest_dominant_row
    (r : ℕ) (τ : CompactType (quaternionicCompactCoordinateAlgebra r))
    (χ : Module.Dual ℂ (minusculeCartan (I := Fin r)))
    (hχ : OriginalCompactFactorHighest r τ χ) :
    ∃ μ : Weight r, Antitone μ ∧ χ = minusculeRowWeight (fun i ↦ (μ i : ℂ)) := by
  cases r with
  | zero =>
    refine ⟨0, fun _ _ _ ↦ le_rfl, ?_⟩
    have hf : (fun i : Fin 0 ↦ ((0 : Weight 0) i : ℂ)) = minusculeWeightCoordinates χ :=
      funext (fun i ↦ Fin.elim0 i)
    exact (minusculeRowWeight_coordinates χ).symm.trans (congrArg minusculeRowWeight hf.symm)
  | succ n =>
    letI := τ.action
    let d := (lieAction (Fin τ.dim → ℂ)).comp
      (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)
      (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ d
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)
      (Fin τ.dim → ℂ) := LieModule.compLieHom _ d
    obtain ⟨v, hv, hT, hN⟩ := hχ
    have hpositive : minusculePositiveAlgebra n =
        positiveRootSubalgebra (minusculeCartan (I := Fin (n + 1)))
          (minusculeStandardPositiveElement (n + 1)) :=
      chosenMinusculeStandardPositiveElement_positiveAlgebra n
    have hv' : IsHighestWeightVector (minusculeCartan (I := Fin (n + 1)))
        (minusculePositiveAlgebra n) χ v := by
      refine ⟨hv, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
      · intro H
        exact hT H
      · intro X hX
        have hm := (congrArg (fun N : LieSubalgebra ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) ↦
          X ∈ N) hpositive).mp hX
        exact hN ⟨X, hm⟩
    exact originalCompactType_highest_dominant_row n τ χ ⟨v, hv'⟩

section Product
variable (a b : ℕ)
local notation "ε" => signaturePlaneSign (Fin a) (Fin b)
local notation "P" => originalQuaternionicSymplecticCartanPair a b
local notation "D" => originalQuaternionicCompactWeightData a b
local notation "W" => originalQuaternionicCompactWeightEquiv a b
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling a b
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
attribute [local irreducible] originalQuaternionicCompactWeightEquiv

/-- Every highest weight of every original compact product type is a
pair of dominant natural rows. Either or both factors may have rank zero. -/
theorem originalQuaternionicCompact_highest_rows_all_ranks
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra a b))
    (ψ : Module.Dual ℂ (D).h) (hψ : (D).IsHighestWeight δ ψ) :
    ∃ (ξ : Weight a) (ζ : Weight b), Antitone ξ ∧ Antitone ζ ∧
      ψ = originalQuaternionicRowWeight a b ξ ζ := by
  let hd := originalQuaternionic_compactType_product_decomposition_all_ranks a b δ
  let τ := hd.choose
  let η := hd.choose_spec.choose
  have hprod := hd.choose_spec.choose_spec
  let w := (W).symm ψ
  have hψ' : (D).IsHighestWeight δ (W (w.1, w.2)) :=
    Eq.mpr (congrArg ((D).IsHighestWeight δ) ((W).apply_symm_apply ψ)) hψ
  have hfac := originalQuaternionic_productType_highest_equations_all_ranks a b τ η δ hprod w.1 w.2 hψ'
  have hleft := originalCompactFactorHighest_dominant_row a τ w.1 hfac.1
  have hright := originalCompactFactorHighest_dominant_row b η w.2 hfac.2
  let ξ := hleft.choose
  let ζ := hright.choose
  refine ⟨ξ, ζ, hleft.choose_spec.1, hright.choose_spec.1, ?_⟩
  exact ((W).apply_symm_apply ψ).symm.trans
    (congrArg (fun z ↦ W z) (Prod.ext hleft.choose_spec.2 hright.choose_spec.2))
end Product

end ClassicalFPP.SectionFive
