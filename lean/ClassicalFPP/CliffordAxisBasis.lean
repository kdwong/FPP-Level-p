import ClassicalFPP.SpinClifford
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexEvenCliffordExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCartanEvenClifford

noncomputable section

open CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]

theorem orderedBasis_as_product (s : Finset I) :
    complexCliffordOrderedBasis (form I) (Pi.basisFun ℂ I) s =
      (List.ofFn fun k : Fin s.card ↦ CliffordAlgebra.ι (form I)
        (Pi.basisFun ℂ I (Set.powersetCard.orderIsoOfFin (Set.powersetCard.ofCard (s := s) rfl) k))).prod := by
  let T : Set.powersetCard I s.card := Set.powersetCard.ofCard rfl
  let e := Set.powersetCard.orderIsoOfFin T
  change complexCliffordOrderedBasis (form I) (Pi.basisFun ℂ I) T.val = _
  rw [← exteriorPowerToClifford_coordinateBasis (form I) (Pi.basisFun ℂ I) s.card T,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  exact exteriorPowerToClifford_ιMulti (form I) _
    (fun j k h ↦ form_ortho _ _ (fun he ↦ h (e.injective (Subtype.ext he))))

/-- An even coordinate word containing the fixed axis anticommutes with that coordinate. -/
theorem evenBasis_coordinate_anticommute {X : Type*} [AddCommGroup X] [Module ℂ X]
    (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X) (i₀ : I)
    (s : {s : Finset I // Even s.card}) (hi : i₀ ∈ s.val) :
    coordinate F i₀ * F (complexCliffordOrderedEvenBasis (form I) (Pi.basisFun ℂ I) form_ortho s).val =
      -(F (complexCliffordOrderedEvenBasis (form I) (Pi.basisFun ℂ I) form_ortho s).val * coordinate F i₀) := by
  let T : Set.powersetCard I s.val.card := Set.powersetCard.ofCard rfl
  let e := Set.powersetCard.orderIsoOfFin T
  let l := List.ofFn fun k : Fin s.val.card ↦ (e k : I)
  have hn : l.Nodup := List.nodup_ofFn_ofInjective
    (fun j k h ↦ e.injective (Subtype.ext h))
  have hm : i₀ ∈ l := by
    obtain ⟨k, hk⟩ := e.surjective ⟨i₀, hi⟩
    exact List.mem_ofFn.mpr ⟨k, congrArg Subtype.val hk⟩
  have hB : (complexCliffordOrderedEvenBasis (form I) (Pi.basisFun ℂ I) form_ortho s).val =
      (l.map (fun j ↦ CliffordAlgebra.ι (form I) (Pi.basisFun ℂ I j))).prod := by
    rw [complexCliffordOrderedEvenBasis_val, orderedBasis_as_product]
    rw [List.map_ofFn]
    rfl
  have hodd : Odd (s.val.card - 1) := by
    have hpos : 0 < s.val.card := Finset.card_pos.mpr ⟨i₀, hi⟩
    obtain ⟨m, hm⟩ := s.property
    exact ⟨m - 1, by omega⟩
  have h := cliffordCoordinate_mul_prod_of_mem (form I) (Pi.basisFun ℂ I) form_ortho i₀ l hn hm
  rw [show l.length = s.val.card from List.length_ofFn, hodd.neg_one_pow, neg_one_smul, ← hB] at h
  simpa only [map_mul, map_neg, coordinate, multiplication, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply] using congrArg F h

end ClassicalFPP.SpinClifford
