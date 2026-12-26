import ClassicalFPP.SpinResidual

noncomputable section

open CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]

private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

/-- An even coordinate monomial avoiding the fixed axis is an actual residual spin element. -/
theorem exists_residual_basisWord (i₀ : I) (s : {s : Finset I // Even s.card}) (hi : i₀ ∉ s.val) :
    ∃ g : spinGroup (residualForm i₀),
      realSpinToComplexEvenClifford (fun _ : I ↦ (-1 : ℝ)) (residualInclusion i₀ g) =
        complexCliffordOrderedEvenBasis (form I) (Pi.basisFun ℂ I) form_ortho s := by
  let e := Set.powersetCard.orderIsoOfFin (Set.powersetCard.ofCard (s := s.val) rfl)
  have hp (a : Fin s.val.card) : Pi.basisFun ℝ I (e a) i₀ = 0 := by
    have hn : i₀ ≠ (e a : I) := fun h ↦ hi (h.symm ▸ (e a).property)
    rw [Pi.basisFun_apply, Pi.single_apply]
    exact if_neg hn
  let q (a : Fin s.val.card) : residualSpace i₀ := ⟨Pi.basisFun ℝ I (e a), hp a⟩
  let l := List.ofFn q
  have hq (a : Fin s.val.card) : residualForm i₀ (q a) = -1 :=
    typeDCliffordCoordinate_sq (-1) (e a : I)
  have hm : (l.map (CliffordAlgebra.ι (residualForm i₀))).prod ∈ spinGroup (residualForm i₀) := by
    apply vector_product_mem_spinGroup (residualForm i₀) l
    · intro v hv
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hv
      rw [hq]
      norm_num
    · simpa only [l, List.length_ofFn] using s.property
    · simp only [l, List.map_ofFn, Function.comp_def, hq, List.prod_ofFn,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, s.property.neg_one_pow]
  let g : spinGroup (residualForm i₀) := ⟨_, hm⟩
  have hg : (residualInclusion i₀ g : CliffordAlgebra (realForm I)) =
      (cliffordOrderedEvenBasis (realForm I) (Pi.basisFun ℝ I)
        (typeDCliffordCoordinate_ortho (-1)) s).val := by
    rw [cliffordOrderedEvenBasis_val, cliffordOrderedBasis_apply (realForm I) (Pi.basisFun ℝ I)
      (typeDCliffordCoordinate_ortho (-1))]
    change CliffordAlgebra.map (residualEmbedding i₀)
      ((l.map (CliffordAlgebra.ι (residualForm i₀))).prod) = _
    simp only [map_list_prod, l, List.map_ofFn, Function.comp_def, CliffordAlgebra.map_apply_ι]
    rfl
  refine ⟨g, ?_⟩
  apply Subtype.ext
  change complexifyCoordinateClifford (fun _ : I ↦ (-1 : ℝ)) (residualInclusion i₀ g).val = _
  rw [hg]
  exact congrArg Subtype.val (complexifyCoordinateEvenClifford_basis (fun _ : I ↦ (-1 : ℝ))
    (typeDCliffordCoordinate_ortho (-1)) form_ortho s)

end ClassicalFPP.SpinClifford
