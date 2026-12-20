import ClassicalFPP.SectionFourPlaneDiscreteSeriesCircle

/-! Orthogonal-plane stability of the two extreme symmetric tensors. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

/-- The determinant-one subgroup of the actual orthogonal plane. -/
def planeDiscreteSO2Element
    (s : ↥(Matrix.specialOrthogonalGroup (Fin 2) ℝ)) :
    planeOriginalPlaneCompact :=
  (typeASpecialOrthogonalToDeterminantKernel (J := Fin 2) s).val

theorem planeDiscreteSO2Element_matrix
    (s : ↥(Matrix.specialOrthogonalGroup (Fin 2) ℝ)) :
    planeDiscreteCompactMatrix (planeDiscreteSO2Element s) =
      s.val.map (algebraMap ℝ ℂ) := by
  rfl

/-- A determinant-one plane element acts diagonally on the positive line. -/
theorem planeDiscreteDefining_positive_SO2
    (s : ↥(Matrix.specialOrthogonalGroup (Fin 2) ℝ)) :
    planeDiscreteDefiningRepresentation (planeDiscreteSO2Element s)
      planeDiscreteDefiningPositive =
        ((s.val 0 0 : ℂ) + Complex.I * (s.val 0 1 : ℂ)) •
          planeDiscreteDefiningPositive := by
  obtain ⟨hdiag, hoff, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp s.property
  ext i
  fin_cases i <;>
    simp [planeDiscreteDefiningRepresentation, planeDiscreteSO2Element_matrix,
      planeDiscreteDefiningPositive, Matrix.mulVec, Matrix.vecHead,
      Matrix.vecTail, hdiag, hoff, smul_eq_mul] <;>
    ring_nf <;>
    norm_num [Complex.I_sq]

/-- A determinant-one plane element acts diagonally on the negative line. -/
theorem planeDiscreteDefining_negative_SO2
    (s : ↥(Matrix.specialOrthogonalGroup (Fin 2) ℝ)) :
    planeDiscreteDefiningRepresentation (planeDiscreteSO2Element s)
      planeDiscreteDefiningNegative =
        ((s.val 0 0 : ℂ) - Complex.I * (s.val 0 1 : ℂ)) •
          planeDiscreteDefiningNegative := by
  obtain ⟨hdiag, hoff, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp s.property
  ext i
  fin_cases i <;>
    simp [planeDiscreteDefiningRepresentation, planeDiscreteSO2Element_matrix,
      planeDiscreteDefiningNegative, Matrix.mulVec, Matrix.vecHead,
      Matrix.vecTail, hdiag, hoff, smul_eq_mul] <;>
    ring_nf <;>
    norm_num [Complex.I_sq]

private theorem planeDiscretePureTensor_eigen (j : ℕ)
    (R : Representation ℂ planeOriginalPlaneCompact (Sym[ℂ]^j (Fin 2 → ℂ)))
    (hR : ∀ g (x : Fin j → (Fin 2 → ℂ)),
      R g (SymmetricPower.tprod ℂ x) =
        SymmetricPower.tprod ℂ (planeDiscreteDefiningRepresentation g ∘ x))
    (g : planeOriginalPlaneCompact) (v : Fin 2 → ℂ) (c : ℂ)
    (hv : planeDiscreteDefiningRepresentation g v = c • v) :
    R g (SymmetricPower.tprod ℂ (fun _ : Fin j => v)) =
      c ^ j • SymmetricPower.tprod ℂ (fun _ : Fin j => v) := by
  rw [hR]
  have hh : (planeDiscreteDefiningRepresentation g ∘
      fun _ : Fin j => v) = fun _ => c • v := by
    funext i
    exact hv
  rw [hh]
  simpa [Finset.prod_const] using
    (SymmetricPower.tprod ℂ (ι := Fin j) (M := Fin 2 → ℂ)).map_smul_univ
      (fun _ => c) (fun _ => v)

theorem planeDiscretePositiveTensor_SO2 (j : ℕ)
    (R : Representation ℂ planeOriginalPlaneCompact (Sym[ℂ]^j (Fin 2 → ℂ)))
    (hR : ∀ g (x : Fin j → (Fin 2 → ℂ)),
      R g (SymmetricPower.tprod ℂ x) =
        SymmetricPower.tprod ℂ (planeDiscreteDefiningRepresentation g ∘ x))
    (s : ↥(Matrix.specialOrthogonalGroup (Fin 2) ℝ)) :
    R (planeDiscreteSO2Element s) (planeDiscretePositiveTensor j) =
      ((s.val 0 0 : ℂ) + Complex.I * (s.val 0 1 : ℂ)) ^ j •
        planeDiscretePositiveTensor j :=
  planeDiscretePureTensor_eigen j R hR _ _ _
    (planeDiscreteDefining_positive_SO2 s)

theorem planeDiscreteNegativeTensor_SO2 (j : ℕ)
    (R : Representation ℂ planeOriginalPlaneCompact (Sym[ℂ]^j (Fin 2 → ℂ)))
    (hR : ∀ g (x : Fin j → (Fin 2 → ℂ)),
      R g (SymmetricPower.tprod ℂ x) =
        SymmetricPower.tprod ℂ (planeDiscreteDefiningRepresentation g ∘ x))
    (s : ↥(Matrix.specialOrthogonalGroup (Fin 2) ℝ)) :
    R (planeDiscreteSO2Element s) (planeDiscreteNegativeTensor j) =
      ((s.val 0 0 : ℂ) - Complex.I * (s.val 0 1 : ℂ)) ^ j •
        planeDiscreteNegativeTensor j :=
  planeDiscretePureTensor_eigen j R hR _ _ _
    (planeDiscreteDefining_negative_SO2 s)

/-- The span of the two extreme symmetric tensors. -/
def planeDiscreteExtremeSpan (j : ℕ) :
    Submodule ℂ (Sym[ℂ]^j (Fin 2 → ℂ)) :=
  Submodule.span ℂ
    (Set.range ![planeDiscretePositiveTensor j, planeDiscreteNegativeTensor j])

theorem planeDiscretePositiveTensor_mem_extremeSpan (j : ℕ) :
    planeDiscretePositiveTensor j ∈ planeDiscreteExtremeSpan j :=
  Submodule.subset_span ⟨0, rfl⟩

theorem planeDiscreteNegativeTensor_mem_extremeSpan (j : ℕ) :
    planeDiscreteNegativeTensor j ∈ planeDiscreteExtremeSpan j :=
  Submodule.subset_span ⟨1, rfl⟩

/-- The extreme two-line span is preserved by every element of the actual
orthogonal plane. -/
theorem planeDiscreteExtremeSpan_invariant (j : ℕ)
    (R : Representation ℂ planeOriginalPlaneCompact (Sym[ℂ]^j (Fin 2 → ℂ)))
    (hR : ∀ g (x : Fin j → (Fin 2 → ℂ)),
      R g (SymmetricPower.tprod ℂ x) =
        SymmetricPower.tprod ℂ (planeDiscreteDefiningRepresentation g ∘ x))
    (g : planeOriginalPlaneCompact)
    (v : Sym[ℂ]^j (Fin 2 → ℂ))
    (hv : v ∈ planeDiscreteExtremeSpan j) :
    R g v ∈ planeDiscreteExtremeSpan j := by
  let N := planeDiscreteExtremeSpan j
  have hmem (a b : Sym[ℂ]^j (Fin 2 → ℂ)) (ha : a ∈ N) (hb : b ∈ N)
      (f : Module.End ℂ (Sym[ℂ]^j (Fin 2 → ℂ)))
      (hfa : f a ∈ N) (hfb : f b ∈ N) :
      ∀ x ∈ Submodule.span ℂ (Set.range ![a, b]), f x ∈ N := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨i, rfl⟩
        fin_cases i
        · exact hfa
        · exact hfb
    | zero => simpa using N.zero_mem
    | add x y hx hy ihx ihy => simpa only [map_add] using N.add_mem ihx ihy
    | smul c x hx ihx => simpa only [map_smul] using N.smul_mem c ihx
  have hSO (s : ↥(Matrix.specialOrthogonalGroup (Fin 2) ℝ))
      (x : Sym[ℂ]^j (Fin 2 → ℂ)) (hx : x ∈ N) :
      R (planeDiscreteSO2Element s) x ∈ N := by
    exact hmem _ _ (planeDiscretePositiveTensor_mem_extremeSpan j)
      (planeDiscreteNegativeTensor_mem_extremeSpan j) _
      (by rw [planeDiscretePositiveTensor_SO2 j R hR s]
          exact N.smul_mem _ (planeDiscretePositiveTensor_mem_extremeSpan j))
      (by rw [planeDiscreteNegativeTensor_SO2 j R hR s]
          exact N.smul_mem _ (planeDiscreteNegativeTensor_mem_extremeSpan j))
      x hx
  have hRef (x : Sym[ℂ]^j (Fin 2 → ℂ)) (hx : x ∈ N) :
      R planeOriginalPlaneReflection x ∈ N := by
    have hPos : R planeOriginalPlaneReflection (planeDiscretePositiveTensor j) =
        planeDiscreteNegativeTensor j := by
      rw [planeDiscretePositiveTensor, hR]
      simp [planeDiscreteNegativeTensor, Function.comp_def,
        planeDiscreteDefining_reflection_positive]
    have hNeg : R planeOriginalPlaneReflection (planeDiscreteNegativeTensor j) =
        planeDiscretePositiveTensor j := by
      rw [planeDiscreteNegativeTensor, hR]
      simp [planeDiscretePositiveTensor, Function.comp_def,
        planeDiscreteDefining_reflection_negative]
    exact hmem _ _ (planeDiscretePositiveTensor_mem_extremeSpan j)
      (planeDiscreteNegativeTensor_mem_extremeSpan j) _
      (by rw [hPos]; exact planeDiscreteNegativeTensor_mem_extremeSpan j)
      (by rw [hNeg]; exact planeDiscretePositiveTensor_mem_extremeSpan j)
      x hx
  have hKernel (c : planeOriginalPlaneCompact)
      (hc : c ∈ (GeneralLinearGroup.det.comp planeOriginalPlaneCompact.subtype).ker)
      (x : Sym[ℂ]^j (Fin 2 → ℂ)) (hx : x ∈ N) : R c x ∈ N := by
    obtain ⟨s, hs⟩ := typeASpecialOrthogonalToDeterminantKernel_surjective
      (⟨c, hc⟩ : (GeneralLinearGroup.det.comp planeOriginalPlaneCompact.subtype).ker)
    have he : planeDiscreteSO2Element s = c := congrArg Subtype.val hs
    rw [← he]
    exact hSO s x hx
  rcases typeAOrthogonal_mem_kernel_or_translate (1 : Fin 2) g with hg | hg
  · exact hKernel g hg v hv
  · let c := planeOriginalPlaneReflection⁻¹ * g
    have hc : c ∈ (GeneralLinearGroup.det.comp planeOriginalPlaneCompact.subtype).ker := hg
    have he : g = planeOriginalPlaneReflection * c := by simp [c]
    rw [he, map_mul, Module.End.mul_apply]
    exact hRef _ (hKernel c hc v hv)

/-- The actual orthogonal-plane representation on the extreme tensor span. -/
def planeDiscreteExtremeSubrepresentation (j : ℕ)
    (R : Representation ℂ planeOriginalPlaneCompact (Sym[ℂ]^j (Fin 2 → ℂ)))
    (hR : ∀ g (x : Fin j → (Fin 2 → ℂ)),
      R g (SymmetricPower.tprod ℂ x) =
        SymmetricPower.tprod ℂ (planeDiscreteDefiningRepresentation g ∘ x)) :
    Subrepresentation R where
  toSubmodule := planeDiscreteExtremeSpan j
  apply_mem_toSubmodule g {v} hv :=
    planeDiscreteExtremeSpan_invariant j R hR g v hv

/-- In positive degree, the two extreme symmetric tensors are linearly
independent. -/
theorem planeDiscreteExtremeTensor_linearIndependent (j : ℕ) (hj : 0 < j) :
    LinearIndependent ℂ
      ![planeDiscretePositiveTensor j, planeDiscreteNegativeTensor j] := by
  let φ : Module.Dual ℂ (Fin 2 → ℂ) :=
    (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ)) -
      Complex.I • (LinearMap.proj 1 : Module.Dual ℂ (Fin 2 → ℂ))
  have hφp : φ planeDiscreteDefiningPositive = 2 := by
    simp [φ, planeDiscreteDefiningPositive, Complex.I_sq]
    ring
  have hφn : φ planeDiscreteDefiningNegative = 0 := by
    simp [φ, planeDiscreteDefiningNegative, Complex.I_sq]
  obtain ⟨P, hP, _⟩ := exists_symmetricPower_dual_pairing (V := Fin 2 → ℂ) j
  let ψ : Module.Dual ℂ (Sym[ℂ]^j (Fin 2 → ℂ)) :=
    P (SymmetricPower.tprod ℂ (fun _ : Fin j => φ))
  have hpos : ψ (planeDiscretePositiveTensor j) = (2 : ℂ) ^ j := by
    have h := hP (fun _ : Fin j => φ)
      (fun _ : Fin j => planeDiscreteDefiningPositive)
    simpa [ψ, planeDiscretePositiveTensor, hφp, Finset.prod_const,
      Finset.sum_const, Fintype.card_perm, mul_assoc,
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)] using h
  have hneg : ψ (planeDiscreteNegativeTensor j) = 0 := by
    have h := hP (fun _ : Fin j => φ)
      (fun _ : Fin j => planeDiscreteDefiningNegative)
    simpa [ψ, planeDiscreteNegativeTensor, hφn, Finset.prod_const,
      zero_pow hj.ne', Finset.sum_const] using h
  apply linearIndependent_fin2.mpr
  refine ⟨planeDiscreteNegativeTensor_ne_zero j, ?_⟩
  intro a he
  have hh := congrArg ψ he
  have hzero : (2 : ℂ) ^ j = 0 := by
    simpa [hpos, hneg] using hh.symm
  exact (pow_ne_zero j (by norm_num : (2 : ℂ) ≠ 0)) hzero

/-- The extreme orthogonal constituent has dimension two in positive degree. -/
theorem planeDiscreteExtremeSpan_finrank (j : ℕ) (hj : 0 < j) :
    Module.finrank ℂ (planeDiscreteExtremeSpan j) = 2 := by
  unfold planeDiscreteExtremeSpan
  rw [finrank_span_eq_card (planeDiscreteExtremeTensor_linearIndependent j hj)]
  simp

end ClassicalFPP.SectionFour.RealPlane
