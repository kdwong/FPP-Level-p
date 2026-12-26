import ClassicalFPP.SpinClifford

noncomputable section

open scoped TensorProduct BigOperators

namespace ClassicalFPP.SpinClifford

variable {I : Type} {X Y : Type*} [Fintype I] [LinearOrder I]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)
  (he : Even (Fintype.card I)) (ε : ℂ)

/-- The Clifford tensor inclusion with its opposite-chirality target retained. -/
def halfInclusion : chirality F ε →ₗ[ℂ] (I → ℂ) ⊗[ℂ] chirality F (-ε) :=
  ∑ i, ((TensorProduct.mk ℂ (I → ℂ) (chirality F (-ε))) (Pi.basisFun ℂ I i)).comp
    (halfMultiplication F he ε i)

theorem halfInclusion_val (x : chirality F ε) :
    TensorProduct.map LinearMap.id (chirality F (-ε)).subtype (halfInclusion F he ε x) =
      inclusion F x.val := by
  simp only [halfInclusion, inclusion, LinearMap.sum_apply, LinearMap.comp_apply,
    TensorProduct.mk_apply, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
    Submodule.subtype_apply, halfMultiplication_val]

theorem halfInclusion_injective [Nonempty I] : Function.Injective (halfInclusion F he ε) := by
  intro x y h
  apply Subtype.ext
  apply inclusion_injective F
  exact (halfInclusion_val F he ε x).symm.trans
    ((congrArg (TensorProduct.map LinearMap.id (chirality F (-ε)).subtype) h).trans
      (halfInclusion_val F he ε y))

/-- The oriented plane operator restricted to a fixed chirality. -/
def halfRotation (i j : I) : Module.End ℂ (chirality F ε) :=
  (rotation F i j).restrict fun x hx ↦ by
    change (-(1 / 2 : ℂ)) • coordinate F i (coordinate F j x) ∈ chirality F ε
    apply Submodule.smul_mem
    simpa only [neg_neg] using multiplication_mem_chirality F he (-ε) (Pi.basisFun ℂ I i)
      (multiplication_mem_chirality F he ε (Pi.basisFun ℂ I j) hx)

@[simp] theorem halfRotation_val (i j : I) (x : chirality F ε) :
    (halfRotation F he ε i j x).val = rotation F i j x.val := rfl

theorem halfRotation_coordinate (i j : I) :
    (halfRotation F he (-ε) i j).comp (halfMultiplication F he ε j) =
      (1 / 2 : ℂ) • halfMultiplication F he ε i := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun T : Module.End ℂ X ↦ T x.val) (rotation_coordinate F i j)

/-- The projected rank-one end expression, with a fixed inducing-fibre map. -/
def endTransition (i₀ : I) (φ : chirality F (-ε) →ₗ[ℂ] Y) (x : ℂ) :
    chirality F ε →ₗ[ℂ] Y :=
  (x + ((Fintype.card I - 1 : ℕ) : ℂ) / 2) • φ.comp (halfMultiplication F he ε i₀) -
    ∑ j ∈ Finset.univ.erase i₀,
      φ.comp ((halfRotation F he (-ε) i₀ j).comp (halfMultiplication F he ε j))

/-- Every tangent term is retained; their sum cancels the half-sum of roots. -/
theorem endTransition_eq (i₀ : I) (φ : chirality F (-ε) →ₗ[ℂ] Y) (x : ℂ) :
    endTransition F he ε i₀ φ x = x • φ.comp (halfMultiplication F he ε i₀) := by
  have hs : (∑ j ∈ Finset.univ.erase i₀,
      φ.comp ((halfRotation F he (-ε) i₀ j).comp (halfMultiplication F he ε j))) =
      (((Fintype.card I - 1 : ℕ) : ℂ) / 2) • φ.comp (halfMultiplication F he ε i₀) := by
    simp only [halfRotation_coordinate, LinearMap.comp_smul, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, div_eq_mul_inv, one_mul]
  rw [endTransition, hs, ← sub_smul, add_sub_cancel_right]

/-- A nonzero fibre projection remains nonzero on the end map at every nonzero parameter. -/
theorem endTransition_ne_zero (i₀ : I) (φ : chirality F (-ε) →ₗ[ℂ] Y)
    (hφ : φ ≠ 0) {x : ℂ} (hx : x ≠ 0) : endTransition F he ε i₀ φ x ≠ 0 := by
  rw [endTransition_eq]
  apply smul_ne_zero hx
  intro h
  apply hφ
  ext y
  obtain ⟨v, hv⟩ := (halfMultiplication_bijective F he ε i₀).surjective y
  have hzero := LinearMap.congr_fun h v
  simpa only [LinearMap.comp_apply, hv, LinearMap.zero_apply] using hzero

end ClassicalFPP.SpinClifford
