import ClassicalFPP.SectionSevenWords

/-! Clifford conjugation by an even product and the full-subset scalar. -/

noncomputable section
open scoped Classical TensorProduct
open Module Langlands.RealCoveringGroups ClassicalFPP.SpinClifford
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ClassicalFPP.SectionSeven.Axes

variable {c : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X] (C : Axes c X)

private theorem through (T : End ℂ X) (s : Signs c) (a : Fin c → ℤˣ)
    (h : ∀ i x, T (C.step s i x) = ((a i).val : ℂ) • C.step s i (T x)) (x : X) :
    T (C.lift s x) = (((∏ i, a i).val : ℤ) : ℂ) • C.lift s (T x) := by
  unfold lift
  rw [← prod_order]
  generalize order c = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, End.mul_apply, h, ih, map_smul, smul_smul,
      Units.val_mul, Int.cast_mul]

theorem coordinate_lift (i : Fin c) (s : Signs c) (x : X) :
    C.op i (C.lift s x) = ((s.val i).val : ℂ) • C.lift s (C.op i x) := by
  let a := fun j ↦ s.val j * if j = i then s.val j else 1
  have ha : ∏ j, a j = s.val i := by
    have he : ∏ j, s.val j = 1 := s.property
    unfold a
    rw [Finset.prod_mul_distrib, he, one_mul]
    simp
  conv_rhs => lhs; rw [← ha]
  apply C.through
  intro j y
  by_cases h : j = i
  · subst j
    simp [a, step, Int.units_mul_self]
    split <;> simp
  rcases Int.units_eq_one_or (s.val j) with hs | hs
  · simp [step, a, hs]
  simp [step, a, hs, h, C.orthogonal (Ne.symm h)]

theorem even_lift (T : End ℂ X) (ha : ∀ i x, T (C.op i x) = -C.op i (T x))
    (s : Signs c) (x : X) : T (C.lift s x) = C.lift s (T x) := by
  have hh := C.through T s s.val (fun i y ↦ by
    rcases Int.units_eq_one_or (s.val i) with h | h <;> simp [step, h, ha]) x
  rw [show ∏ i, s.val i = 1 from s.property] at hh
  simpa using hh

variable {I : Type} [Fintype I] [LinearOrder I]
    (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X) (e : Fin c ↪ I)

theorem commutes_volume (he : Even (Fintype.card I)) (s : Signs c) (x : X) :
    volume F ((ofClifford F e).lift s x) = (ofClifford F e).lift s (volume F x) :=
  (ofClifford F e).even_lift (volume F) (fun i x ↦
    LinearMap.congr_fun (volume_multiplication F he (Pi.basisFun ℂ I (e i))) x) s x

def halfLift (he : Even (Fintype.card I)) (ε : ℂ) (s : Signs c) :
    End ℂ (chirality F ε) :=
  (((ofClifford F e).lift s).comp (chirality F ε).subtype).codRestrict _ fun x ↦ by
    rw [End.mem_eigenspace_iff, LinearMap.comp_apply, Submodule.subtype_apply,
      commutes_volume F e he, End.mem_eigenspace_iff.mp x.property, map_smul]

open private Langlands.RealCoveringGroups.cliffordBasis_as_list
  Langlands.RealCoveringGroups.subsetOrderList
  from LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordVolumeDegrees

variable (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ X)

theorem full_lift (h : c % 2 = 0) :
    volume G = Complex.I ^ cliffordMonomialSquareExponent c •
      (ofClifford G (Function.Embedding.refl _)).lift (allMinus h) := by
  rw [volume, normalizedCoordinateCliffordVolume, map_smul, Fintype.card_fin,
    Langlands.RealCoveringGroups.cliffordBasis_as_list _ _ form_ortho, map_list_prod]
  congr 1
  simp only [lift, List.map_map, allMinus]
  rfl

/-- The full even sign change on a half-spinor is scalar. -/
theorem half_scalar (h : c % 2 = 0) (he : Even (Fintype.card (Fin c))) (ε : ℂ) :
    ∃ z : ℂ, halfLift G (Function.Embedding.refl _) he ε (allMinus h) = z • (1 : End ℂ _) := by
  let a := Complex.I ^ cliffordMonomialSquareExponent c
  have ha : a ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  refine ⟨a⁻¹ * ε, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  have ht := End.mem_eigenspace_iff.mp x.property
  rw [full_lift G h, LinearMap.smul_apply] at ht
  change (ofClifford G (Function.Embedding.refl _)).lift (allMinus h) x.val =
    (a⁻¹ * ε) • x.val
  rw [mul_smul, ← ht, inv_smul_smul₀ ha]

end ClassicalFPP.SectionSeven.Axes
