import ClassicalFPP.SectionFourCentralZeroFineClassification
import ClassicalFPP.SectionFourZeroCompactReciprocity
import ClassicalFPP.SectionFourSignExteriorFlags
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! The multiplicity of a prescribed finite sign character in the
restricted exterior compact type. -/

noncomputable section

open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical BigOperators

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {r : ℕ}
local notation "B" => ZeroSignCoordinateAlgebra r
local notation "G" => ZeroSignCharacters r
private def zeroSignProduct (S : Finset (Fin r)) : G :=
  ∏ i ∈ S, Multiplicative.ofAdd (Pi.single i 1)

private theorem zeroSignProduct_injective : Function.Injective (zeroSignProduct (r := r)) := by
  intro S T eq
  have h (U : Finset (Fin r)) (i : Fin r) :
      (zeroSignProduct U).toAdd i = if i ∈ U then (1 : ZMod 2) else 0 := by
    rw [zeroSignProduct, toAdd_prod, Finset.sum_apply]
    change (∑ j ∈ U, (Pi.single j (1 : ZMod 2) : Fin r → ZMod 2) i) = _
    simp only [Pi.single_apply, Finset.sum_ite_eq]
  apply Finset.ext
  intro i
  have hi := congrArg (fun a : G ↦ a.toAdd i) eq
  rw [h, h] at hi
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all

private theorem zeroExterior_weight_projection {k : ℕ} (S : Set.powersetCard (Fin r) k) :
    let E := corestrictRationalComodule (zeroSignRestriction r).toCoalgHom
      (centralNativeCompactExterior r k)
    let b := (Pi.basisFun ℂ (Fin r)).exteriorPower k
    groupAlgebraWeightComponent E (zeroSignProduct S.val) =
      (LinearMap.toSpanSingleton ℂ _ (b S)).comp (b.coord S) := by
  intro E b
  classical
  apply b.ext
  intro T
  change LinearMap.tensorComponent ((MonoidAlgebra.basis G ℂ).coord (zeroSignProduct S.val))
    (E.coact (b T)) = b.coord S (b T) • b S
  rw [zeroExterior_coact_basis]
  have hchar : (∏ i ∈ T.val, zeroSignCoordinate r i) = MonoidAlgebra.of ℂ G (zeroSignProduct T.val) := by
    simp only [zeroSignProduct, map_prod, zeroSignCoordinate]
  rw [hchar, LinearMap.tensorComponent_tmul]
  change (MonoidAlgebra.basis G ℂ).coord (zeroSignProduct S.val)
    (MonoidAlgebra.basis G ℂ (zeroSignProduct T.val)) • b T = _
  by_cases h : T = S
  · subst T
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
  · have hn : zeroSignProduct T.val ≠ zeroSignProduct S.val :=
      fun hχ ↦ h (Subtype.ext (zeroSignProduct_injective hχ))
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, h, hn,
      if_false, zero_smul]

/-- The dimension of the space of maps from the restricted compact
exterior type to the prescribed inducing sign character is at most one. -/
theorem zeroExterior_inducingHom_finrank_le_one {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ))))
    (S : Set.powersetCard (Fin (n + 1)) k) :
    letI := corestrictRationalComodule (zeroSignRestriction (n + 1)).toCoalgHom δ.action
    letI := (centralSubsetSignModule S.val).coaction
    Module.finrank ℂ (Hom ℂ (ZeroSignCoordinateAlgebra (n + 1))
      (Fin δ.dim → ℂ) (centralSubsetSignModule S.val).V) ≤ 1 := by
  let V := Fin δ.dim → ℂ
  let C := ZeroSignCoordinateAlgebra (n + 1)
  let d := corestrictRationalComodule (zeroSignRestriction (n + 1)).toCoalgHom δ.action
  let E := corestrictRationalComodule (zeroSignRestriction (n + 1)).toCoalgHom
    (centralNativeCompactExterior (n + 1) k)
  let T := centralSubsetSignModule S.val
  let g : ZeroSignCharacters (n + 1) := zeroSignProduct S.val
  let p := groupAlgebraWeightComponent d g
  let q := groupAlgebraWeightComponent E g
  let b := (Pi.basisFun ℂ (Fin (n + 1))).exteriorPower k
  let _ := δ.action
  let _ := centralNativeCompactExterior (n + 1) k
  obtain ⟨I, hI⟩ := original_compact_exterior_rational_embedding hk δ hδ
  let _ := d
  let _ := E
  let _ := T.coaction
  let f := corestrictHom (zeroSignRestriction (n + 1)).toCoalgHom I
  have hcomp (x : V) : f (p x) = q (f x) := by
    let c := (MonoidAlgebra.basis (ZeroSignCharacters (n + 1)) ℂ).coord g
    have h := congrArg (LinearMap.tensorComponent c) (f.map_coact_apply x)
    change LinearMap.tensorComponent c (TensorProduct.map f.toLinearMap LinearMap.id (d.coact x)) = _ at h
    rw [LinearMap.tensorComponent_map, LinearMap.comp_id] at h
    exact h
  have hq : q = (LinearMap.toSpanSingleton ℂ _ (b S)).comp (b.coord S) :=
    zeroExterior_weight_projection S
  let R := p.range
  let J : R →ₗ[ℂ] (ℂ ∙ b S : Submodule ℂ _) :=
    (f.toLinearMap.comp R.subtype).codRestrict _ (by
      rintro ⟨x, hx⟩
      obtain ⟨v, rfl⟩ := hx
      change f (p v) ∈ (ℂ ∙ b S : Submodule ℂ _)
      rw [hcomp, hq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  have hJ : Function.Injective J := by
    intro x y he
    apply Subtype.ext
    apply hI
    exact congrArg Subtype.val he
  have hR := LinearMap.finrank_le_finrank_of_injective (f := J) hJ
  rw [finrank_span_singleton (b.ne_zero S)] at hR
  have hp (F : Hom ℂ C V T.V) (x : V) : F (p x) = F x := by
    let c := (MonoidAlgebra.basis (ZeroSignCharacters (n + 1)) ℂ).coord g
    have he := congrArg (LinearMap.tensorComponent c) (F.map_coact_apply x)
    change LinearMap.tensorComponent c (TensorProduct.map F.toLinearMap LinearMap.id (d.coact x)) =
      LinearMap.tensorComponent c (T.coact (F x)) at he
    rw [LinearMap.tensorComponent_map, LinearMap.comp_id, centralSubsetSignModule_coact,
      LinearMap.tensorComponent_tmul] at he
    have hχ : (∏ i ∈ S.val, zeroSignCoordinate (n + 1) i) = MonoidAlgebra.of ℂ _ g := by
      simp only [g, zeroSignProduct, zeroSignCoordinate, map_prod]
    rw [hχ] at he
    change F (p x) = (MonoidAlgebra.basis (ZeroSignCharacters (n + 1)) ℂ).coord g
      (MonoidAlgebra.basis (ZeroSignCharacters (n + 1)) ℂ g) • F x at he
    simpa only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      one_smul] using he
  let L : Hom ℂ C V T.V →ₗ[ℂ] Module.Dual ℂ R :=
    { toFun := fun F ↦ F.toLinearMap.comp R.subtype
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hL : Function.Injective L := by
    intro F F' h
    apply Hom.ext
    intro x
    have he := LinearMap.congr_fun h (⟨p x, LinearMap.mem_range_self p x⟩ : R)
    change F (p x) = F' (p x) at he
    exact (hp F x).symm.trans (he.trans (hp F' x))
  have h := LinearMap.finrank_le_finrank_of_injective (f := L) hL
  change Module.finrank ℂ (Hom ℂ C V T.V) ≤ Module.finrank ℂ (Module.Dual ℂ R) at h
  rw [Subspace.dual_finrank_eq] at h
  exact h.trans hR

private theorem zeroExterior_basis_same_orbit {k : ℕ} (S T : Set.powersetCard (Fin r) k) :
    ∃ q : (ℂ ⊗[ℝ] (compactSymplecticCoordinateAlgebra r : Type)) →ₐ[ℂ] ℂ,
      let b := (Pi.basisFun ℂ (Fin r)).exteriorPower k
      atPoint q (centralNativeCompactExterior r k) (b T) = b S := by
  classical
  let i := T.val.orderIsoOfFin T.prop
  let j := S.val.orderIsoOfFin S.prop
  let e := i.toEquiv.symm.trans j.toEquiv
  let σ := e.extendSubtype
  let M : Matrix.GeneralLinearGroup (Fin r) ℂ :=
    ⟨(σ⁻¹).permMatrix ℂ, σ.permMatrix ℂ,
      by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one],
      by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩
  refine ⟨nativePointOfMatrix M, ?_⟩
  intro b
  have hm (u : Fin r) :
      M.val.toLin' (Pi.basisFun ℂ (Fin r) u) = Pi.basisFun ℂ (Fin r) (σ u) := by
    rw [Matrix.toLin'_apply, show M.val = (σ⁻¹).permMatrix ℂ from rfl, Matrix.permMatrix_mulVec]
    ext a
    have ha : (σ.symm a = u) ↔ (a = σ u) := σ.symm_apply_eq
    simp [Pi.basisFun_apply, Pi.single_apply, ha]
  have hσ (a : Fin k) : σ (T.val.orderEmbOfFin T.prop a) = S.val.orderEmbOfFin S.prop a := by
    change e.extendSubtype (i a).val = (j a).val
    rw [Equiv.extendSubtype_apply_of_mem e _ (i a).property]
    change (j (i.symm (i a))).val = (j a).val
    rw [i.symm_apply_apply]
  change atPoint (nativePointOfMatrix M) (centralNativeCompactExterior r k)
    ((Pi.basisFun ℂ (Fin r)).exteriorPower k T) = (Pi.basisFun ℂ (Fin r)).exteriorPower k S
  rw [centralNativeCompactExterior, exteriorPower_atPoint, nativeDefining_atPointOfMatrix,
    exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
  congr 1
  funext a
  exact (hm _).trans (congrArg (Pi.basisFun ℂ (Fin r)) (hσ a))

/-- The map to a prescribed sign line is the corresponding exterior
coordinate functional on the actual lowest compact type. -/
theorem zeroExterior_exists_inducingHom_coordinate {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ))))
    (S : Set.powersetCard (Fin (n + 1)) k) :
    let _ := δ.action
    let _ := centralNativeCompactExterior (n + 1) k
    let _ := corestrictRationalComodule (zeroSignRestriction (n + 1)).toCoalgHom δ.action
    let _ := (centralSubsetSignModule S.val).coaction
    ∃ (I : Hom ℂ (ℂ ⊗[ℝ] (compactSymplecticCoordinateAlgebra (n + 1) : Type))
          (Fin δ.dim → ℂ) (⋀[ℂ]^k (Fin (n + 1) → ℂ)))
      (F : Hom ℂ (ZeroSignCoordinateAlgebra (n + 1))
          (Fin δ.dim → ℂ) (centralSubsetSignModule S.val).V),
      Function.Bijective I ∧ F ≠ 0 ∧
        ∀ v, F v = ((Pi.basisFun ℂ (Fin (n + 1))).exteriorPower k).coord S (I v) := by
  let C := ZeroSignCoordinateAlgebra (n + 1)
  let d := corestrictRationalComodule (zeroSignRestriction (n + 1)).toCoalgHom δ.action
  let E := centralNativeCompactExterior (n + 1) k
  let dE := corestrictRationalComodule (zeroSignRestriction (n + 1)).toCoalgHom E
  let T := centralSubsetSignModule S.val
  let b := (Pi.basisFun ℂ (Fin (n + 1))).exteriorPower k
  let _ := δ.action
  let _ := E
  obtain ⟨I, hI, v, _, hv⟩ := original_compact_exterior_highest_rational_embedding hk δ hδ
  have hb (A : Set.powersetCard (Fin (n + 1)) k) : b A ∈ LinearMap.range I.toLinearMap := by
    obtain ⟨q, hq⟩ := zeroExterior_basis_same_orbit A (centralExteriorSubset hk)
    refine ⟨atPoint q δ.action v, ?_⟩
    have h := atPoint_natural q I.toLinearMap I.map_coact v
    change atPoint q E (I v) = I (atPoint q δ.action v) at h
    rw [hv] at h
    exact h.symm.trans hq
  have hsurj : Function.Surjective I := by
    change Function.Surjective I.toLinearMap
    apply LinearMap.range_eq_top.mp
    apply top_le_iff.mp
    rw [← b.span_eq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)
  obtain ⟨v', hv'⟩ := hb S
  change I v' = b S at hv'
  let _ := d
  let _ := dE
  let _ := T.coaction
  let f : Hom ℂ C _ T.V := ⟨b.coord S, by
    apply b.ext
    intro A
    change (b.coord S).rTensor C (dE.coact (b A)) = T.coact (b.coord S (b A))
    rw [zeroExterior_coact_basis, LinearMap.rTensor_tmul, centralSubsetSignModule_coact]
    by_cases h : A = S
    · subst A
      rfl
    · rw [show b.coord S (b A) = 0 from by simp [Module.Basis.coord_apply, h],
        TensorProduct.zero_tmul, TensorProduct.zero_tmul]⟩
  let F := f.comp (corestrictHom (zeroSignRestriction (n + 1)).toCoalgHom I)
  refine ⟨I, F, ⟨hI, hsurj⟩, fun hz ↦ ?_, fun _ ↦ rfl⟩
  have h := DFunLike.congr_fun hz v'
  change b.coord S (I v') = 0 at h
  rw [hv'] at h
  simp [Module.Basis.coord_apply] at h

/-- Every prescribed coordinate subset of the correct cardinality gives
a nonzero compact map to its sign line. -/
theorem zeroExterior_exists_inducingHom_ne_zero {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ))))
    (S : Set.powersetCard (Fin (n + 1)) k) :
    let _ := corestrictRationalComodule (zeroSignRestriction (n + 1)).toCoalgHom δ.action
    let _ := (centralSubsetSignModule S.val).coaction
    ∃ F : Hom ℂ (ZeroSignCoordinateAlgebra (n + 1))
      (Fin δ.dim → ℂ) (centralSubsetSignModule S.val).V, F ≠ 0 := by
  obtain ⟨_, F, _, hF, _⟩ := zeroExterior_exists_inducingHom_coordinate hk δ hδ S
  exact ⟨F, hF⟩

/-- A single exterior coordinate functional gives the evaluation of
the lowest type in the normalized principal series at every continuous
parameter for the prescribed sign line. -/
theorem zeroExterior_exists_principal_evaluation_coordinate {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ))))
    (S : Set.powersetCard (Fin (n + 1)) k) :
    let N := originalZeroFinePrincipalData (n + 1)
    let Z := centralSubsetSignModule S.val
    let _ := δ.action
    let _ := centralNativeCompactExterior (n + 1) k
    ∃ I : Hom ℂ (ℂ ⊗[ℝ] (compactSymplecticCoordinateAlgebra (n + 1) : Type))
          (Fin δ.dim → ℂ) (⋀[ℂ]^k (Fin (n + 1) → ℂ)),
      Function.Bijective I ∧ ∀ ν : Module.Dual ℂ (Fin (n + 1) → ℂ),
        let X := N.principal Z ν
        let _ := X.coaction
        ∃ f : Hom ℂ (ℂ ⊗[ℝ] (compactSymplecticCoordinateAlgebra (n + 1) : Type))
              (Fin δ.dim → ℂ) X.V,
          f ≠ 0 ∧ ∀ v,
            N.induction.parameterEvaluation (originalSymplecticCartanPair (n + 1)).preservesBracket
                (N.split.character ν) Z (f v) =
              ((Pi.basisFun ℂ (Fin (n + 1))).exteriorPower k).coord S (I v) := by
  intro N Z
  let _ := δ.action
  let _ := centralNativeCompactExterior (n + 1) k
  let _ := corestrictRationalComodule (zeroSignRestriction (n + 1)).toCoalgHom δ.action
  let _ := Z.coaction
  obtain ⟨I, F, hI, hF, heF⟩ := zeroExterior_exists_inducingHom_coordinate hk δ hδ S
  refine ⟨I, hI, ?_⟩
  intro ν X
  let _ := X.coaction
  obtain ⟨e, he⟩ := zeroPrincipal_exists_evaluationEquiv δ.action Z ν
  refine ⟨e.symm F, ?_, ?_⟩
  · intro hz
    exact hF (e.symm.injective (hz.trans (map_zero e.symm).symm))
  · intro v
    exact (he (e.symm F) v).symm.trans
      ((DFunLike.congr_fun (e.apply_symm_apply F) v).trans (heF v))

/-- In the absence of discrete planes, the prescribed lowest exterior type
has multiplicity at most one in the actual normalized ordinary induction,
for every continuous parameter. -/
theorem zeroExterior_principalHom_finrank_le_one {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ))))
    (S : Set.powersetCard (Fin (n + 1)) k) (ν : Module.Dual ℂ (Fin (n + 1) → ℂ)) :
    let X := (originalZeroFinePrincipalData (n + 1)).principal (centralSubsetSignModule S.val) ν
    let := δ.action
    let := X.coaction
    Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] (compactSymplecticCoordinateAlgebra (n + 1) : Type))
      (Fin δ.dim → ℂ) X.V) ≤ 1 := by
  intro X
  let _ := δ.action
  let _ := X.coaction
  obtain ⟨e, _⟩ := zeroPrincipal_exists_evaluationEquiv δ.action (centralSubsetSignModule S.val) ν
  exact e.finrank_eq.trans_le (zeroExterior_inducingHom_finrank_le_one hk δ hδ S)

/-- In the absence of discrete planes the prescribed lowest exterior type
has multiplicity one at every continuous parameter. -/
theorem zeroExterior_principalHom_finrank_eq_one {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ))))
    (S : Set.powersetCard (Fin (n + 1)) k) (ν : Module.Dual ℂ (Fin (n + 1) → ℂ)) :
    let X := (originalZeroFinePrincipalData (n + 1)).principal (centralSubsetSignModule S.val) ν
    let _ := δ.action
    let _ := X.coaction
    Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] (compactSymplecticCoordinateAlgebra (n + 1) : Type))
      (Fin δ.dim → ℂ) X.V) = 1 := by
  intro X
  let V := Fin δ.dim → ℂ
  let C := ZeroSignCoordinateAlgebra (n + 1)
  let T := centralSubsetSignModule S.val
  let _ := δ.action
  let _ := X.coaction
  let _ : TauCeti.Comodule ℂ C V := Corestrict (zeroSignRestriction (n + 1)).toCoalgHom
  let _ := T.coaction
  obtain ⟨e, _⟩ := zeroPrincipal_exists_evaluationEquiv δ.action T ν
  obtain ⟨f, hf⟩ := zeroExterior_exists_inducingHom_ne_zero hk δ hδ S
  let H := Hom ℂ C V T.V
  let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
  let forget : H →ₗ[ℂ] Module.Dual ℂ V :=
    { toFun := fun f ↦ f.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let _ : Module.Finite ℂ H := Module.Finite.of_injective forget Hom.toLinearMap_injective
  have hnonzero : ∃ m : H, m ≠ 0 := ⟨f, hf⟩
  have hpos : 0 < Module.finrank ℂ H :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := H)).mpr hnonzero
  have h₁ : 1 ≤ Module.finrank ℂ H := hpos
  exact le_antisymm (zeroExterior_principalHom_finrank_le_one hk δ hδ S ν)
    (h₁.trans_eq e.finrank_eq.symm)

end ClassicalFPP.SectionFour
