import ClassicalFPP.SectionFourTrivialWallCompactPoints

noncomputable section

open LieAlgebra Representation WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct MonoidAlgebra

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

variable {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (label : Fin n → J) (a : J)

local notation:max "G" j:arg => (Matrix.GeneralLinearGroup {i : Fin n // label i = j} ℂ)
local notation "H" => (∀ j : {j : J // j ≠ a}, G (j.val))

/-- An irreducible constituent of the compact matrix-block action is
the tensor of its active general linear factor and a representation of
the remaining factors. Restriction along the actual wall inclusion
uses the same two factor maps. -/
theorem matrixBlockAtom_activeTensor
    {V K : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group K]
    (ρ : Representation ℂ (matrixBlockPoints label) V)
    (D : Subrepresentation ρ) (hD : IsAtom D)
    (j : K →* matrixBlockPoints label) :
    ∃ (τ : FDRep ℂ (G a)) (σ : FDRep ℂ H),
      Representation.IsIrreducible τ.ρ ∧ Representation.IsIrreducible σ.ρ ∧
      Nonempty (Representation.Equiv
        (Representation.tprod
          (τ.ρ.comp ((MonoidHom.fst (G a) H).comp ((matrixBlockPoints_activeEquiv label a).toMonoidHom.comp j)))
          (σ.ρ.comp ((MonoidHom.snd (G a) H).comp ((matrixBlockPoints_activeEquiv label a).toMonoidHom.comp j))))
        (D.toRepresentation.comp j)) := by
  let e := matrixBlockPoints_activeEquiv label a
  let hρ : Representation ℂ (G a × H) D.toSubmodule :=
    D.toRepresentation.comp e.symm.toMonoidHom
  letI : Representation.IsIrreducible D.toRepresentation :=
    (SectionFive.subrepresentation_irreducible_iff_isAtom ρ D).2 hD
  letI : Representation.IsIrreducible hρ :=
    (irreducible_comp_surjective_iff e.symm.toMonoidHom e.symm.surjective D.toRepresentation).2 inferInstance
  let W := Fin (Module.finrank ℂ D.toSubmodule) → ℂ
  let L : D.toSubmodule ≃ₗ[ℂ] W := (Module.finBasis ℂ D.toSubmodule).equivFun
  let ρW : Representation ℂ (G a × H) W := ((L.conjAlgEquiv ℂ).toAlgHom.toMonoidHom).comp hρ
  let E : Representation.Equiv ρW hρ :=
    Representation.Equiv.mk L.symm (fun k ↦ LinearMap.ext fun v ↦ by
      change L.symm (L (hρ k (L.symm v))) = hρ k (L.symm v)
      exact L.symm_apply_apply _)
  letI : Representation.IsIrreducible (FDRep.of ρW).ρ := by
    simpa only [FDRep.of_ρ'] using irreducible_of_representationEquiv E
  obtain ⟨τ,σ,hτ,hσ,⟨F₀⟩⟩ := exists_irreducible_externalTensorProduct_factors (FDRep.of ρW)
  let F := F₀.trans E
  refine ⟨τ,σ,hτ,hσ,⟨Representation.Equiv.mk F.toLinearEquiv ?_⟩⟩
  intro k
  have h := F.toIntertwiningMap.isIntertwining' (e (j k))
  change F.toLinearEquiv.toLinearMap.comp
      (Representation.tprod (τ.ρ.comp (MonoidHom.fst (G a) H))
        (σ.ρ.comp (MonoidHom.snd (G a) H)) (e (j k))) =
    (D.toRepresentation (e.symm (e (j k)))).comp F.toLinearEquiv.toLinearMap at h
  rw [e.symm_apply_apply] at h
  exact h

/-- The active factor of an original compact constituent is rational
for the native general linear block. Its coaction is recovered from a
nonzero vector of the other factor and the actual block restriction. -/
theorem matrixBlockAtom_rationalActiveTensor
    {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) V)
    (D : Subrepresentation (matrixBlockPointRepresentation label c)) (hD : IsAtom D)
    (g₀ : {i : Fin n // label i = a} ≃ Fin m) :
    let q := (lemma47NativePointOfMatrixHom m).comp
      (Units.map (Matrix.reindexAlgEquiv ℂ ℂ g₀).toMonoidHom)
    let e := (matrixBlockPoints_activeEquiv label a).toMonoidHom
    ∃ (δ : CompactType (compactSymplecticCoordinateAlgebra m)) (σ : FDRep ℂ H),
      Representation.IsIrreducible σ.ρ ∧
      Nonempty (Representation.Equiv
        (Representation.tprod
          (((pointRepresentation δ.action).comp q).comp ((MonoidHom.fst (G a) H).comp e))
          (σ.ρ.comp ((MonoidHom.snd (G a) H).comp e))) D.toRepresentation) := by
  classical
  intro q e
  let ρ := matrixBlockPointRepresentation label c
  obtain ⟨τ,σ,hτ,hσ,⟨F⟩⟩ :=
    matrixBlockAtom_activeTensor label a ρ D hD (MonoidHom.id _)
  letI := hτ
  letI := hσ
  letI : Nontrivial σ :=
    letI : Nontrivial (Representation.asModule σ.ρ) := IsSimpleModule.nontrivial ℂ[H] _
    (Representation.asModuleEquiv σ.ρ).symm.toEquiv.nontrivial
  obtain ⟨w,hw⟩ := exists_ne (0 : σ)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  let fT : (τ ⊗[ℂ] σ) →ₗ[ℂ] V := D.toSubmodule.subtype.comp F.toLinearEquiv.toLinearMap
  let f : τ →ₗ[ℂ] V := fT.comp ((TensorProduct.mk ℂ τ σ).flip w)
  let d := corestrictRationalComodule (lemma47NativeBlockCoordinate (blockAxesOfEquiv label a g₀)).toCoalgHom c
  have hf : Function.Injective f := by
    intro x z he
    have ht : x ⊗ₜ[ℂ] w = z ⊗ₜ[ℂ] w :=
      F.toLinearEquiv.injective (Subtype.val_injective he)
    simpa only [LinearMap.tensorComponent_tmul, hφ, one_smul] using
      congrArg (LinearMap.tensorComponent φ) ht
  have hF (u : G a) (v : τ) :
      f (τ.ρ u v) = ρ (Pi.mulSingle a u) (f v) := by
    have h :=
      LinearMap.congr_fun (F.toIntertwiningMap.isIntertwining' (Pi.mulSingle a u)) (v ⊗ₜ[ℂ] w)
    have he : e (Pi.mulSingle a u) = (u,1) := by
      apply Prod.ext
      · exact Pi.mulSingle_eq_same (M := fun i : J ↦ G i) a u
      · funext j
        exact Pi.mulSingle_eq_of_ne (M := fun i : J ↦ G i) j.property u
    have hh := congrArg Subtype.val h
    change fT (τ.ρ (e (Pi.mulSingle a u)).1 v ⊗ₜ[ℂ] σ.ρ (e (Pi.mulSingle a u)).2 w) =
      ρ (Pi.mulSingle a u) (fT (v ⊗ₜ[ℂ] w)) at hh
    rw [he, map_one, Module.End.one_apply] at hh
    exact hh
  let f₀ : Representation.IntertwiningMap τ.ρ ((pointRepresentation d).comp q) :=
    ⟨f, fun u ↦ LinearMap.ext fun v ↦ by
      change f (τ.ρ u v) = atPoint (q u).ofConv d (f v)
      rw [pairCoordinate_corestrict_atPoint]
      exact (hF u v).trans (matrixBlockPointRepresentation_single_inAxes label c a g₀ u (f v))⟩
  have hq : Function.Surjective q := by
    intro p
    let E := Matrix.reindexAlgEquiv ℂ ℂ g₀
    let x := (originalNativeSymplecticMatrixCoordinates m).points p
    refine ⟨Units.map E.symm.toMonoidHom x, lemma47NativePoint_injective m ?_⟩
    change (originalNativeSymplecticMatrixCoordinates m).points
      (lemma47NativePointOfMatrix m (Units.map E.toMonoidHom (Units.map E.symm.toMonoidHom x))) = x
    rw [lemma47NativePointOfMatrix_apply]
    exact Units.ext (E.apply_symm_apply x.val)
  have hsep : SeparatingPointFamily (fun p : G a ↦ (q p).ofConv) := by
    intro x z h
    apply compactCoordinateAlgebraicPointsSeparate m x z
    intro p
    obtain ⟨u,hu⟩ := hq (toConv p)
    simpa only [hu] using h u
  obtain ⟨δ,⟨E⟩⟩ := exists_compactType_of_injective q hsep d τ.ρ f₀ hf
  let E₀ : Representation.Equiv
      (Representation.tprod
        (((pointRepresentation δ.action).comp q).comp ((MonoidHom.fst (G a) H).comp e))
        (σ.ρ.comp ((MonoidHom.snd (G a) H).comp e)))
      (Representation.tprod (τ.ρ.comp ((MonoidHom.fst (G a) H).comp e))
        (σ.ρ.comp ((MonoidHom.snd (G a) H).comp e))) :=
    Representation.Equiv.mk (TensorProduct.congr E.toLinearEquiv (LinearEquiv.refl ℂ σ))
      (fun g ↦ by
        apply TensorProduct.ext'
        intro u z
        exact congrArg (fun x ↦ x ⊗ₜ[ℂ] σ.ρ (e g).2 z)
          (LinearMap.congr_fun (E.toIntertwiningMap.isIntertwining' (e g).1) u))
  refine ⟨δ,σ,hσ,⟨E₀.trans ?_⟩⟩
  simpa only [MonoidHom.comp_id] using F

set_option maxRecDepth 2200 in
/-- The external tensor equivalence transports the active Lie action
to the corresponding matrix block in the original compact type. -/
theorem matrixBlock_activeTensor_action
    {m : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) V)
    (D : Subrepresentation (matrixBlockPointRepresentation label c))
    (σ : Representation ℂ H W) (g₀ : {i : Fin n // label i = a} ≃ Fin m) :
    let q := (lemma47NativePointOfMatrixHom m).comp
      (Units.map (Matrix.reindexAlgEquiv ℂ ℂ g₀).toMonoidHom)
    let e := (matrixBlockPoints_activeEquiv label a).toMonoidHom
    ∀ (δ : CompactType (compactSymplecticCoordinateAlgebra m))
      (F : Representation.Equiv
        (Representation.tprod
          (((pointRepresentation δ.action).comp q).comp ((MonoidHom.fst (G a) H).comp e))
          (σ.comp ((MonoidHom.snd (G a) H).comp e))) D.toRepresentation)
      (X : Matrix (Fin m) (Fin m) ℂ) (z : (Fin δ.dim → ℂ) ⊗[ℂ] W),
      originalCompactMatrixAction n c
        (Matrix.reindex (blockAxesOfEquiv label a g₀) (blockAxesOfEquiv label a g₀)
          (Matrix.fromBlocks X 0 0 (0 : Matrix {i : Fin n // label i ≠ a}
            {i : Fin n // label i ≠ a} ℂ))) (F z).val =
        (F (TensorProduct.map (originalCompactMatrixAction m δ.action X) LinearMap.id z)).val := by
  intro q e δ F X z
  let f : ((Fin δ.dim → ℂ) ⊗[ℂ] W) →ₗ[ℂ] V :=
    D.toSubmodule.subtype.comp F.toLinearEquiv.toLinearMap
  let b := blockAxesOfEquiv label a g₀
  let c' := corestrictRationalComodule (lemma47NativeBlockCoordinate b).toCoalgHom c
  have hq (p : WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)) :
      ∃ x, q x = p := by
    let E := Matrix.reindexAlgEquiv ℂ ℂ g₀
    let x := (originalNativeSymplecticMatrixCoordinates m).points p
    refine ⟨Units.map E.symm.toMonoidHom x, lemma47NativePoint_injective m ?_⟩
    change (originalNativeSymplecticMatrixCoordinates m).points
      (lemma47NativePointOfMatrix m (Units.map E.toMonoidHom (Units.map E.symm.toMonoidHom x))) = x
    rw [lemma47NativePointOfMatrix_apply]
    exact Units.ext (E.apply_symm_apply x.val)
  have hF (u : Fin δ.dim → ℂ) (w : W) :
      originalCompactMatrixAction n c
        (Matrix.reindex b b
          (Matrix.fromBlocks X 0 0 (0 : Matrix {i : Fin n // label i ≠ a}
            {i : Fin n // label i ≠ a} ℂ))) (f (u ⊗ₜ[ℂ] w)) =
        f (originalCompactMatrixAction m δ.action X u ⊗ₜ[ℂ] w) := by
    let L : (Fin δ.dim → ℂ) →ₗ[ℂ] V := f.comp ((TensorProduct.mk ℂ _ W).flip w)
    have hL : (L.rTensor _).comp δ.action.coact = c'.coact.comp L := by
      apply colinear_of_algebraicPoints (compactCoordinateAlgebraicPointsSeparate m)
      intro p v
      obtain ⟨x,hx⟩ := hq (toConv p)
      have he : e (Pi.mulSingle a x) = (x,1) := by
        apply Prod.ext
        · exact Pi.mulSingle_eq_same (M := fun i : J ↦ G i) a x
        · funext j
          exact Pi.mulSingle_eq_of_ne (M := fun i : J ↦ G i) j.property x
      have h := congrArg Subtype.val
        (LinearMap.congr_fun (F.toIntertwiningMap.isIntertwining' (Pi.mulSingle a x)) (v ⊗ₜ[ℂ] w))
      change f ((((pointRepresentation δ.action).comp q) (e (Pi.mulSingle a x)).1 v) ⊗ₜ[ℂ]
        σ (e (Pi.mulSingle a x)).2 w) =
          matrixBlockPointRepresentation label c (Pi.mulSingle a x) (f (v ⊗ₜ[ℂ] w)) at h
      have hδ : ((pointRepresentation δ.action).comp q) x v =
          atPoint (q x).ofConv δ.action v := rfl
      have hLval (u : Fin δ.dim → ℂ) : L u = f (u ⊗ₜ[ℂ] w) := rfl
      rw [he, map_one, Module.End.one_apply, hδ,
        ← hLval (atPoint (q x).ofConv δ.action v), ← hLval v] at h
      have hPoint := matrixBlockPointRepresentation_single_inAxes label c a g₀ x (L v)
      have hqEval : (q x).ofConv = p := congrArg WithConv.ofConv hx
      rw [hqEval] at h
      have h' := h.trans hPoint
      change lemma47NativePointOfMatrix m
        (Units.map (Matrix.reindexAlgEquiv ℂ ℂ g₀).toMonoidHom x) = toConv p at hx
      have hx' := congrArg WithConv.ofConv hx
      rw [hx'] at h'
      exact h'.trans (pairCoordinate_corestrict_atPoint
        (lemma47NativeBlockCoordinate b) c p (L v)).symm
    rw [← lemma47NativeBlockCoordinate_action b c]
    letI := δ.action
    letI := c'
    let compactMap : TauCeti.Comodule.Hom ℂ _ (Fin δ.dim → ℂ) V := ⟨L,hL⟩
    exact differential_natural
      (originalCompactTangentEquiv m ((originalNativeCompactLieEquiv m).symm X)) compactMap u
  change originalCompactMatrixAction n c
    (Matrix.reindex b b
      (Matrix.fromBlocks X 0 0 (0 : Matrix {i : Fin n // label i ≠ a}
        {i : Fin n // label i ≠ a} ℂ))) (f z) =
    f (TensorProduct.map (originalCompactMatrixAction m δ.action X) LinearMap.id z)
  induction z using TensorProduct.induction_on with
  | zero => simp [f]
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul u w =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    exact hF u w

/-- Any simultaneous system of highest-weight equations for the
active matrices descends from a nonzero constituent vector to the
active rational tensor factor. -/
theorem matrixBlock_activeTensor_has_commonEigenvector
    {m : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) V)
    (D : Subrepresentation (matrixBlockPointRepresentation label c))
    (σ : Representation ℂ H W) (g₀ : {i : Fin n // label i = a} ≃ Fin m) :
    let q := (lemma47NativePointOfMatrixHom m).comp
      (Units.map (Matrix.reindexAlgEquiv ℂ ℂ g₀).toMonoidHom)
    let e := (matrixBlockPoints_activeEquiv label a).toMonoidHom
    ∀ (δ : CompactType (compactSymplecticCoordinateAlgebra m))
      (F : Representation.Equiv
        (Representation.tprod
          (((pointRepresentation δ.action).comp q).comp ((MonoidHom.fst (G a) H).comp e))
          (σ.comp ((MonoidHom.snd (G a) H).comp e))) D.toRepresentation)
      {L : Type} (X : L → Matrix (Fin m) (Fin m) ℂ) (χ : L → ℂ)
      (v : D.toSubmodule), (v : V) ≠ 0 →
      (∀ l, originalCompactMatrixAction n c
        (Matrix.reindex (blockAxesOfEquiv label a g₀) (blockAxesOfEquiv label a g₀)
          (Matrix.fromBlocks (X l) 0 0 (0 : Matrix {i : Fin n // label i ≠ a}
            {i : Fin n // label i ≠ a} ℂ))) v = χ l • (v : V)) →
      ∃ u : Fin δ.dim → ℂ, u ≠ 0 ∧
        ∀ l, originalCompactMatrixAction m δ.action (X l) u = χ l • u := by
  intro q e δ F L X χ v hv h
  let z := F.toLinearEquiv.symm v
  have hz : z ≠ 0 := by
    intro he
    apply hv
    have ht := congrArg F.toLinearEquiv he
    rw [F.toLinearEquiv.apply_symm_apply, map_zero] at ht
    exact congrArg Subtype.val ht
  letI : Nontrivial W := by
    by_contra hW
    letI : Subsingleton W := not_nontrivial_iff_subsingleton.mp hW
    exact hz (Subsingleton.elim _ _)
  apply (exists_commonEigenvector_tensor_id_iff (V := W)
    (fun l ↦ originalCompactMatrixAction m δ.action (X l)) χ).mp
  refine ⟨z,hz,fun l ↦ F.toLinearEquiv.injective (Subtype.ext ?_)⟩
  have hX := matrixBlock_activeTensor_action label a c D σ g₀ δ F (X l) z
  rw [show F z = v from F.toLinearEquiv.apply_symm_apply v] at hX
  rw [map_smul]
  change (F (TensorProduct.map (originalCompactMatrixAction m δ.action (X l)) LinearMap.id z)).val =
    χ l • (F z).val
  rw [hX.symm, show F z = v from F.toLinearEquiv.apply_symm_apply v]
  exact h l

/-- Two completions of the same ordered active axes insert the same
matrix with zero complementary rows and columns. -/
theorem matrixBlock_activeTensor_frame_eq {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (E : Fin m ≃ {i : Fin n // label i = a}) (f : Fin m ⊕ I ≃ Fin n)
    (h : ∀ i, (E i).val = f (.inl i)) (X : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.reindex (blockAxesOfEquiv label a E.symm) (blockAxesOfEquiv label a E.symm)
      (Matrix.fromBlocks X 0 0 (0 : Matrix {i : Fin n // label i ≠ a}
        {i : Fin n // label i ≠ a} ℂ)) = exchangeBlockMatrix f X := by
  let b := blockAxesOfEquiv label a E.symm
  have hb (i : Fin m) : b (.inl i) = f (.inl i) := by
    simpa [b,blockAxesOfEquiv] using h i
  have hrest (i : {i : Fin n // label i ≠ a}) : ∃ j, f (.inr j) = b (.inr i) := by
    obtain ⟨j,hj⟩ := f.surjective (b (.inr i))
    rcases j with j | j
    · exact (i.property (by rw [← hb j] at hj
                            have he := congrArg label hj
                            simpa [b,blockAxesOfEquiv,(E j).property] using he.symm)).elim
    · exact ⟨j,hj⟩
  ext i j
  obtain ⟨i,rfl⟩ := b.surjective i
  obtain ⟨j,rfl⟩ := b.surjective j
  change (Matrix.fromBlocks X 0 0 (0 : Matrix {i : Fin n // label i ≠ a}
    {i : Fin n // label i ≠ a} ℂ)) (b.symm (b i)) (b.symm (b j)) =
      (Matrix.fromBlocks X 0 0 (0 : Matrix I I ℂ)) (f.symm (b i)) (f.symm (b j))
  simp only [Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · simp [hb i, hb j]
  · obtain ⟨j, hj⟩ := hrest j
    simp [hb i, ← hj]
  · obtain ⟨i, hi⟩ := hrest i
    simp [← hi, hb j]
  · obtain ⟨i, hi⟩ := hrest i
    obtain ⟨j, hj⟩ := hrest j
    simp [← hi, ← hj]

end ClassicalFPP.SectionFour
