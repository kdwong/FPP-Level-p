import SharedGK.Modules.Basic
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.Embedding.AreComplementary
import Mathlib.Algebra.Homology.SingleHomology

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ClassicalFPP

local notation "s" => ComplexShape.up ℕ

/-- The initial interval of cochain degrees, with the inherited differentials. -/
def initialCochainShape (n : ℕ) : ComplexShape {p : ℕ // p ≤ n} where
  Rel p q := (s).Rel p.val q.val
  next_eq hp hq := Subtype.ext ((s).next_eq hp hq)
  prev_eq hp hq := Subtype.ext ((s).prev_eq hp hq)

/-- The inclusion of the initial interval of natural cochain degrees. -/
def initialCochainEmbedding (n : ℕ) : (initialCochainShape n).Embedding s :=
  ComplexShape.Embedding.mk' _ _ Subtype.val Subtype.val_injective (fun _ _ ↦ Iff.rfl)

instance (n : ℕ) : (initialCochainEmbedding n).IsTruncLE where
  rel' _ _ h := h
  mem_prev {i j} h := by
    change i + 1 = j.val at h
    exact ⟨⟨i, (Nat.le_of_lt (h ▸ Nat.lt_succ_self i)).trans j.property⟩, rfl⟩

/-- The inclusion of the final interval of natural cochain degrees. -/
def finalCochainEmbedding (n : ℕ) : (s).Embedding s :=
  ComplexShape.Embedding.mk' _ _ (fun p ↦ n + p) (fun _ _ h ↦ Nat.add_left_cancel h)
    (fun p q ↦ by change p + 1 = q ↔ n + p + 1 = n + q; omega)

instance (n : ℕ) : (finalCochainEmbedding n).IsTruncGE where
  rel' i j h := by
    change i + 1 = j
    change n + i + 1 = n + j at h
    omega
  mem_next {j k} h := by
    change n + j + 1 = k at h
    exact ⟨j + 1, by change n + (j + 1) = k; omega⟩

/-- The two intervals on either side of a cut in natural cochain degrees
are complementary as embeddings of complex shapes. -/
def complementaryCochainCut (n : ℕ) :
    (initialCochainEmbedding n).AreComplementary (finalCochainEmbedding (n + 1)) where
  disjoint p q := by
    have hp := p.property
    change p.val ≠ n + 1 + q
    omega
  union p := by
    by_cases hp : p ≤ n
    · exact Or.inl ⟨⟨p, hp⟩, rfl⟩
    · exact Or.inr ⟨p - (n + 1), by change n + 1 + (p - (n + 1)) = p; omega⟩

section Truncations

variable {A : Type*} [Category A] [Abelian A] (Y : CochainComplex A ℕ)

/-- The good upper truncation of a resolving complex. -/
abbrev resolvingUpperTruncation (n : ℕ) := Y.truncLE (initialCochainEmbedding n)

/-- Its canonical inclusion in the original complex. -/
abbrev resolvingUpperTruncationInclusion (n : ℕ) := Y.ιTruncLE (initialCochainEmbedding n)

/-- The cutoff has the original cycles in the boundary degree. -/
def resolvingUpperTruncationCycles (n : ℕ) :
    (resolvingUpperTruncation Y n).X n ≅ Y.cycles n := by
  apply Y.truncLEXIsoCycles (initialCochainEmbedding n) (i := ⟨n, le_rfl⟩) rfl
  exact (initialCochainEmbedding n).boundaryLE (k' := n + 1) rfl
    (fun i h ↦ by
      have hi := i.property
      change i.val = n + 1 at h
      omega)

/-- The exact sequence from removing all resolving degrees below the
last degree of the upper truncation. -/
abbrev resolvingUpperCut (n : ℕ) :=
  (resolvingUpperTruncation Y (n + 1)).shortComplexTruncLE (initialCochainEmbedding n)

theorem resolvingUpperCut_shortExact (n : ℕ) : (resolvingUpperCut Y n).ShortExact :=
  (resolvingUpperTruncation Y (n + 1)).shortComplexTruncLE_shortExact (initialCochainEmbedding n)

/-- The quotient at the cut is quasi-isomorphic to the corresponding
good lower truncation. The latter is concentrated in the single last degree. -/
abbrev resolvingUpperCut_quotientComparison (n : ℕ) :=
  (resolvingUpperTruncation Y (n + 1)).shortComplexTruncLEX₃ToTruncGE (complementaryCochainCut n)

instance (n : ℕ) : QuasiIso (resolvingUpperCut_quotientComparison Y n) := inferInstance

instance (n : ℕ) : Epi (resolvingUpperCut_quotientComparison Y n) := by
  let U := resolvingUpperTruncation Y (n + 1)
  let f := (resolvingUpperCut Y n).g
  let g := resolvingUpperCut_quotientComparison Y n
  have hπ : Epi (U.πTruncGE (finalCochainEmbedding (n + 1))) := inferInstance
  have hfg : f ≫ g = U.πTruncGE (finalCochainEmbedding (n + 1)) :=
    U.g_shortComplexTruncLEX₃ToTruncGE (complementaryCochainCut n)
  haveI : Epi (f ≫ g) := hfg.symm ▸ hπ
  exact epi_of_epi f g

/-- The two good truncations at the same degree leave only that degree. -/
theorem resolvingUpperCut_lowerTruncation_isZero (n p : ℕ) (hp : p ≠ n + 1) :
    IsZero (((resolvingUpperTruncation Y (n + 1)).truncGE (finalCochainEmbedding (n + 1))).X p) := by
  let G := (resolvingUpperTruncation Y (n + 1)).truncGE (finalCochainEmbedding (n + 1))
  change IsZero (G.X p)
  by_cases h : p < n + 1
  · apply G.isZero_X_of_isStrictlySupported (finalCochainEmbedding (n + 1))
    intro j he
    change n + 1 + j = p at he
    omega
  · apply G.isZero_X_of_isStrictlySupported (initialCochainEmbedding (n + 1))
    intro j he
    have hj := j.property
    change j.val = p at he
    omega

/-- The retained term of the doubly truncated resolving complex is the
cohomology of the original complex in that degree. -/
def resolvingUpperCut_lowerTruncation_top (n : ℕ) :
    ((resolvingUpperTruncation Y (n + 1)).truncGE (finalCochainEmbedding (n + 1))).X (n + 1) ≅
      Y.homology (n + 1) := by
  let p := n + 1
  let E₁ := initialCochainEmbedding p
  let E₂ := finalCochainEmbedding p
  let U := resolvingUpperTruncation Y p
  let V := U.truncGE E₂
  have hi : (V.sc p).f = 0 := by
    change V.d ((s).prev p) p = 0
    rw [show (s).prev p = n from (s).prev_eq' (show (s).Rel n p from rfl)]
    exact (resolvingUpperCut_lowerTruncation_isZero Y n n (by omega)).eq_of_src _ _
  have hp : (V.sc p).g = 0 := by
    change V.d p ((s).next p) = 0
    rw [show (s).next p = p + 1 from (s).next_eq' (show (s).Rel p (p + 1) from rfl)]
    exact (resolvingUpperCut_lowerTruncation_isZero Y n (p + 1) (by omega)).eq_of_tgt _ _
  let H := ShortComplex.LeftHomologyData.ofZeros (V.sc p) hi hp
  letI : QuasiIsoAt (U.πTruncGE E₂) p :=
    U.quasiIsoAt_πTruncGE E₂ (j := 0) (Nat.add_zero p)
  letI : QuasiIsoAt (Y.ιTruncLE E₁) p :=
    Y.quasiIsoAt_ιTruncLE E₁ (j := ⟨p, le_rfl⟩) rfl
  exact H.homologyIso.symm ≪≫ (asIso (homologyMap (U.πTruncGE E₂) p)).symm ≪≫
    asIso (homologyMap (Y.ιTruncLE E₁) p)

/-- The good upper truncation surjects onto its highest cohomology module
placed in the highest degree. -/
theorem exists_resolvingUpperTruncation_to_single (k : ℕ) :
    ∃ q : resolvingUpperTruncation Y (k + 1) ⟶
      (single A (s) (k + 1)).obj (Y.homology (k + 1)),
      Epi q ∧ IsIso (homologyMap q (k + 1)) := by
  let n := k + 1
  let U := resolvingUpperTruncation Y n
  let V := U.truncGE (finalCochainEmbedding n)
  let e := resolvingUpperCut_lowerTruncation_top Y k
  let S := (single A (s) n).obj (Y.homology n)
  let j : S ⟶ V := mkHomFromSingle e.inv (by
    intro q hq
    exact (resolvingUpperCut_lowerTruncation_isZero Y k q (by
      change n + 1 = q at hq
      omega)).eq_of_tgt _ _)
  letI (p : ℕ) : IsIso (j.f p) := by
    by_cases hp : p = n
    · subst p
      change IsIso ((mkHomFromSingle e.inv _).f n)
      rw [mkHomFromSingle_f]
      infer_instance
    · exact (isZero_single_obj_X (s) n (Y.homology n) p hp).isIso
        (resolvingUpperCut_lowerTruncation_isZero Y k p hp) _
  letI : IsIso j := HomologicalComplex.Hom.isIso_of_components j
  let q := U.πTruncGE (finalCochainEmbedding n) ≫ inv j
  letI : QuasiIsoAt (U.πTruncGE (finalCochainEmbedding n)) n :=
    U.quasiIsoAt_πTruncGE (finalCochainEmbedding n) (j := 0) (Nat.add_zero n)
  refine ⟨q, inferInstance, ?_⟩
  dsimp [q]
  rw [homologyMap_comp]
  infer_instance

/-- Restricting the last cohomology module to a subobject leaves the
kernel of the projection to the last degree unchanged. -/
theorem exists_resolvingUpperTruncation_restriction (k : ℕ) {M : A}
    (i : M ⟶ Y.homology (k + 1)) [Mono i] :
    ∃ (S : ShortComplex (CochainComplex A ℕ)) (j : S.X₂ ⟶ Y),
      S.ShortExact ∧ S.X₃ = (single A (s) (k + 1)).obj M ∧
      S.X₁.IsStrictlySupported (initialCochainEmbedding (k + 1)) ∧
      (∀ p < k + 1, Nonempty (S.X₁.homology p ≅ Y.homology p)) ∧
      IsZero (S.X₁.homology (k + 1)) ∧
      Epi (homologyMap S.g (k + 1)) ∧ Mono (homologyMap j (k + 1)) := by
  let n := k + 1
  let U := resolvingUpperTruncation Y n
  let u := resolvingUpperTruncationInclusion Y n
  let B := (single A (s) n).obj (Y.homology n)
  obtain ⟨q, hqE, hqH⟩ := exists_resolvingUpperTruncation_to_single Y k
  letI := hqE
  letI := hqH
  let F := kernel q
  let a := kernel.ι q
  let H := ShortComplex.kernelSequence q
  have hH : H.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact q)
    (by change Mono (kernel.ι q); infer_instance) (by change Epi q; exact hqE)
  have hBzero (p : ℕ) (hp : p ≠ n) : IsZero (B.homology p) :=
    (exactAt_single_obj (s) n (Y.homology n) p hp).isZero_homology
  have hmono (p : ℕ) (hp : p ≤ n) : Mono (homologyMap a p) := by
    cases p with
    | zero =>
        exact mono_homologyMap_of_mono_of_not_rel a 0 (by
          intro m hm
          change m + 1 = 0 at hm
          omega)
    | succ p =>
        exact (hH.homology_exact₁ p (p + 1) rfl).mono_g
          ((hBzero p (by omega)).eq_of_src _ _)
  have hlow (p : ℕ) (hp : p < n) : Nonempty (F.homology p ≅ Y.homology p) := by
    letI := hmono p (Nat.le_of_lt hp)
    letI : Epi (homologyMap a p) :=
      (hH.homology_exact₂ p).epi_f ((hBzero p (by omega)).eq_of_tgt _ _)
    letI : IsIso (homologyMap a p) := isIso_of_mono_of_epi _
    letI : QuasiIsoAt u p := Y.quasiIsoAt_ιTruncLE (initialCochainEmbedding n)
      (j := ⟨p, Nat.le_of_lt hp⟩) rfl
    exact ⟨asIso (homologyMap a p) ≪≫ asIso (homologyMap u p)⟩
  have hFtop : IsZero (F.homology n) := by
    letI := hmono n le_rfl
    have hz := ((hH.homology_exact₂ n).mono_g_iff.mp (inferInstance : Mono (homologyMap q n)))
    exact IsZero.of_mono_eq_zero (homologyMap a n) hz
  letI : F.IsStrictlySupported (initialCochainEmbedding n) := ⟨fun p hp ↦ by
    have hU := U.isZero_X_of_isStrictlySupported (initialCochainEmbedding n) p hp
    letI : Mono (a.f p) := inferInstance
    exact IsZero.of_mono (a.f p) hU⟩
  have hFnext : IsZero (F.homology (n + 1)) := by
    apply ShortComplex.isZero_homology_of_isZero_X₂
    apply F.isZero_X_of_isStrictlySupported (initialCochainEmbedding n)
    intro p hp
    have h := p.property
    change p.val = n + 1 at hp
    omega
  let B' := (single A (s) n).obj M
  let v := (single A (s) n).map i
  letI (p : ℕ) : Mono (v.f p) := by
    by_cases hp : p = n
    · subst p
      rw [single_map_f_self]
      infer_instance
    · exact (isZero_single_obj_X (s) n M p hp).mono _
  letI : Mono v := HomologicalComplex.mono_of_mono_f _ (fun _ ↦ inferInstance)
  let W := pullback q v
  let b : F ⟶ W := pullback.lift a 0 (by simp [a])
  let p : W ⟶ B' := pullback.snd q v
  let g : W ⟶ U := pullback.fst q v
  have hb₀ : b ≫ p = 0 := pullback.lift_snd _ _ _
  have hb₁ : b ≫ g = a := pullback.lift_fst _ _ _
  let S := ShortComplex.mk b p hb₀
  letI : Mono b := mono_of_mono_fac hb₁
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel
      (KernelFork.IsLimit.ofι' b S.zero ?_)) (by change Mono b; infer_instance)
      (by change Epi p; infer_instance)
    intro E x hx
    have hxq : (x ≫ g) ≫ q = 0 := by
      rw [Category.assoc, show g ≫ q = p ≫ v from pullback.condition, ← Category.assoc,
        hx, zero_comp]
    refine ⟨kernel.lift q (x ≫ g) hxq, ?_⟩
    apply pullback.hom_ext
    · change (kernel.lift q (x ≫ g) hxq ≫ b) ≫ g = x ≫ g
      rw [Category.assoc, hb₁, kernel.lift_ι]
    · change (kernel.lift q (x ≫ g) hxq ≫ b) ≫ p = x ≫ p
      rw [Category.assoc, hb₀, comp_zero]
      exact hx.symm
  letI : Epi (homologyMap p n) :=
    (hS.homology_exact₃ n (n + 1) rfl).epi_f (hFnext.eq_of_tgt _ _)
  letI : Mono (homologyMap p n) := (hS.homology_exact₂ n).mono_g (hFtop.eq_of_src _ _)
  letI : Mono (homologyMap v n) := by
    let ev := singleObjHomologySelfIso (s) n (Y.homology n)
    let em := singleObjHomologySelfIso (s) n M
    have he : homologyMap v n ≫ ev.hom = em.hom ≫ i :=
      singleObjHomologySelfIso_hom_naturality (s) n i
    exact mono_of_mono_fac he
  letI : Mono (homologyMap g n) := by
    have he : homologyMap g n ≫ homologyMap q n = homologyMap p n ≫ homologyMap v n := by
      rw [← homologyMap_comp, show g ≫ q = p ≫ v from pullback.condition, homologyMap_comp]
    exact mono_of_mono_fac he
  letI : QuasiIsoAt u n := Y.quasiIsoAt_ιTruncLE (initialCochainEmbedding n)
    (j := ⟨n, le_rfl⟩) rfl
  have hj : Mono (homologyMap (g ≫ u) n) := by rw [homologyMap_comp]; infer_instance
  exact ⟨S, g ≫ u, hS, rfl, inferInstance, hlow, hFtop, inferInstance, hj⟩

end Truncations

end ClassicalFPP
