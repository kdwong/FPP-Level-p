import ClassicalFPP.ExteriorGradingSpectrum
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.Analysis.Complex.Polynomial.Basic
import ClassicalFPP.ComplementaryPairQuotient

noncomputable section

open Module Module.End
open scoped BigOperators

namespace ClassicalFPP.LieCochain

universe u

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- The sum of any family of eigenspaces admits a basis with eigenvalues
in that family. -/
theorem exists_eigenbasis_of_spectral_part (A : Module.End ℂ V)
    (S : Set ℂ) (M : Submodule ℂ V) (hM : M = ⨆ z ∈ S, A.eigenspace z) :
    ∃ (I : Type u) (b : Basis I ℂ M) (d : I → ℂ),
      ∀ i, d i ∈ S ∧ A (b i : V) = d i • (b i : V) := by
  classical
  let T : Set M := {v | ∃ z ∈ S, (v : V) ∈ A.eigenspace z}
  have hT : ⊤ ≤ Submodule.span ℂ T := by
    apply (Submodule.map_le_map_iff_of_injective M.subtype_injective _ _).mp
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
    refine hM.le.trans (iSup₂_le ?_)
    refine fun z hz v hv ↦ Submodule.subset_span ?_
    have hvM : v ∈ M := hM.symm ▸ Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz hv)
    exact ⟨⟨v, hvM⟩, ⟨z, hz, hv⟩, rfl⟩
  let I := ↥((linearIndepOn_empty ℂ (id : M → M)).extend (Set.empty_subset T))
  let b : Basis I ℂ M := Basis.ofSpan hT
  have hb (i : I) : ∃ z ∈ S, (b i : V) ∈ A.eigenspace z :=
    Basis.ofSpan_subset hT (Set.mem_range_self i)
  choose d hd using hb
  exact ⟨I, b, d, fun i ↦ ⟨(hd i).1, mem_eigenspace_iff.mp (hd i).2⟩⟩

/-- The part of an eigenbasis with eigenvalues in a specified set
spans the corresponding spectral subspace. -/
theorem span_subtype_eq_spectralPart
    {I : Type*} (A : Module.End ℂ V) (S : Set ℂ) (b : Basis I ℂ V) (d : I → ℂ)
    (hb : ∀ i, A (b i) = d i • b i) :
    Submodule.span ℂ (Set.range fun i : {i // d i ∈ S} ↦ b i.val) = ⨆ z ∈ S, A.eigenspace z := by
  classical
  let U (T : Set ℂ) := Submodule.span ℂ (Set.range fun i : {i // d i ∈ T} ↦ b i.val)
  let P (T : Set ℂ) := ⨆ z ∈ T, A.eigenspace z
  have hle (T : Set ℂ) : U T ≤ P T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem (d i.val)
      (Submodule.mem_iSup_of_mem i.property (mem_eigenspace_iff.mpr (hb i.val)))
  have htop : U S ⊔ U Sᶜ = ⊤ := by
    apply (Submodule.eq_top_iff_forall_basis_mem b).mpr
    intro i
    by_cases hi : d i ∈ S
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have hdisj : Disjoint (U Sᶜ) (P S) :=
    (A.eigenspaces_iSupIndep.disjoint_biSup_biSup disjoint_compl_left).mono_left (hle Sᶜ)
  calc
    U S = U S ⊔ U Sᶜ ⊓ P S := by rw [hdisj.eq_bot, sup_bot_eq]
    _ = (U S ⊔ U Sᶜ) ⊓ P S := (sup_inf_assoc_of_le (U Sᶜ) (hle S)).symm
    _ = P S := by rw [htop, top_inf_eq]

/-- Where an intertwiner is injective on a spectral part, lifts of the
corresponding vectors of an eigenbasis give a basis of that part. -/
theorem exists_spectralPart_basis_of_lifted_eigenbasis
    {W : Type*} [AddCommGroup W] [Module ℂ W] {I : Type*}
    (A : Module.End ℂ V) (B : Module.End ℂ W) (q : V →ₗ[ℂ] W) (S : Set ℂ)
    (hq : ∀ x, B (q x) = q (A x))
    (hinj : Function.Injective (q.comp (⨆ z ∈ S, A.eigenspace z : Submodule ℂ V).subtype))
    (b : Basis I ℂ W) (d : I → ℂ) (x : I → V)
    (hb : ∀ i, B (b i) = d i • b i) (hx : ∀ i, q (x i) = b i)
    (hAx : ∀ i, A (x i) = d i • x i) :
    ∃ c : Basis {i // d i ∈ S} ℂ (⨆ z ∈ S, A.eigenspace z : Submodule ℂ V),
      ∀ i, (c i : V) = x i.val := by
  let P : Submodule ℂ V := ⨆ z ∈ S, A.eigenspace z
  let J := {i // d i ∈ S}
  let r : P →ₗ[ℂ] W := q.comp P.subtype
  let v : J → P := fun i ↦ ⟨x i.val, Submodule.mem_iSup_of_mem (d i.val)
    (Submodule.mem_iSup_of_mem i.property (mem_eigenspace_iff.mpr (hAx i.val)))⟩
  have hrv (i : J) : r (v i) = b i.val := hx i.val
  have hlin : LinearIndependent ℂ v := LinearIndependent.of_comp r (by
    change LinearIndependent ℂ (fun i : J ↦ r (v i))
    simp only [hrv]
    exact b.linearIndependent.comp Subtype.val Subtype.val_injective)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    apply (Submodule.map_le_map_iff_of_injective hinj _ _).mp
    rw [Submodule.map_top, Submodule.map_span, ← Set.range_comp]
    have hrr : r ∘ v = fun i : J ↦ b i.val := funext hrv
    rw [hrr, span_subtype_eq_spectralPart B S b d hb]
    have hP : P ≤ (⨆ z ∈ S, B.eigenspace z).comap q := by
      refine iSup₂_le fun z hz y hy ↦ ?_
      apply Submodule.mem_iSup_of_mem z
      apply Submodule.mem_iSup_of_mem hz
      exact mem_eigenspace_iff.mpr (by rw [hq, mem_eigenspace_iff.mp hy, map_smul])
    rintro _ ⟨y, rfl⟩
    exact hP y.property
  exact ⟨Basis.mk hlin hspan, fun i ↦ congrArg Subtype.val (Basis.mk_apply hlin hspan i)⟩

/-- The trace of an endomorphism is the sum of the corresponding
eigenvalues in an eigenbasis. -/
theorem trace_eq_sum_of_eigenbasis {I : Type*} [Fintype I] [DecidableEq I]
    (A : Module.End ℂ V) (b : Basis I ℂ V) (d : I → ℂ)
    (hd : ∀ i, A (b i) = d i • b i) :
    LinearMap.trace ℂ V A = ∑ i, d i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, eq_toLin_diagonal_of_eigenbasis A b d hd]
  simp

/-- An injective intertwiner identifies the source endomorphism with a
restriction of the target endomorphism to an invariant subspace. -/
theorem isSemisimple_of_injective_intertwiner
    {W : Type u} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (A : Module.End ℂ V) (B : Module.End ℂ W) (f : V →ₗ[ℂ] W)
    (hf : Function.Injective f) (h : ∀ v, f (A v) = B (f v))
    (hB : B.IsSemisimple) :
    A.IsSemisimple := by
  letI : FiniteDimensional ℂ V := FiniteDimensional.of_injective f hf
  let e := LinearEquiv.ofInjective f hf
  have hi : ∀ x ∈ f.range, B x ∈ f.range := by
    rintro _ ⟨v, rfl⟩
    exact ⟨A v, h v⟩
  have he : e.toLinearMap.comp A = (B.restrict hi).comp e.toLinearMap := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (h v)
  exact (e.isSemisimple_iff A (B.restrict hi) he).mpr (hB.restrict hi)

/-- An invariant subspace of a finite-dimensional semisimple
endomorphism is spanned by its eigenspaces. -/
theorem spanning_eigenspaces_of_injective_intertwiner
    {W : Type u} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (A : Module.End ℂ V) (B : Module.End ℂ W) (f : V →ₗ[ℂ] W)
    (hf : Function.Injective f) (h : ∀ v, f (A v) = B (f v))
    (hB : B.IsSemisimple) :
    (⨆ z : ℂ, A.eigenspace z) = ⊤ := by
  letI : FiniteDimensional ℂ V := FiniteDimensional.of_injective f hf
  exact (isSemisimple_of_injective_intertwiner A B f hf h hB).iSup_eigenspace_eq_top

/-- A surjective intertwiner carries a spanning family of joint
eigenvectors to a spanning family. A basis may be selected from these images. -/
theorem exists_jointEigenbasis_of_surjective_intertwiner
    {A : Type*} {W : Type u} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V]
    (f : A → Module.End ℂ V) (g : A → Module.End ℂ W) (q : V →ₗ[ℂ] W)
    (hq : Function.Surjective q) (h : ∀ a x, g a (q x) = q (f a x))
    (hcomm : Pairwise fun a b ↦ Commute (f a) (f b))
    (hdiag : ∀ a, (⨆ z : ℂ, (f a).eigenspace z) = ⊤) :
    ∃ (I : Type u) (b : Basis I ℂ W) (w : A → I → ℂ),
      (∀ a i, g a (b i) = w a i • b i) ∧
      ∀ i, ∃ x, q x = b i ∧ ∀ a, f a x = w a i • x := by
  classical
  have htop : (⨆ χ : A → ℂ, ⨅ a, (f a).eigenspace (χ a)) = ⊤ := by
    have hgen := iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      f hcomm (fun a ↦ iSup_maxGenEigenspace_eq_top (f a))
    have hgen_eq (a : A) (z : ℂ) : (f a).maxGenEigenspace z = (f a).eigenspace z :=
      (congrFun (((f a).independent_maxGenEigenspace.le_iff_eq_of_iSup_eq_top (hdiag a)).mp
        (fun _ ↦ eigenspace_le_maxGenEigenspace)) z).symm
    simpa only [hgen_eq] using hgen
  let S : Set W := {v | ∃ (χ : A → ℂ) (x : V), q x = v ∧ ∀ a, f a x = χ a • x}
  have hS : ⊤ ≤ Submodule.span ℂ S := by
    rw [← LinearMap.range_eq_top.mpr hq, ← Submodule.map_top, ← htop, Submodule.map_iSup]
    refine iSup_le fun χ v hv ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hv
    refine Submodule.subset_span ⟨χ, x, rfl, fun a ↦ mem_eigenspace_iff.mp ?_⟩
    exact (show (⨅ a, (f a).eigenspace (χ a)) ≤ (f a).eigenspace (χ a) from iInf_le _ a) hx
  let I := ↥((linearIndepOn_empty ℂ (id : W → W)).extend (Set.empty_subset S))
  let b : Basis I ℂ W := Basis.ofSpan hS
  have hb (i : I) : ∃ (χ : A → ℂ) (x : V), q x = b i ∧ ∀ a, f a x = χ a • x :=
    Basis.ofSpan_subset hS (Set.mem_range_self i)
  choose χ x hx using hb
  refine ⟨I, b, fun a i ↦ χ i a, fun a i ↦ ?_, fun i ↦ ⟨x i, hx i⟩⟩
  rw [← (hx i).1, h a, (hx i).2 a, map_smul]

/-- Spectral parts commute with restriction along an injective
intertwiner when the source is spanned by its eigenspaces. -/
theorem spectralPart_eq_comap_of_injective
    {W : Type u} [AddCommGroup W] [Module ℂ W]
    (A : Module.End ℂ V) (B : Module.End ℂ W) (f : V →ₗ[ℂ] W)
    (hf : Function.Injective f) (h : ∀ v, f (A v) = B (f v))
    (hA : (⨆ z : ℂ, A.eigenspace z) = ⊤) (S : Set ℂ) :
    (⨆ z ∈ S, A.eigenspace z) = (⨆ z ∈ S, B.eigenspace z).comap f := by
  classical
  have hle (T : Set ℂ) :
      (⨆ z ∈ T, A.eigenspace z) ≤ (⨆ z ∈ T, B.eigenspace z).comap f := by
    refine iSup₂_le fun z hz v hv ↦ ?_
    apply Submodule.mem_iSup_of_mem z
    apply Submodule.mem_iSup_of_mem hz
    exact mem_eigenspace_iff.mpr (by rw [← h, mem_eigenspace_iff.mp hv, map_smul])
  have htop : (⨆ z ∈ S, A.eigenspace z) ⊔ (⨆ z ∈ Sᶜ, A.eigenspace z) = ⊤ := by
    rw [← iSup_union, Set.union_compl_self]
    simpa only [Set.mem_univ, iSup_pos] using hA
  have hd : Disjoint (⨆ z ∈ S, B.eigenspace z) (⨆ z ∈ Sᶜ, B.eigenspace z) :=
    B.eigenspaces_iSupIndep.disjoint_biSup_biSup disjoint_compl_right
  refine le_antisymm (hle S) fun x hx ↦ ?_
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp (htop.symm ▸ (Submodule.mem_top : x ∈ ⊤))
  have hw₁ : f w ∈ (⨆ z ∈ S, B.eigenspace z) := by
    change f (v + w) ∈ (⨆ z ∈ S, B.eigenspace z) at hx
    rw [map_add] at hx
    have hu := (⨆ z ∈ S, B.eigenspace z).sub_mem hx (hle S hv)
    rwa [add_sub_cancel_left] at hu
  have hw₀ := Submodule.disjoint_def.mp hd _ hw₁ (hle Sᶜ hw)
  rw [show w = 0 from hf (hw₀.trans (map_zero f).symm), add_zero]
  exact hv

/-- The grading restricted to a sum of its eigenspaces. -/
def spectralPartAction (A : Module.End ℂ V) (S : Set ℂ) :
    Module.End ℂ (⨆ z ∈ S, A.eigenspace z : Submodule ℂ V) :=
  A.restrict (show (⨆ z ∈ S, A.eigenspace z) ≤ (⨆ z ∈ S, A.eigenspace z).comap A from by
    refine iSup₂_le fun z hz x hx ↦ ?_
    change A x ∈ (⨆ z ∈ S, A.eigenspace z)
    rw [mem_eigenspace_iff.mp hx]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz hx)))

/-- The positive grading weights in the quotient by the degree-zero part
sum to the trace on the positive part of the original space. -/
theorem exists_quotient_eigenbasis_with_positive_trace [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) (hA : (⨆ z : ℂ, A.eigenspace z) = ⊤)
    (L : Submodule ℂ V) (hL : L = ⨆ z ∈ {z : ℂ | z.re = 0}, A.eigenspace z)
    (B : Module.End ℂ (V ⧸ L)) (hB : ∀ x, B (L.mkQ x) = L.mkQ (A x)) :
    ∃ (I : Type u) (fI : Fintype I) (b : Basis I ℂ (V ⧸ L)) (d : I → ℂ),
      (∀ i, B (b i) = d i • b i) ∧
      (letI := fI
       (∑ i, max 0 (d i).re) =
         (LinearMap.trace ℂ _ (spectralPartAction A {z : ℂ | 0 < z.re})).re) := by
  classical
  let positive : Set ℂ := {z | 0 < z.re}
  let negative : Set ℂ := {z | z.re < 0}
  let S₀ : Set ℂ := {z | z.re = 0}
  let U : Submodule ℂ V := ⨆ z ∈ positive, A.eigenspace z
  let W : Submodule ℂ V := ⨆ z ∈ negative, A.eigenspace z
  have hUW : Disjoint U W :=
    A.eigenspaces_iSupIndep.disjoint_biSup_biSup
      (Set.disjoint_left.mpr fun x h₁ h₂ ↦
        lt_asymm (show 0 < x.re from h₁) (show x.re < 0 from h₂))
  have hLc : IsCompl L (U ⊔ W) := by
    change L = (⨆ z ∈ S₀, A.eigenspace z) at hL
    have hsplit : S₀ ∪ (positive ∪ negative) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      rcases lt_trichotomy (z : ℂ).re 0 with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    change IsCompl L ((⨆ z ∈ positive, A.eigenspace z) ⊔ (⨆ z ∈ negative, A.eigenspace z))
    rw [hL, ← iSup_union]
    refine ⟨A.eigenspaces_iSupIndep.disjoint_biSup_biSup ?_, codisjoint_iff.mpr ?_⟩
    · exact Set.disjoint_left.mpr fun _ e h ↦ h.elim
        (fun hp ↦ (ne_of_gt hp) e) (fun hm ↦ (ne_of_lt hm) e)
    · rw [← iSup_union, hsplit]
      simpa only [Set.mem_univ, iSup_pos] using hA
  obtain ⟨J, bPos, wPos, hbPos⟩ := exists_eigenbasis_of_spectral_part A positive U rfl
  obtain ⟨K, bNeg, wNeg, hbNeg⟩ := exists_eigenbasis_of_spectral_part A negative W rfl
  letI := FiniteDimensional.fintypeBasisIndex bPos
  letI := FiniteDimensional.fintypeBasisIndex bNeg
  let e := complementaryPairQuotientEquiv L U W hUW hLc
  let b := (bPos.prod bNeg).map e
  let d := Sum.elim wPos wNeg
  have hPos (j : J) : b (.inl j) = L.mkQ (bPos j : V) := by
    simp [b, e, Basis.prod_apply]
  have hNeg (j : K) : b (.inr j) = L.mkQ (bNeg j : V) := by
    simp [b, e, Basis.prod_apply]
  refine ⟨J ⊕ K, inferInstance, b, d, ?_, ?_⟩
  · intro i
    cases i with
    | inl j => rw [hPos, hB, (hbPos j).2, map_smul]; rfl
    | inr j => rw [hNeg, hB, (hbNeg j).2, map_smul]; rfl
  · have he (j : J) : spectralPartAction A positive (bPos j) = wPos j • bPos j :=
      Subtype.ext (hbPos j).2
    rw [trace_eq_sum_of_eigenbasis (spectralPartAction A positive) bPos wPos he, Complex.re_sum,
      Fintype.sum_sum_type]
    have hwPos (j : J) : max 0 (wPos j).re = (wPos j).re := max_eq_right (le_of_lt (hbPos j).1)
    have hwNeg (j : K) : max 0 (wNeg j).re = 0 := max_eq_left (le_of_lt (hbNeg j).1)
    simp only [d, Sum.elim_inl, Sum.elim_inr, hwPos, hwNeg, Finset.sum_const_zero, add_zero]

end ClassicalFPP.LieCochain

