import ClassicalFPP.SectionFourTrivialCompactBlockSemisimple
import ClassicalFPP.SectionFourLemma47ProductConstituents

/-! Detection on a finer compact constituent of a coarsened type. -/

noncomputable section

open WithConv LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped MonoidAlgebra TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} {J L V W : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A linear evaluation that is nonzero on a coarse compact constituent
is nonzero on one irreducible constituent of its restriction to the finer
complex compact block group. -/
theorem matrixBlock_refinement_exists_detected_atom (label : Fin n → J) (φ : J → L)
    (c : RationalRepresentation (compactSymplecticCoordinateAlgebra n) V)
    (U : Subrepresentation (matrixBlockPointRepresentation (φ ∘ label) c)) (F : V →ₗ[ℂ] W)
    (hF : ∃ v ∈ U.toSubmodule, F v ≠ 0) :
    ∃ T : Subrepresentation (matrixBlockPointRepresentation label c),
      IsAtom T ∧ T ≤ matrixBlockSubrepresentation_refine label φ c U ∧
        ∃ v ∈ T.toSubmodule, F v ≠ 0 := by
  classical
  let ρ := matrixBlockPointRepresentation label c
  let S := matrixBlockSubrepresentation_refine label φ c U
  let 𝒮 : Set (Subrepresentation ρ) := {T | IsAtom T ∧ T ≤ S}
  let E := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  let : IsSemisimpleModule ℂ[matrixBlockPoints label] ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
      (matrixBlockPointRepresentation_semisimple label c)
  by_contra hnone
  let vspan : Submodule ℂ V := ⨆ T : 𝒮, T.val.toSubmodule
  have hstable (g : matrixBlockPoints label) : vspan ≤ vspan.comap (ρ g) := by
    refine iSup_le fun T v hv ↦ ?_
    exact (le_iSup (fun D : 𝒮 ↦ D.val.toSubmodule) T) (T.val.apply_mem_toSubmodule g hv)
  let Z : Subrepresentation ρ := ⟨vspan, fun g _ hv ↦ hstable g hv⟩
  have hSZ : S ≤ Z := by
    apply E.le_iff_le.mp
    rw [← sSup_atoms_le_eq (E S)]
    apply sSup_le
    intro M hM
    have hT : E.symm M ∈ 𝒮 := ⟨(E.symm.isAtom_iff M).mpr hM.1,
      (E.le_iff_le).mp ((E.apply_symm_apply M).symm ▸ hM.2)⟩
    have hTZ : E.symm M ≤ Z := le_iSup (fun D : 𝒮 ↦ D.val.toSubmodule) ⟨E.symm M, hT⟩
    exact (E.apply_symm_apply M).symm.le.trans (E.monotone hTZ)
  have hk : vspan ≤ F.ker := by
    refine iSup_le fun T v hv ↦ ?_
    change F v = 0
    by_contra hne
    exact hnone ⟨T.val, T.property.1, T.property.2, v, hv, hne⟩
  obtain ⟨v, hv, hne⟩ := hF
  exact hne (hk (hSZ hv))

section Enlarged

variable {r m R j b : ℕ} {T : Type} [AddCommGroup T] [Module ℂ T]
private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "J₀" => Lemma47SplitBlock R j b
local notation "K₀" => compactSymplecticCoordinateAlgebra (r + 1)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1))
  (d : Lemma47SplitBlock R j b → ℝ)
  (hd : ∀ i, 0 < d i) (he : Function.Injective d)
local notation "fine" => (lemma47ProductBlockLabel (n := r) (m := m) (R := R) (j := j) (b := b) e)
local notation "w" => @lemma47SplitAxis (r + 1) (Fin m) J₀ I₀ e d
local notation "B₀" => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w)
local notation "a₀" => lemma47NativePointOfMatrix (r + 1) (lemma47CompactIsotropicFrame e)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
include d hd he in
/-- A contributing coarsened compact block constituent of the enlarged
family contains a refined constituent contributing to the same inducing
coefficient. Equivariance is with respect to the original inducing compact
subgroup in the isotropic frame of Lemma 4.7. -/
theorem lemma47_coarse_contribution_refines {G : Type} [Fintype G] [DecidableEq G]
    (φ : Option J₀ → G) (τ : CompactType K₀) (Z : TauCeti.Comodule ℂ B₀ T)
    (U : Subrepresentation (matrixBlockPointRepresentation (φ ∘ fine) τ.action))
    (F : (Fin τ.dim → ℂ) →ₗ[ℂ] T)
    (hF : ∃ v ∈ U.toSubmodule, F (atPoint (a₀).ofConv τ.action v) ≠ 0)
    (hcov : ∀ (p : B₀ →ₐ[ℂ] ℂ) (v : Fin τ.dim → ℂ),
      F (atPoint (p.comp (lemma47SplitCompactComplexRestriction (n := r + 1) w).toAlgHom) τ.action v) =
        atPoint p Z (F v)) :
    ∃ V : Subrepresentation (matrixBlockPointRepresentation fine τ.action),
      IsAtom V ∧ V ≤ matrixBlockSubrepresentation_refine fine φ τ.action U ∧
        lemma47ProductContributes (n := r) (m := m) (R := R) (j := j) (b := b) e d hd he (T := T) Z τ V := by
  let f := F.comp (atPoint (a₀).ofConv τ.action)
  let ι := lemma47FramedCompactIntoProduct (n := r) (m := m) (R := R) (j := j) (b := b) e d hd he
  have hframed (p : WithConv (B₀ →ₐ[ℂ] ℂ)) (v : Fin τ.dim → ℂ) :
      f (matrixBlockPointRepresentation (n := r + 1) fine τ.action (ι p) v) = atPoint p.ofConv Z (f v) := by
    have hact := lemma47FramedCompactIntoProduct_action (n := r) (m := m) (R := R) (j := j) (b := b)
      e d hd he τ.action p v
    have hframe := lemma47FramedCompact_eval (n := r) (m := m) (R := R) (j := j) (b := b) e d τ p v
    exact (congrArg (fun y ↦ F (atPoint (a₀).ofConv τ.action y)) hact).trans
      ((congrArg F hframe.symm).trans (hcov p.ofConv _))
  obtain ⟨V, hV, hVU, v, hv, hvF⟩ :=
    matrixBlock_refinement_exists_detected_atom fine φ τ.action U f hF
  refine ⟨V, hV, hVU, f.comp V.toSubmodule.subtype, ?_, ?_⟩
  · intro hz
    exact hvF (LinearMap.congr_fun hz ⟨v, hv⟩)
  · intro p v
    exact hframed p v.val

end Enlarged
end ClassicalFPP.SectionFour
