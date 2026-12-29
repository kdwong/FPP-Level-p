import SharedGK.MultiplicitySpaces.HomMultiplicity
import SharedGK.FullParabolic.FullSignatures

/-! The positive and negative indices on the space of compact intertwiners. -/

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.RationalComodule
open Representation.IntertwiningMap (toLinearMapl)

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 450000

section
variable {U V W X M N : Type}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- The two Hermitian multiplicity forms exist. For every choice of positive
reference forms on the types, each Levi index is bounded by the corresponding
index on the copies in the bottom layer, hence also by the full ambient index. -/
def MultiplicityInequalities (E : M →ₗ[ℂ] U →ₗ[ℂ] W) (F : N →ₗ[ℂ] V →ₗ[ℂ] X)
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (h : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ) (I : Submodule ℂ X) : Prop :=
  (∃ m, IsMultiplicityForm E b m) ∧ (∃ n, IsMultiplicityForm F h n) ∧
    ∀ m n, IsMultiplicityForm E b m → IsMultiplicityForm F h n →
      m.IsSymm ∧ n.IsSymm ∧ inertia m ⊤ ≤ inertia n (copiesIn F I) ∧
        inertia n (copiesIn F I) ≤ inertia n ⊤

theorem MultiplicityTransfer.inequalities [Nontrivial U] [Nontrivial V]
    [FiniteDimensional ℂ N] {E : M →ₗ[ℂ] U →ₗ[ℂ] W} {F : N →ₗ[ℂ] V →ₗ[ℂ] X}
    {b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} {h : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ} {I : Submodule ℂ X}
    (t : MultiplicityTransfer E F b h I) (hb : b.IsSymm) (hh : h.IsSymm)
    (hf : ∃ n, IsMultiplicityForm F h n) : MultiplicityInequalities E F b h I := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨t.exists_form hn, ⟨n, hn⟩, fun m n hm hn ↦
    ⟨hm.isSymm hb, hn.isSymm hh, t.indices hm hn⟩⟩

end

section
variable {A g U : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup U] [Module ℂ U] {P : GKCoordinates A g}
  (R : P.Presentation) (Y : GK.{0} R.pair) (τ : TauCeti.Comodule ℂ A U)

/-- The coefficient description and the group description give the same
intertwiner on each vector. -/
theorem exists_copy_equiv :
    letI := R
    ∃ e : linearIntertwiners τ (Representations.coaction (P := P) Y) ≃ₗ[ℂ]
        (R.action τ).IntertwiningMap Y.compactAction,
      ∀ f, toLinearMapl (R.action τ) Y.compactAction (e f) =
        typeEvaluation τ (Representations.coaction (P := P) Y) f := by
  letI := R
  let d := Representations.coaction (P := P) Y
  have hd : R.action d = Y.compactAction := Representations.action_coaction (P := P) Y
  change ∃ e : linearIntertwiners τ d ≃ₗ[ℂ] (R.action τ).IntertwiningMap Y.compactAction,
    ∀ f, toLinearMapl (R.action τ) Y.compactAction (e f) = typeEvaluation τ d f
  rw [← hd]
  exact ⟨R.homEquiv τ d, fun _ ↦ rfl⟩

/-- A finite rational compact type has a finite-dimensional multiplicity space
in an algebraic Harish–Chandra module. -/
theorem finite_compact_copies (W : HC.{0} R.pair) [FiniteDimensional ℂ U] :
    FiniteDimensional ℂ ((R.action τ).IntertwiningMap W.obj.compactAction) := by
  obtain ⟨d, hd⟩ := R.exists_coaction W.obj.isGK.1
  have h := (W.obj.isHC_iff.mp W.property).2.1
  rw [← hd] at h ⊢
  letI := τ
  letI := d
  let _ := finite_hom_finite_source d ((R.multiplicities_iff d).mp h) U τ
  exact Module.Finite.equiv (R.homEquiv τ d)

end

section

variable {K g U : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
    {P : HarishChandraPair K g} [AddCommGroup U] [Module ℂ U]
    {X Y : GK.{0} P} (τ : Representation ℂ K U)

/-- The homomorphism of multiplicity spaces induced by a morphism of joint
representations is postcomposition. -/
def mapCompactCopies (f : X ⟶ Y) :
    τ.IntertwiningMap X.compactAction →ₗ[ℂ] τ.IntertwiningMap Y.compactAction := by
  let u : X.compactAction.IntertwiningMap Y.compactAction :=
    ⟨GK.linear f, fun k ↦ LinearMap.ext (GK.group f k)⟩
  exact { toFun := fun a ↦ u.comp a
          map_add' := fun a b ↦ Representation.IntertwiningMap.ext
            (LinearMap.ext fun v ↦ map_add (GK.linear f) (a v) (b v))
          map_smul' := fun c a ↦ Representation.IntertwiningMap.ext
            (LinearMap.ext fun v ↦ map_smul (GK.linear f) c (a v)) }

/-- The identification of the spaces of copies under an isomorphism. -/
def compactCopiesIso (e : X ≅ Y) :
    τ.IntertwiningMap X.compactAction ≃ₗ[ℂ] τ.IntertwiningMap Y.compactAction :=
  LinearEquiv.ofLinearMap (mapCompactCopies τ e.hom) (mapCompactCopies τ e.inv)
    (LinearMap.ext fun f ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦
      congrArg (fun a : Y ⟶ Y ↦ GK.linear a (f v)) e.inv_hom_id))
    (LinearMap.ext fun f ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦
      congrArg (fun a : X ⟶ X ↦ GK.linear a (f v)) e.hom_inv_id))

/-- The isomorphism carries the multiplicity form, with the same positive
reference form on the type, and preserves both indices. -/
theorem compactCopiesIso_inertia (e : X ≅ Y) (h : Y.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ)
    (m : τ.IntertwiningMap Y.compactAction →ₗ⋆[ℂ] τ.IntertwiningMap Y.compactAction →ₗ[ℂ] ℂ)
    (hm : IsMultiplicityForm (toLinearMapl τ Y.compactAction) h m) :
    let i := GK.linear e.hom
    let j := (compactCopiesIso τ e).toLinearMap
    IsMultiplicityForm (toLinearMapl τ X.compactAction) ((h.comp i).compl₂ i)
      ((m.comp j).compl₂ j) ∧ inertia ((m.comp j).compl₂ j) ⊤ = inertia m ⊤ := by
  let j := compactCopiesIso τ e
  obtain ⟨p, hp, hf⟩ := hm
  refine ⟨⟨p, hp, fun f g v w ↦ hf (j f) (j g) v w⟩, ?_⟩
  let l := j.toLinearMap
  have he (s : ℝ) : definiteDimensions ((m.comp l).compl₂ l) ⊤ s = definiteDimensions m ⊤ s := by
    ext n
    constructor
    · rintro ⟨u, hu, hd⟩
      let f := (l.comp ((⊤ : Submodule ℂ _).subtype.comp u)).codRestrict ⊤
        (fun _ ↦ Submodule.mem_top)
      exact ⟨f, fun _ _ h ↦ hu (Subtype.ext (j.injective (congrArg Subtype.val h))), hd⟩
    · rintro ⟨u, hu, hd⟩
      let f := (j.symm.toLinearMap.comp ((⊤ : Submodule ℂ _).subtype.comp u)).codRestrict ⊤
        (fun _ ↦ Submodule.mem_top)
      refine ⟨f, fun _ _ h ↦ hu (Subtype.ext (j.symm.injective (congrArg Subtype.val h))), ?_⟩
      intro v hv
      change 0 < s * (m (j (j.symm (u v))) (j (j.symm (u v)))).re
      rw [j.apply_symm_apply]
      exact hd v hv
  exact Prod.ext (congrArg sSup (he 1)) (congrArg sSup (he (-1)))

/-- A degree-zero identification with the identity transports every
multiplicity form with unchanged signature. -/
def FullMultiplicityLayer (F : GK.{0} P ⥤ GK.{0} P) : Prop :=
  ∃ e : F ≅ 𝟭 _, ∀ (Y : GK.{0} P)
    (T : Type) [AddCommGroup T] [Module ℂ T] (σ : Representation ℂ K T)
    (h : Y.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ) m,
    IsMultiplicityForm (toLinearMapl σ Y.compactAction) h m →
    let i := GK.linear (e.hom.app Y)
    let j := (compactCopiesIso σ (e.app Y)).toLinearMap
    IsMultiplicityForm (toLinearMapl σ (F.obj Y).compactAction) ((h.comp i).compl₂ i)
      ((m.comp j).compl₂ j) ∧ inertia ((m.comp j).compl₂ j) ⊤ = inertia m ⊤

theorem fullMultiplicityLayer_of_iso {F : GK.{0} P ⥤ GK.{0} P} (e : F ≅ 𝟭 _) :
    FullMultiplicityLayer F :=
  ⟨e, fun Y _ _ _ σ ↦ compactCopiesIso_inertia σ (e.app Y)⟩

end

end ClassicalFPP.ABPTV

namespace ClassicalFPP
open ABPTV

/-- For the full parabolic the two inequalities of (1) are equalities on
multiplicity spaces, for either degree-zero induction functor. -/
theorem theorem23_identity_multiplicities {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
    (H : HarishChandraPair K g) :
    FullMultiplicityLayer (H.fullStable.restrict ⋙
      (HarishChandraPair.CompactMap.identity H).rightCohomologicalInduction H.fullProjection 0) ∧
    FullMultiplicityLayer (H.fullStable.restrict ⋙
      (HarishChandraPair.CompactMap.identity H).leftCohomologicalInduction
        (HarishChandraPair.FullParabolic.opposed H) 0) :=
  ⟨fullMultiplicityLayer_of_iso (HarishChandraPair.FullParabolic.inductionIso H),
    fullMultiplicityLayer_of_iso (HarishChandraPair.FullParabolic.leftInductionIso H)⟩

end ClassicalFPP
