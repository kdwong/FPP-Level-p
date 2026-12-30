import ClassicalFPP.SectionThreeSelectedImage
import ClassicalFPP.SectionThreeFormUniqueness
import ClassicalFPP.InducedSesquilinear
import ClassicalFPP.LanglandsIntertwinerForms
import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.LanglandsImageMultiplicity
import ClassicalFPP.IsotypicProjection

/-! The form on the irreducible image of a normalized long intertwiner. -/

noncomputable section

open CategoryTheory Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance quotientFormReal (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X

private local instance quotientFormTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

private local instance quotientFormSubmoduleGroup
    {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (N : Subrepresentation ρ) : AddCommGroup N.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) N.toSubmodule

variable {g₀ K F V W J : Type*} [LieRing g₀] [LieAlgebra ℝ g₀] [Group K]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup J] [Module ℂ J]

local notation "g" => ℂ ⊗[ℝ] g₀

/-- A separating family of compact points detects irreducibility of a
joint module while leaving the Lie action unchanged. -/
theorem isSimpleModule_of_irreducible_pair
    {C L : Type*} [CommRing C] [HopfAlgebra ℂ C] [LieRing L] [LieAlgebra ℂ L]
    {P : GKCoordinates C L} [P.Presentation] (X : Representations P)
    (ε : K →* WithConv (C →ₐ[ℂ] ℂ)) (hε : SeparatingPointFamily (fun k ↦ (ε k).ofConv))
    (hX : X.IsIrreducible) :
    IsSimpleModule (jointActionAlgebra ((pointRepresentation X.coaction).comp ε) X.action) X.V := by
  let ρ := (pointRepresentation X.coaction).comp ε
  let U := jointActionAlgebra ρ X.action
  letI : Nontrivial X.V := hX.1
  letI := X.coaction
  apply (isSimpleModule_iff U X.V).mpr
  refine ⟨fun N ↦ ?_⟩
  let S := N.restrictScalars ℂ
  have hK (k : K) (v : X.V) (hv : v ∈ S) : ρ k v ∈ S :=
    N.smul_mem (jointActionCompactHom ρ X.action k) hv
  have hLie (Z : L) (v : X.V) (hv : v ∈ S) : X.action Z v ∈ S :=
    N.smul_mem ⟨X.action Z, Algebra.subset_adjoin (Or.inr ⟨Z, rfl⟩)⟩ hv
  let T := subcomoduleOfSeparatingPoints (fun k ↦ (ε k).ofConv) hε X.coaction S hK
  rcases hX.2 T hLie with h | h
  · apply Or.inl
    apply Submodule.restrictScalars_injective ℂ U X.V
    change T.toSubmodule = ⊥
    exact congrArg TauCeti.Subcomodule.toSubmodule h
  · apply Or.inr
    apply Submodule.restrictScalars_injective ℂ U X.V
    change T.toSubmodule = ⊤
    exact congrArg TauCeti.Subcomodule.toSubmodule h

/-- The form of the normalized long operator is the invariant Hermitian
form on the prescribed selected quotient. Its normalization on the
lowest type suffices because that type generates the irreducible image.
The image identification commutes with the given quotient map. -/
theorem selectedQuotientForm_of_lowest_normalization
    (ρ : Representation ℂ K V) (ω : Representation ℂ K W) (η : Representation ℂ K J)
    [IsSemisimpleRepresentation ρ] (μ : Representation ℂ K F) [IsIrreducible μ]
    (A : ρ.IntertwiningMap ω)
    (π : g →ₗ⁅ℂ⁆ Module.End ℂ V) (δ : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (α : g →ₗ⁅ℂ⁆ Module.End ℂ J)
    (β : g →ₗ⁅ℂ⁆ Module.End ℂ A.range.toSubmodule)
    [IsSimpleModule (jointActionAlgebra η α) J]
    [IsSimpleModule (jointActionAlgebra A.range.toRepresentation β) A.range.toSubmodule]
    (hA : ∀ X v, A (π X v) = δ X (A v))
    (hβ : ∀ X (w : A.range.toSubmodule), (β X w).val = δ X w.val)
    (a : K → g → g)
    (hc : ∀ k X w, A.range.toRepresentation k (β X w) = β (a k X) (A.range.toRepresentation k w))
    (N : Subrepresentation ρ) (πN : g →ₗ⁅ℂ⁆ Module.End ℂ N.toSubmodule)
    (j₀ : μ.IntertwiningMap N.toRepresentation)
    (hm : Module.finrank ℂ (μ.IntertwiningMap ρ) = 1)
    (q₀ : N.toRepresentation.IntertwiningMap η) (hqj : q₀.comp j₀ ≠ 0)
    (hAμ : ∃ u, A (j₀ u).val ≠ 0)
    (hN : ∀ X (v : N.toSubmodule), (πN X v).val = π X v.val)
    (hq : ∀ X v, q₀ (πN X v) = α X (q₀ v))
    (p : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hp : p.IsSymm)
    (hpos : ∀ x ≠ 0, 0 < (p x x).re) (hpinv : ∀ k x y, p (μ k x) (μ k y) = p x y)
    (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (hBK : ∀ k w v, B (ω k w) (ρ k v) = B w v)
    (hBL : ∀ (X : g₀) w v,
      B (δ (1 ⊗ₜ[ℝ] X) w) v + B w (π (1 ⊗ₜ[ℝ] X) v) = 0)
    (b : (isotypic μ ρ) →ₗ⋆[ℂ] (isotypic μ ρ) →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hnorm : ∀ x y : isotypic μ ρ, B (A x.val) y.val = b x y) :
    ∃ e : A.range.toRepresentation.Equiv η,
      (∀ v : N.toSubmodule, selectedImageProjection A e v.val = q₀ v) ∧
      ∃ H : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ,
        IsInvariantHermitianForm η (realLieAction α) H ∧ H.Nondegenerate ∧
        ∀ x y, H (selectedImageProjection A e x) (selectedImageProjection A e y) = B (A x) y := by
  let I := isotypicSubrepresentation μ ρ
  let j : I.toRepresentation.IntertwiningMap ρ := ⟨I.toSubmodule.subtype, fun _ ↦ rfl⟩
  let q : ρ.IntertwiningMap A.range.toRepresentation :=
    ⟨A.toLinearMap.rangeRestrict, fun k ↦ LinearMap.ext fun v ↦
      Subtype.ext (A.isIntertwining _ _ k v)⟩
  have hql (X : g) (v : V) : q (π X v) = β X (q v) :=
    Subtype.ext ((hA X v).trans (hβ X (q v)).symm)
  obtain ⟨u₀, hu⟩ := hAμ
  let i : N.toRepresentation.IntertwiningMap ρ := ⟨N.toSubmodule.subtype, fun _ ↦ rfl⟩
  let u : isotypic μ ρ := ⟨(j₀ u₀).val, ⟨i.comp j₀ ⊗ₜ[ℂ] u₀, rfl⟩⟩
  have hqμ : q (j u) ≠ 0 := fun h ↦ hu (congrArg Subtype.val h)
  have hg := enveloping_span_sup_ker_of_irreducible_quotient
    I.toRepresentation ρ A.range.toRepresentation π β a hc j q hql ⟨u, hqμ⟩
  have hk : q.toLinearMap.ker = A.toLinearMap.ker := by
    ext v
    simp only [LinearMap.mem_ker]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  rw [hk] at hg
  obtain ⟨P, hP, horth⟩ := exists_sesquilinear_isotypic_projection μ ρ p hp hpos hpinv
  let H := intertwiningForm B A.toLinearMap
  have hK : ∀ k x y, H (ρ k x) (ρ k y) = H x y := intertwiningForm_group_invariant B A hBK
  have hL (X : g₀) (x y : V) :
      H (π (1 ⊗ₜ[ℝ] X) x) y + H x (π (1 ⊗ₜ[ℝ] X) y) = 0 := by
    change B (A (π (1 ⊗ₜ[ℝ] X) x)) y + B (A x) (π (1 ⊗ₜ[ℝ] X) y) = 0
    rw [hA]
    exact hBL X (A x) y
  have hzero (v : V) (hv : v ∈ A.toLinearMap.ker) (w : V) : H v w = 0 := by
    change B (A v) w = 0
    change A v = 0 at hv
    rw [hv, map_zero, LinearMap.zero_apply]
  have hs : H.IsSymm := form_isSymm_of_enveloping_generation_mod_radical (lift ℂ π)
    (complexEnvelopingAdjoint g₀) (complexEnvelopingAdjoint_involutive g₀)
    j.toLinearMap P.toLinearMap hP A.toLinearMap.ker hg H hzero
    (sesquilinear_envelopingAdjoint_of_real_invariance π π H hL) (horth H hK) b hb hnorm
  obtain ⟨e, he, hElie⟩ := selected_long_image_equiv_of_lowest_multiplicity
    μ ρ ω η π δ α A β N πN j₀ hm q₀ hqj ⟨u₀, hu⟩ hN hβ hA hq
  have heLie (Y : g₀) (v : V) :
      selectedImageProjection A e (realLieAction π Y v) =
        realLieAction α Y (selectedImageProjection A e v) := by
    change e (q (π (1 ⊗ₜ[ℝ] Y) v)) = α (1 ⊗ₜ[ℝ] Y) (e (q v))
    rw [hql, hElie]
  have hInv : IsInvariantHermitianForm ρ (realLieAction π) H := ⟨hs, hK, hL⟩
  refine ⟨e, he, selectedImageForm B hB A.toLinearMap hs e.toLinearEquiv,
    selectedImageForm_invariant B hB A e (realLieAction π) (realLieAction α) heLie hInv,
    selectedImageForm_nondegenerate B hB A.toLinearMap hs e.toLinearEquiv, ?_⟩
  exact selectedImageProjection_form B hB A hs e

/-- The normalized pairing with an algebraic long operator descends to a
prescribed pair-module quotient when their kernels coincide. Equivariance
of the operator and quotient map is supplied by their morphism types. -/
theorem prescribedQuotientForm_of_algebraic_long_intertwiner
    {C : Type*} [CommRing C] [HopfAlgebra ℂ C] {P : GKCoordinates C g} [P.Presentation]
    (κ : K →* WithConv (C →ₐ[ℂ] ℂ)) {X Y Q : Representations P}
    (A : X ⟶ Y) (q : X ⟶ Q) (hq : Function.Surjective (Representations.linearMap q))
    (hker : (Representations.linearMap A).ker = (Representations.linearMap q).ker)
    (B : Y.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (hBK : ∀ k y x, B ((RationalComodule.pointRepresentation Y.coaction).comp κ k y)
      ((RationalComodule.pointRepresentation X.coaction).comp κ k x) = B y x)
    (hBL : ∀ (a : g₀) y x,
      B (Y.action (1 ⊗ₜ[ℝ] a) y) x + B y (X.action (1 ⊗ₜ[ℝ] a) x) = 0)
    (hs : (intertwiningForm B (Representations.linearMap A)).IsSymm) :
    ∃ H : Q.V →ₗ⋆[ℂ] Q.V →ₗ[ℂ] ℂ,
      IsInvariantHermitianForm ((RationalComodule.pointRepresentation Q.coaction).comp κ)
        (realLieAction Q.action) H ∧ H.Nondegenerate ∧
      ∀ x y, H (Representations.linearMap q x) (Representations.linearMap q y) =
        B (Representations.linearMap A x) y := by
  let a := Representations.restrictMorphism κ A
  let p := Representations.restrictMorphism κ q
  apply prescribedQuotientForm_of_intertwiner a p hq hker
    (realLieAction X.action) (realLieAction Q.action)
    (fun z x ↦ (Representations.morphism_intertwines q).1 (1 ⊗ₜ[ℝ] z) x) B hB
  exact ⟨hs, intertwiningForm_group_invariant B a hBK,
    intertwiningForm_lie_invariant B (Representations.linearMap A)
      (realLieAction X.action) (realLieAction Y.action)
      (fun z x ↦ (Representations.morphism_intertwines A).1 (1 ⊗ₜ[ℝ] z) x) hBL⟩

/-- A scalar normalization of the long morphism agrees with the compact
parameter identification on the surviving multiplicity-one type. -/
theorem exists_algebraic_long_lowest_normalization
    {C : Type*} [CommRing C] [HopfAlgebra ℂ C] {P : GKCoordinates C g} [P.Presentation]
    (κ : K →* WithConv (C →ₐ[ℂ] ℂ)) {X Y : Representations P}
    (A : X ⟶ Y) (μ : Representation ℂ K F)
    (E : Representation.Equiv ((RationalComodule.pointRepresentation X.coaction).comp κ)
      ((RationalComodule.pointRepresentation Y.coaction).comp κ))
    (hm : Module.finrank ℂ (μ.IntertwiningMap
      ((RationalComodule.pointRepresentation X.coaction).comp κ)) = 1)
    (hμ : ∃ x : isotypic μ ((RationalComodule.pointRepresentation X.coaction).comp κ),
      Representations.linearMap A x ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (Representations.linearMap (c • A)).ker = (Representations.linearMap A).ker ∧
      ∀ x : isotypic μ ((RationalComodule.pointRepresentation X.coaction).comp κ),
        Representations.linearMap (c • A) x = E x := by
  let ρ := (RationalComodule.pointRepresentation X.coaction).comp κ
  let ω := (RationalComodule.pointRepresentation Y.coaction).comp κ
  let a := Representations.restrictMorphism κ A
  have hpost : Occurs μ ρ := by
    obtain ⟨x₀, hx₀⟩ := hμ
    by_contra h
    have hz := isotypic_eq_bot_of_absent h
    have hx : (x₀ : X.V) = 0 := by
      have hx₀' : x₀.val ∈ (⊥ : Submodule ℂ X.V) := hz ▸ x₀.property
      simpa only [Submodule.mem_bot] using hx₀'
    exact hx₀ (by rw [hx, map_zero])
  obtain ⟨x₀, hx₀⟩ := hμ
  obtain ⟨j, hj⟩ := hpost
  have hjrange := isotypic_eq_range_of_multiplicity_one μ ρ j hj hm
  have hej : E.toIntertwiningMap.comp j ≠ 0 := by
    intro h
    apply hj
    ext x
    apply E.injective
    simpa using DFunLike.congr_fun h x
  have htar : Module.finrank ℂ (μ.IntertwiningMap ω) = 1 :=
    (multiplicityPostEquiv μ E).finrank_eq.symm.trans hm
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hej).mp htar (a.comp j)
  have he (x : isotypic μ ρ) : Representations.linearMap A x = c • E x := by
    obtain ⟨u, hu⟩ := (hjrange ▸ x.property : x.val ∈ j.toLinearMap.range)
    change a x.val = c • E x.val
    rw [← hu]
    exact (DFunLike.congr_fun hc u).symm
  have hc₀ : c ≠ 0 := fun h ↦ hx₀ (by rw [he x₀, h, zero_smul])
  refine ⟨c⁻¹, inv_ne_zero hc₀, ?_, fun x ↦ ?_⟩
  · ext x
    simp only [LinearMap.mem_ker, Representations.linearMap_smul, LinearMap.smul_apply,
      smul_eq_zero, inv_ne_zero hc₀, false_or]
  · rw [Representations.linearMap_smul, LinearMap.smul_apply, he, smul_smul, inv_mul_cancel₀ hc₀, one_smul]

/-- Normalization on a surviving compact type gives the form on the
specified algebraic quotient through its actual quotient morphism. -/
theorem prescribedQuotientForm_of_algebraic_lowest_normalization
    {C : Type*} [CommRing C] [HopfAlgebra ℂ C] {P : GKCoordinates C g} [P.Presentation]
    (κ : K →* WithConv (C →ₐ[ℂ] ℂ)) {X Y Q : Representations P}
    [IsSemisimpleRepresentation ((pointRepresentation X.coaction).comp κ)]
    (A : X ⟶ Y) (q : X ⟶ Q) (hq : Function.Surjective (Representations.linearMap q))
    (hker : (Representations.linearMap A).ker = (Representations.linearMap q).ker)
    (μ : Representation ℂ K F) [IsIrreducible μ]
    (p : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hp : p.IsSymm)
    (hpos : ∀ x ≠ 0, 0 < (p x x).re) (hpinv : ∀ k x y, p (μ k x) (μ k y) = p x y)
    (B : Y.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (H₀ : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ) (hH₀ : H₀.IsSymm)
    (E : Representation.Equiv ((RationalComodule.pointRepresentation X.coaction).comp κ)
      ((RationalComodule.pointRepresentation Y.coaction).comp κ))
    (hE : ∀ v w, B (E v) w = H₀ v w) :
    let ρ := (RationalComodule.pointRepresentation X.coaction).comp κ
    let ω := (RationalComodule.pointRepresentation Y.coaction).comp κ
    let η := (RationalComodule.pointRepresentation Q.coaction).comp κ
    IsSimpleModule (jointActionAlgebra η Q.action) Q.V →
    (∀ k Z v, η k (Q.action Z v) =
      Q.action (RationalComodule.atPoint (κ k).ofConv P.adjoint Z) (η k v)) →
    (∀ k y x, B (ω k y) (ρ k x) = B y x) →
    (∀ (a : g₀) y x,
      B (Y.action (1 ⊗ₜ[ℝ] a) y) x + B y (X.action (1 ⊗ₜ[ℝ] a) x) = 0) →
    Module.finrank ℂ (μ.IntertwiningMap ρ) = 1 →
    (∃ x : isotypic μ ρ, Representations.linearMap A x ≠ 0) →
    ∃ H : Q.V →ₗ⋆[ℂ] Q.V →ₗ[ℂ] ℂ,
      IsInvariantHermitianForm η (realLieAction Q.action) H ∧ H.Nondegenerate ∧
      (∀ x y : isotypic μ ρ, H (Representations.linearMap q x) (Representations.linearMap q y) = H₀ x y) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ x y : X.V,
        H (Representations.linearMap q x) (Representations.linearMap q y) = B (Representations.linearMap (c • A) x) y := by
  intro ρ ω η hSimple hcov hBK hBL hm hμ
  letI := hSimple
  obtain ⟨c, hc, hker', hn⟩ := exists_algebraic_long_lowest_normalization κ A μ E hm hμ
  let a := Representations.restrictMorphism κ (c • A)
  let f := Representations.restrictMorphism κ q
  let I := isotypicSubrepresentation μ ρ
  let j : I.toRepresentation.IntertwiningMap ρ := ⟨I.toSubmodule.subtype, fun _ ↦ rfl⟩
  have hk : a.toLinearMap.ker = f.toLinearMap.ker := hker'.trans hker
  have hseed : ∃ u, f (j u) ≠ 0 := by
    obtain ⟨u, hu⟩ := hμ
    refine ⟨u, fun hz ↦ hu ?_⟩
    have hz' : u.val ∈ (Representations.linearMap q).ker := LinearMap.mem_ker.mpr hz
    exact LinearMap.mem_ker.mp (hker.symm ▸ hz')
  have hg := enveloping_span_sup_ker_of_irreducible_quotient I.toRepresentation ρ η
    X.action Q.action (fun k Z ↦ RationalComodule.atPoint (κ k).ofConv P.adjoint Z) hcov j f
    (Representations.morphism_intertwines q).1 hseed
  rw [← hk] at hg
  obtain ⟨pr, hpr, horth⟩ := exists_sesquilinear_isotypic_projection μ ρ p hp hpos hpinv
  let H := intertwiningForm B (Representations.linearMap (c • A))
  have hK : ∀ k x y, H (ρ k x) (ρ k y) = H x y := intertwiningForm_group_invariant B a hBK
  have hL := intertwiningForm_lie_invariant B (Representations.linearMap (c • A))
    (realLieAction X.action) (realLieAction Y.action)
    (fun z x ↦ (Representations.morphism_intertwines (c • A)).1 (1 ⊗ₜ[ℝ] z) x) hBL
  let b := (H₀.comp j.toLinearMap).compl₂ j.toLinearMap
  have hb : b.IsSymm := ⟨fun x y ↦ hH₀.eq (j x) (j y)⟩
  have hb' (x y : isotypic μ ρ) : H x y = b x y := by
    change B (Representations.linearMap (c • A) x) y = H₀ x y
    rw [hn, hE]
  have hzero (x : X.V) (hx : x ∈ a.toLinearMap.ker) (y : X.V) : H x y = 0 := by
    change B (a.toLinearMap x) y = 0
    rw [LinearMap.mem_ker.mp hx, map_zero, LinearMap.zero_apply]
  have hs : H.IsSymm := form_isSymm_of_enveloping_generation_mod_radical (lift ℂ X.action)
    (complexEnvelopingAdjoint g₀) (complexEnvelopingAdjoint_involutive g₀)
    j.toLinearMap pr.toLinearMap hpr a.toLinearMap.ker hg H hzero
    (sesquilinear_envelopingAdjoint_of_real_invariance X.action X.action H hL)
    (horth H hK) b hb hb'
  obtain ⟨F₀, hF₀, hnd, hform⟩ := prescribedQuotientForm_of_algebraic_long_intertwiner
    κ (c • A) q hq hk B hB hBK hBL hs
  refine ⟨F₀, hF₀, hnd, ?_, c, hc, hform⟩
  intro x y
  exact (hform x y).trans (hb' x y)

end ClassicalFPP.SectionThree
