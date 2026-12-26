import ClassicalFPP.SectionThreeCompactGram
import ClassicalFPP.SectionThreeSelectedSorting

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct InnerProductSpace
open scoped MonoidAlgebra

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance sortingSpecializationReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance sortingSpecializationTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

private local instance sortingSpecializationSubmoduleGroup
    {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ K V} (S : Subrepresentation ρ) :
    AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule

/-- A normalized affine compact family with independently chosen simple
subquotients. The forms are defined on the selected quotients, not on the
entire induced representation. -/
structure NormalizedSelectedCompactFamily
    (T K g₀ U V : Type*) [Group K] [LieRing g₀] [LieAlgebra ℝ g₀]
    [AddCommGroup U] [Module ℂ U] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (μ : Representation ℂ K U) where
  compact : Representation ℂ K V
  [compact_semisimple : IsSemisimpleRepresentation compact]
  compact_unitary : ∀ k x y, ⟪compact k x, compact k y⟫_ℂ = ⟪x, y⟫_ℂ
  coordinate : T → ℝ
  action : T → UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀) →ₐ[ℂ] Module.End ℂ V
  constant : (ℂ ⊗[ℝ] g₀) → Module.End ℂ V
  moving : (ℂ ⊗[ℝ] g₀) → Module.End ℂ V
  affine : ∀ t X, action t (ι ℂ X) = constant X + (coordinate t : ℂ) • moving X
  J : T → Type*
  [addJ : ∀ t, AddCommGroup (J t)]
  [moduleJ : ∀ t, Module ℂ (J t)]
  selectedCompact : ∀ t, Representation ℂ K (J t)
  [selected_semisimple : ∀ t, IsSemisimpleRepresentation (selectedCompact t)]
  selectedLie : ∀ t, (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ (J t)
  simple : ∀ t, IsSimpleModule (jointActionAlgebra (selectedCompact t) (selectedLie t)) (J t)
  adjointCompact : K → (ℂ ⊗[ℝ] g₀) → (ℂ ⊗[ℝ] g₀)
  compatible : ∀ t k X v,
    selectedCompact t k (selectedLie t X v) = selectedLie t (adjointCompact k X) (selectedCompact t k v)
  submodule : T → Subrepresentation compact
  quotient : ∀ t, (submodule t).toRepresentation.IntertwiningMap (selectedCompact t)
  contains_lowest : ∀ t (u : isotypic μ compact), u.val ∈ (submodule t).toSubmodule
  stable : ∀ t D x, x ∈ (submodule t).toSubmodule → action t D x ∈ (submodule t).toSubmodule
  quotient_action : ∀ t D (x : (submodule t).toSubmodule),
    quotient t ⟨action t D x, stable t D x x.property⟩ = lift ℂ (selectedLie t) D (quotient t x)
  lowest_nonzero : ∃ u : isotypic μ compact, u ≠ 0
  form : ∀ t, J t →ₗ⋆[ℂ] J t →ₗ[ℂ] ℂ
  hermitian : ∀ t, (form t).IsSymm
  separating : ∀ t, (form t).SeparatingLeft
  invariant : ∀ t k x y,
    form t (selectedCompact t k x) (selectedCompact t k y) = form t x y
  adjoint : ∀ t D x y, form t (lift ℂ (selectedLie t) D x) y =
    form t x (lift ℂ (selectedLie t) (complexEnvelopingAdjoint g₀ D) y)
  normalized : ∀ t (u v : isotypic μ compact),
    form t (quotient t ⟨u, contains_lowest t u⟩) (quotient t ⟨v, contains_lowest t v⟩) =
      ⟪u.val, v.val⟫_ℂ

attribute [instance] NormalizedSelectedCompactFamily.compact_semisimple
  NormalizedSelectedCompactFamily.addJ NormalizedSelectedCompactFamily.moduleJ
  NormalizedSelectedCompactFamily.selected_semisimple

namespace NormalizedSelectedCompactFamily

variable {T K g₀ U F V : Type*} [Group K] [LieRing g₀] [LieAlgebra ℝ g₀]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {μ : Representation ℂ K U} [IsIrreducible μ]
  (D : NormalizedSelectedCompactFamily T K g₀ U V μ)

/-- The enveloping action restricts to each chosen submodule. -/
def submoduleAction (t : T) :
    UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀) →ₐ[ℂ] Module.End ℂ (D.submodule t).toSubmodule where
  toFun A := ((D.action t A).comp (D.submodule t).toSubmodule.subtype).codRestrict
    (D.submodule t).toSubmodule (fun x ↦ D.stable t A x x.property)
  map_zero' := by ext x; change D.action t 0 x.val = 0; simp
  map_one' := by ext x; change D.action t 1 x.val = x.val; simp
  map_add' A B := by ext x; change D.action t (A + B) x.val = _; simp
  map_mul' A B := by ext x; change D.action t (A * B) x.val = _; simp
  commutes' c := by ext x; change D.action t (algebraMap _ _ c) x.val = _; simp

/-- The projections, spanning families and polynomial Gram coefficients
are consequences of the compact family, not additional assumptions. -/
theorem polynomial_generators
    (τ : Representation ℂ K F) [IsIrreducible τ]
    (bμ : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hsμ : bμ.IsSymm)
    (hpμ : ∀ u, u ≠ 0 → 0 < (bμ u u).re)
    (hiμ : ∀ k u v, bμ (μ k u) (μ k v) = bμ u v)
    (bτ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hsτ : bτ.IsSymm)
    (hpτ : ∀ u, u ≠ 0 → 0 < (bτ u u).re)
    (hiτ : ∀ k u v, bτ (τ k u) (τ k v) = bτ u v) :
    ∃ p : ∀ t, D.J t →ₗ[ℂ] isotypic τ (D.selectedCompact t),
      (∀ t (v : isotypic τ (D.selectedCompact t)), p t v = v) ∧
      (∀ t x y, D.form t (p t x) y = D.form t x (p t y)) ∧
      (∀ t, Submodule.span ℂ (Set.range fun d :
        UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀) × isotypic μ D.compact ↦
          p t (lift ℂ (D.selectedLie t) d.1 (D.quotient t ⟨d.2, D.contains_lowest t d.2⟩))) = ⊤) ∧
      ∀ A B (u v : isotypic μ D.compact), ∃ f : Polynomial ℂ, ∀ t,
        D.form t (p t (lift ℂ (D.selectedLie t) A (D.quotient t ⟨u, D.contains_lowest t u⟩)))
          (p t (lift ℂ (D.selectedLie t) B (D.quotient t ⟨v, D.contains_lowest t v⟩))) =
          f.eval (D.coordinate t : ℂ) := by
  exact exists_selected_compact_polynomial_generators μ τ D.compact
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ D.compact_unitary D.coordinate D.action
    D.constant D.moving D.affine D.selectedCompact D.selectedLie D.simple
    D.adjointCompact D.compatible D.submodule D.quotient D.contains_lowest D.stable
    D.quotient_action D.lowest_nonzero D.form D.hermitian D.separating D.invariant
    D.adjoint D.normalized

end NormalizedSelectedCompactFamily

private theorem sortingSubmodule_semisimple
    {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) [IsSemisimpleRepresentation ρ] (S : Subrepresentation ρ) :
    IsSemisimpleRepresentation S.toRepresentation := by
  let j : S.toRepresentation.IntertwiningMap ρ := ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩
  have : IsSemisimpleModule ℂ[K] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
  exact (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
    (IsSemisimpleModule.of_injective (IntertwiningMap.equivLinearMapAsModule _ _ j) Subtype.val_injective)

/-- A compact subrepresentation containing the lowest isotypic space
contains it as a subspace of its own isotypic space. -/
theorem lowest_lift_mem_isotypic
    {K U V : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]
    (μ : Representation ℂ K U) (ρ : Representation ℂ K V)
    (S : Subrepresentation ρ) (hc : ∀ u : isotypic μ ρ, u.val ∈ S.toSubmodule)
    (u : isotypic μ ρ) :
    (⟨u, hc u⟩ : S.toSubmodule) ∈ isotypic μ S.toRepresentation := by
  obtain ⟨z, hz⟩ := u.property
  have hmem (z : (μ.IntertwiningMap ρ) ⊗[ℂ] U) :
      (⟨multiplicityEvaluation μ ρ z, hc ⟨_, ⟨z, rfl⟩⟩⟩ : S.toSubmodule) ∈
        isotypic μ S.toRepresentation := by
    induction z using TensorProduct.induction_on with
    | zero =>
      have he : (⟨multiplicityEvaluation μ ρ 0, hc ⟨_, ⟨0, rfl⟩⟩⟩ : S.toSubmodule) = 0 :=
        Subtype.ext (map_zero _)
      rw [he]
      exact (isotypic μ S.toRepresentation).zero_mem
    | tmul f v =>
      let f' : μ.IntertwiningMap S.toRepresentation :=
        ⟨f.toLinearMap.codRestrict S.toSubmodule (fun x ↦ hc ⟨f x, ⟨f ⊗ₜ[ℂ] x, rfl⟩⟩),
          fun k ↦ LinearMap.ext fun x ↦ Subtype.ext (f.isIntertwining _ _ k x)⟩
      exact ⟨f' ⊗ₜ[ℂ] v, rfl⟩
    | add x y hx hy =>
      have he : (⟨multiplicityEvaluation μ ρ (x + y), hc ⟨_, ⟨x + y, rfl⟩⟩⟩ : S.toSubmodule) =
          (⟨multiplicityEvaluation μ ρ x, hc ⟨_, ⟨x, rfl⟩⟩⟩ : S.toSubmodule) +
            ⟨multiplicityEvaluation μ ρ y, hc ⟨_, ⟨y, rfl⟩⟩⟩ := Subtype.ext (map_add _ x y)
      rw [he]
      exact (isotypic μ S.toRepresentation).add_mem hx hy
  simpa only [hz] using hmem z

/-- Normalized pullbacks to a common compact source give equal projected
Gram coefficients. The selected modules need not be quotients of the
whole induced representation. -/
private theorem sorting_projected_gram
    {K g U F V J₁ J₂ : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup J₁] [Module ℂ J₁] [AddCommGroup J₂] [Module ℂ J₂]
    (μ : Representation ℂ K U) (τ : Representation ℂ K F)
    [IsIrreducible μ] [IsIrreducible τ]
    (ρ : Representation ℂ K V) [IsSemisimpleRepresentation ρ]
    (π : UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] Module.End ℂ V)
    (dagger : UniversalEnvelopingAlgebra ℂ g → UniversalEnvelopingAlgebra ℂ g)
    (κ₁ : Representation ℂ K J₁) (κ₂ : Representation ℂ K J₂)
    (q₁ : ρ.IntertwiningMap κ₁) (q₂ : ρ.IntertwiningMap κ₂)
    (bμ : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hsμ : bμ.IsSymm)
    (hpμ : ∀ u, u ≠ 0 → 0 < (bμ u u).re)
    (hiμ : ∀ k u v, bμ (μ k u) (μ k v) = bμ u v)
    (bτ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hsτ : bτ.IsSymm)
    (hpτ : ∀ u, u ≠ 0 → 0 < (bτ u u).re)
    (hiτ : ∀ k u v, bτ (τ k u) (τ k v) = bτ u v)
    (H₁ : J₁ →ₗ⋆[ℂ] J₁ →ₗ[ℂ] ℂ) (H₂ : J₂ →ₗ⋆[ℂ] J₂ →ₗ[ℂ] ℂ)
    (hs₁ : H₁.IsSymm) (hs₂ : H₂.IsSymm)
    (hl₁ : H₁.SeparatingLeft) (hl₂ : H₂.SeparatingLeft)
    (hi₁ : ∀ k x y, H₁ (κ₁ k x) (κ₁ k y) = H₁ x y)
    (hi₂ : ∀ k x y, H₂ (κ₂ k x) (κ₂ k y) = H₂ x y)
    (ha₁ : ∀ D x y, H₁ (q₁ (π D x)) (q₁ y) = H₁ (q₁ x) (q₁ (π (dagger D) y)))
    (ha₂ : ∀ D x y, H₂ (q₂ (π D x)) (q₂ y) = H₂ (q₂ x) (q₂ (π (dagger D) y)))
    (hnorm : ∀ x y : isotypic μ ρ, H₂ (q₂ x) (q₂ y) = H₁ (q₁ x) (q₁ y))
    (p₁ : J₁ →ₗ[ℂ] isotypic τ κ₁) (p₂ : J₂ →ₗ[ℂ] isotypic τ κ₂)
    (hp₁ : ∀ x : isotypic τ κ₁, p₁ x = x) (hp₂ : ∀ x : isotypic τ κ₂, p₂ x = x)
    (ho₁ : ∀ x y, H₁ (p₁ x) y = H₁ x (p₁ y))
    (ho₂ : ∀ x y, H₂ (p₂ x) y = H₂ x (p₂ y)) :
    ∀ D E (u v : isotypic μ ρ),
      H₂ (p₂ (q₂ (π D u))) (p₂ (q₂ (π E v))) =
        H₁ (p₁ (q₁ (π D u))) (p₁ (q₁ (π E v))) := by
  let C₁ := (H₁.comp q₁.toLinearMap).compl₂ q₁.toLinearMap
  let C₂ := (H₂.comp q₂.toLinearMap).compl₂ q₂.toLinearMap
  have hsC₁ : C₁.IsSymm := ⟨fun x y ↦ hs₁.eq (q₁ x) (q₁ y)⟩
  have hsC₂ : C₂.IsSymm := ⟨fun x y ↦ hs₂.eq (q₂ x) (q₂ y)⟩
  have hiC₁ (k : K) (x y : V) : C₁ (ρ k x) (ρ k y) = C₁ x y := by
    change H₁ (q₁ (ρ k x)) (q₁ (ρ k y)) = H₁ (q₁ x) (q₁ y)
    rw [q₁.isIntertwining, q₁.isIntertwining, hi₁]
  have hiC₂ (k : K) (x y : V) : C₂ (ρ k x) (ρ k y) = C₂ x y := by
    change H₂ (q₂ (ρ k x)) (q₂ (ρ k y)) = H₂ (q₂ x) (q₂ y)
    rw [q₂.isIntertwining, q₂.isIntertwining, hi₂]
  obtain ⟨P, hP, hGram⟩ := exists_compact_sorting_gram_projection μ τ ρ ρ
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ (Set.univ : Set Unit)
    (fun _ ↦ π) (fun _ ↦ π) dagger (fun _ ↦ IntertwiningMap.id ρ)
    (fun _ _ _ _ ↦ rfl) (fun _ ↦ C₁) (fun _ ↦ C₂)
    (fun _ _ ↦ hsC₁) (fun _ _ ↦ hsC₂) (fun _ _ ↦ hiC₁) (fun _ _ ↦ hiC₂)
    (fun _ _ ↦ ha₁) (fun _ _ ↦ ha₂) (fun _ _ ↦ hnorm)
  have he₁ (x : V) : (p₁ (q₁ x) : J₁) = q₁ (P x) :=
    hermitian_isotypic_projection_natural τ ρ κ₁ bτ hsτ hpτ hiτ P hP q₁ p₁ hp₁ H₁ hl₁ hi₁ ho₁ x
  have he₂ (x : V) : (p₂ (q₂ x) : J₂) = q₂ (P x) :=
    hermitian_isotypic_projection_natural τ ρ κ₂ bτ hsτ hpτ hiτ P hP q₂ p₂ hp₂ H₂ hl₂ hi₂ ho₂ x
  intro D E u v
  rw [he₁, he₁, he₂, he₂]
  exact hGram () (Set.mem_univ ()) D E u v

/-- Lemma 3.11 at an equality parameter. The regular sorting maps act on
the chosen stable submodules and preserve the fixed lowest-type
identification. Polynomial Gram coefficients and their continuity are
derived from the two affine compact families. No sorting operator on the
entire induced representation is required at the limiting parameter. -/
theorem selected_sorting_at_equality_of_affine_compact_families
    {T K g₀ U F V W : Type*} [TopologicalSpace T] [Group K]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (μ : Representation ℂ K U) (τ : Representation ℂ K F)
    [IsIrreducible μ] [IsIrreducible τ]
    (D₁ : NormalizedSelectedCompactFamily T K g₀ U V μ)
    (D₂ : NormalizedSelectedCompactFamily T K g₀ U W μ)
    (bμ : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hsμ : bμ.IsSymm)
    (hpμ : ∀ u, u ≠ 0 → 0 < (bμ u u).re)
    (hiμ : ∀ k u v, bμ (μ k u) (μ k v) = bμ u v)
    (bτ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hsτ : bτ.IsSymm)
    (hpτ : ∀ u, u ≠ 0 → 0 < (bτ u u).re)
    (hiτ : ∀ k u v, bτ (τ k u) (τ k v) = bτ u v)
    (regular : Set T) (t₀ : T) (ht₀ : t₀ ∈ closure regular)
    (hr₁ : ContinuousAt D₁.coordinate t₀) (hr₂ : ContinuousAt D₂.coordinate t₀)
    (L : isotypic μ D₁.compact ≃ₗ[ℂ] isotypic μ D₂.compact)
    (hL : ∀ u v, ⟪(L u).val, (L v).val⟫_ℂ = ⟪u.val, v.val⟫_ℂ)
    (R : ∀ t, t ∈ regular →
      (D₁.submodule t).toRepresentation.IntertwiningMap (D₂.submodule t).toRepresentation)
    (hR : ∀ t ht A (x : (D₁.submodule t).toSubmodule),
      R t ht ⟨D₁.action t A x, D₁.stable t A x x.property⟩ =
        ⟨D₂.action t A (R t ht x), D₂.stable t A _ (R t ht x).property⟩)
    (hRL : ∀ t ht (u : isotypic μ D₁.compact),
      R t ht ⟨u, D₁.contains_lowest t u⟩ = ⟨L u, D₂.contains_lowest t (L u)⟩) :
    let B₁ := (D₁.form t₀).domRestrict₁₂
      (isotypic τ (D₁.selectedCompact t₀)) (isotypic τ (D₁.selectedCompact t₀))
    let B₂ := (D₂.form t₀).domRestrict₁₂
      (isotypic τ (D₂.selectedCompact t₀)) (isotypic τ (D₂.selectedCompact t₀))
    ∃ e : isotypic τ (D₂.selectedCompact t₀) ≃ₗ[ℂ] isotypic τ (D₁.selectedCompact t₀),
      (∀ x y, B₂ x y = B₁ (e x) (e y)) ∧
      Module.finrank ℂ (isotypic τ (D₂.selectedCompact t₀)) =
        Module.finrank ℂ (isotypic τ (D₁.selectedCompact t₀)) ∧
      sigPos (hermitianRealPart B₂).toQuadraticMap = sigPos (hermitianRealPart B₁).toQuadraticMap ∧
      sigNeg (hermitianRealPart B₂).toQuadraticMap = sigNeg (hermitianRealPart B₁).toQuadraticMap := by
  intro B₁ B₂
  obtain ⟨p₁, hp₁, ho₁, hg₁, hpoly₁⟩ := D₁.polynomial_generators τ
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ
  obtain ⟨p₂, hp₂, ho₂, hg₂, hpoly₂⟩ := D₂.polynomial_generators τ
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ
  let I := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀) × isotypic μ D₁.compact
  let f₁ (t : T) (d : I) := p₁ t
    (lift ℂ (D₁.selectedLie t) d.1 (D₁.quotient t ⟨d.2, D₁.contains_lowest t d.2⟩))
  let f₂ (t : T) (d : I) := p₂ t
    (lift ℂ (D₂.selectedLie t) d.1 (D₂.quotient t ⟨L d.2, D₂.contains_lowest t (L d.2)⟩))
  let G₁ (t : T) (i j : I) := D₁.form t (f₁ t i) (f₁ t j)
  let G₂ (t : T) (i j : I) := D₂.form t (f₂ t i) (f₂ t j)
  have hG₁ : ∀ i j, ContinuousAt (fun t ↦ G₁ t i j) t₀ :=
    gram_coefficients_continuous_of_polynomial D₁.coordinate t₀ hr₁ G₁
      (fun i j ↦ hpoly₁ i.1 j.1 i.2 j.2)
  have hG₂ : ∀ i j, ContinuousAt (fun t ↦ G₂ t i j) t₀ :=
    gram_coefficients_continuous_of_polynomial D₂.coordinate t₀ hr₂ G₂
      (fun i j ↦ hpoly₂ i.1 j.1 (L i.2) (L j.2))
  have hreg : ∀ t ∈ regular, ∀ i j, G₂ t i j = G₁ t i j := by
    intro t ht i j
    letI := sortingSubmodule_semisimple D₁.compact (D₁.submodule t)
    let inc : (D₁.submodule t).toRepresentation.IntertwiningMap D₁.compact :=
      ⟨(D₁.submodule t).toSubmodule.subtype, fun _ ↦ rfl⟩
    let q₂ := (D₂.quotient t).comp (R t ht)
    have hq₁ (A) (x : (D₁.submodule t).toSubmodule) :
        D₁.quotient t (D₁.submoduleAction t A x) =
          lift ℂ (D₁.selectedLie t) A (D₁.quotient t x) := D₁.quotient_action t A x
    have ha₁ (A) (x y : (D₁.submodule t).toSubmodule) :
        D₁.form t (D₁.quotient t (D₁.submoduleAction t A x)) (D₁.quotient t y) =
          D₁.form t (D₁.quotient t x) (D₁.quotient t (D₁.submoduleAction t (complexEnvelopingAdjoint g₀ A) y)) := by
      rw [hq₁, hq₁, D₁.adjoint]
    have hq₂ (A) (x : (D₁.submodule t).toSubmodule) :
        q₂ (D₁.submoduleAction t A x) = lift ℂ (D₂.selectedLie t) A (q₂ x) := by
      change D₂.quotient t (R t ht ⟨D₁.action t A x, _⟩) = _
      rw [hR, D₂.quotient_action]
      rfl
    have ha₂ (A) (x y : (D₁.submodule t).toSubmodule) :
        D₂.form t (q₂ (D₁.submoduleAction t A x)) (q₂ y) =
          D₂.form t (q₂ x) (q₂ (D₁.submoduleAction t (complexEnvelopingAdjoint g₀ A) y)) := by
      rw [hq₂, hq₂, D₂.adjoint]
    have hnorm (x y : isotypic μ (D₁.submodule t).toRepresentation) :
        D₂.form t (q₂ x) (q₂ y) = D₁.form t (D₁.quotient t x) (D₁.quotient t y) := by
      let u : isotypic μ D₁.compact := ⟨x.val.val, intertwiner_mem_isotypic μ inc x.property⟩
      let v : isotypic μ D₁.compact := ⟨y.val.val, intertwiner_mem_isotypic μ inc y.property⟩
      change D₂.form t (D₂.quotient t (R t ht ⟨u, D₁.contains_lowest t u⟩))
        (D₂.quotient t (R t ht ⟨v, D₁.contains_lowest t v⟩)) =
          D₁.form t (D₁.quotient t ⟨u, D₁.contains_lowest t u⟩)
            (D₁.quotient t ⟨v, D₁.contains_lowest t v⟩)
      rw [hRL, hRL, D₁.normalized, D₂.normalized, hL]
    have hgram := sorting_projected_gram μ τ (D₁.submodule t).toRepresentation
      (D₁.submoduleAction t) (complexEnvelopingAdjoint g₀)
      (D₁.selectedCompact t) (D₂.selectedCompact t) (D₁.quotient t) q₂
      bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ (D₁.form t) (D₂.form t)
      (D₁.hermitian t) (D₂.hermitian t) (D₁.separating t) (D₂.separating t)
      (D₁.invariant t) (D₂.invariant t) ha₁ ha₂ hnorm
      (p₁ t) (p₂ t) (hp₁ t) (hp₂ t) (ho₁ t) (ho₂ t)
    let u : isotypic μ (D₁.submodule t).toRepresentation :=
      ⟨⟨i.2, D₁.contains_lowest t i.2⟩,
        lowest_lift_mem_isotypic μ D₁.compact (D₁.submodule t) (D₁.contains_lowest t) i.2⟩
    let v : isotypic μ (D₁.submodule t).toRepresentation :=
      ⟨⟨j.2, D₁.contains_lowest t j.2⟩,
        lowest_lift_mem_isotypic μ D₁.compact (D₁.submodule t) (D₁.contains_lowest t) j.2⟩
    have he := hgram i.1 j.1 u v
    rw [hq₂, hq₂, hq₁, hq₁] at he
    change D₂.form t (p₂ t (lift ℂ (D₂.selectedLie t) i.1
      (D₂.quotient t (R t ht ⟨i.2, D₁.contains_lowest t i.2⟩))))
      (p₂ t (lift ℂ (D₂.selectedLie t) j.1
        (D₂.quotient t (R t ht ⟨j.2, D₁.contains_lowest t j.2⟩)))) = G₁ t i j at he
    simpa only [hRL] using he
  have hf₂ : Submodule.span ℂ (Set.range (f₂ t₀)) = ⊤ := by
    have hrange : Set.range (f₂ t₀) = Set.range (fun d :
        UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀) × isotypic μ D₂.compact ↦
          p₂ t₀ (lift ℂ (D₂.selectedLie t₀) d.1
            (D₂.quotient t₀ ⟨d.2, D₂.contains_lowest t₀ d.2⟩))) := by
      ext x
      constructor
      · rintro ⟨d, rfl⟩
        exact ⟨(d.1, L d.2), rfl⟩
      · rintro ⟨d, rfl⟩
        refine ⟨(d.1, L.symm d.2), ?_⟩
        simp only [f₂, LinearEquiv.apply_symm_apply]
    rw [hrange]
    exact hg₂ t₀
  have hn₁ : (D₁.form t₀).Nondegenerate :=
    ⟨D₁.separating t₀, fun x hx ↦ D₁.separating t₀ x fun y ↦ (D₁.hermitian t₀).eq_iff.mpr (hx y)⟩
  have hn₂ : (D₂.form t₀).Nondegenerate :=
    ⟨D₂.separating t₀, fun x hx ↦ D₂.separating t₀ x fun y ↦ (D₂.hermitian t₀).eq_iff.mpr (hx y)⟩
  have hb₁ := isotypic_nondegenerate_of_positive_reference τ (D₁.selectedCompact t₀)
    bτ hsτ hpτ hiτ (D₁.form t₀) hn₁ (D₁.hermitian t₀) (D₁.invariant t₀)
  have hb₂ := isotypic_nondegenerate_of_positive_reference τ (D₂.selectedCompact t₀)
    bτ hsτ hpτ hiτ (D₂.form t₀) hn₂ (D₂.hermitian t₀) (D₂.invariant t₀)
  obtain ⟨e, _, he, hd, hp, hn⟩ := selected_quotient_indices_of_spanning_gram_limit
    regular t₀ ht₀ G₁ G₂ hG₁ hG₂ hreg (f₁ t₀) (f₂ t₀) (hg₁ t₀) hf₂
    B₁ B₂ hb₁.1 hb₂.1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact ⟨e, he, hd, hp, hn⟩

end ClassicalFPP.SectionThree
