import SharedGK.Modules.Basic
import ClassicalFPP.SelectedDetectingDimension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Representation Langlands.RealCoveringGroups
open scoped Manifold TensorProduct

namespace ClassicalFPP.SectionThree

universe u

/-- Ordered composition of standard operators with the successive
representations obtained from the transformed inducing data. -/
def standardIntertwinerProduct {K : Type*} [Group K] (n : ℕ) :
    ∀ {V : Fin (n + 1) → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (π : ∀ i, Representation ℂ K (V i)),
      (∀ i : Fin n, IntertwiningMap (π i.castSucc) (π i.succ)) →
        IntertwiningMap (π 0) (π (Fin.last n)) := by
  induction n with
  | zero =>
      intro V _ _ π T
      exact IntertwiningMap.id (π 0)
  | succ n ih =>
      intro V _ _ π T
      exact (T (Fin.last n)).comp (ih (fun i ↦ π i.castSucc) (fun i ↦ T i.castSucc))

private local instance localFactorPartGroup
    {C K E H V : Type*} [Group C] [Group K] [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H K]
    [AddCommGroup V] [Module ℂ V] (i : C →* K) (ρ : Representation ℂ C V) :
    AddCommGroup (smoothLocallyFinitePart I (coind i ρ)).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

/-- The ordered finite product on multiplicity spaces. It requires no
value of a meromorphic factor on unrelated compact types. -/
def multiplicityFactorProduct (n : ℕ) :
    ∀ {V : Fin (n + 1) → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)],
      (∀ i : Fin n, V i.castSucc →ₗ[ℂ] V i.succ) → V 0 →ₗ[ℂ] V (Fin.last n) := by
  induction n with
  | zero =>
      intro V _ _ _
      exact LinearMap.id
  | succ n ih =>
      intro V _ _ f
      exact (f (Fin.last n)).comp (ih (V := fun i ↦ V i.castSucc) (fun i ↦ f i.castSucc))

/-- The product identity on standard representations induces the product
identity on compact multiplicity spaces, by postcomposition. -/
theorem standardIntertwinerProduct_on_multiplicity {K F : Type*} [Group K]
    [AddCommGroup F] [Module ℂ F] (τ : Representation ℂ K F) (n : ℕ) :
    ∀ {V : Fin (n + 1) → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (π : ∀ i, Representation ℂ K (V i))
      (T : ∀ i : Fin n, IntertwiningMap (π i.castSucc) (π i.succ)),
      IntertwiningMap.llcomp τ (π 0) (π (Fin.last n)) (standardIntertwinerProduct n π T) =
        multiplicityFactorProduct n (V := fun i ↦ τ.IntertwiningMap (π i)) (fun i ↦
          IntertwiningMap.llcomp τ (π i.castSucc) (π i.succ) (T i)) := by
  induction n with
  | zero =>
      intro V _ _ π T
      rfl
  | succ n ih =>
      intro V _ _ π T
      ext f x
      change T (Fin.last n)
        ((standardIntertwinerProduct n (fun i ↦ π i.castSucc) (fun i ↦ T i.castSucc)).comp f x) =
        T (Fin.last n)
          (multiplicityFactorProduct n (V := fun i ↦ τ.IntertwiningMap (π i.castSucc))
            (fun i ↦ IntertwiningMap.llcomp τ _ _ (T i.castSucc)) f x)
      exact congrArg (T (Fin.last n)) (congrArg (fun g ↦ g f x)
        (ih (fun i ↦ π i.castSucc) (fun i ↦ T i.castSucc)))

/-- Injectivity on each detecting multiplicity space implies injectivity
of the ordered finite product. -/
theorem multiplicityFactorProduct_injective (n : ℕ) :
    ∀ {V : Fin (n + 1) → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (f : ∀ i : Fin n, V i.castSucc →ₗ[ℂ] V i.succ),
      (∀ i, Function.Injective (f i)) → Function.Injective (multiplicityFactorProduct n f) := by
  induction n with
  | zero =>
      intro V _ _ f _ a b h
      exact h
  | succ n ih =>
      intro V _ _ f hf
      exact (hf (Fin.last n)).comp
        (ih (V := fun i ↦ V i.castSucc) (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc))

/-- The Knapp–Stein factorization on the underlying representations
implies the factorization on the detecting type. Injectivity of each
induced factor, as in (D5), implies injectivity of the complement. -/
theorem standardIntertwinerProduct_multiplicity_injective {K F : Type*} [Group K]
    [AddCommGroup F] [Module ℂ F] (τ : Representation ℂ K F) (n : ℕ)
    {V : Fin (n + 1) → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (π : ∀ i, Representation ℂ K (V i))
    (T : ∀ i : Fin n, IntertwiningMap (π i.castSucc) (π i.succ))
    (hT : ∀ i, Function.Injective (IntertwiningMap.llcomp τ _ _ (T i))) :
    Function.Injective
      (IntertwiningMap.llcomp τ (π 0) (π (Fin.last n)) (standardIntertwinerProduct n π T)) := by
  rw [standardIntertwinerProduct_on_multiplicity]
  exact multiplicityFactorProduct_injective n (V := fun i ↦ τ.IntertwiningMap (π i)) _ hT

/-- Restrict the Knapp–Stein identity `A = (Tₘ ⋯ T₁) B` to the
multiplicity space of `τ`. Formula (13.12) of ABPTV gives this
restriction in the split-group setting. The two constituent maps here
are postcomposition by the specified operators. -/
theorem standardIntertwinerProduct_comp_on_multiplicity {K F W : Type*} [Group K]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K W) (n : ℕ)
    {V : Fin (n + 1) → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (π : ∀ i, Representation ℂ K (V i))
    (T : ∀ i : Fin n, IntertwiningMap (π i.castSucc) (π i.succ))
    (B : IntertwiningMap ρ (π 0)) (A : IntertwiningMap ρ (π (Fin.last n)))
    (hA : A = (standardIntertwinerProduct n π T).comp B) :
    IntertwiningMap.llcomp τ ρ (π (Fin.last n)) A =
      (multiplicityFactorProduct n (V := fun i ↦ τ.IntertwiningMap (π i))
        (fun i ↦ IntertwiningMap.llcomp τ _ _ (T i))).comp
          (IntertwiningMap.llcomp τ ρ (π 0) B) := by
  rw [hA, ← standardIntertwinerProduct_on_multiplicity]
  rfl

/-- The operator identity in the Knapp–Stein composition theorem, expressed
on the successive representations of a reduced expression. The initial
and final equivalences identify the compact realizations of its endpoints. -/
structure StandardIntertwinerFactorization {K U W : Type*} [Group K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {η : Representation ℂ K U} {ω : Representation ℂ K W}
    (C : η.IntertwiningMap ω) where
  length : ℕ
  spaces : Fin (length + 1) → Type u
  [space_add : ∀ j, AddCommGroup (spaces j)]
  [space_module : ∀ j, Module ℂ (spaces j)]
  action : ∀ j, Representation ℂ K (spaces j)
  start : η.Equiv (action 0)
  finish : (action (Fin.last length)).Equiv ω
  factor : ∀ j : Fin length, (action j.castSucc).IntertwiningMap (action j.succ)
  comp_eq : C = finish.toIntertwiningMap.comp
    ((standardIntertwinerProduct length action factor).comp start.toIntertwiningMap)

/-- The rank-one injectivity condition on the detecting multiplicity spaces
implies injectivity of postcomposition by the standard complementary operator. -/
theorem StandardIntertwinerFactorization.multiplicity_injective
    {K U W F : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup F] [Module ℂ F]
    (τ : Representation ℂ K F) {η : Representation ℂ K U} {ω : Representation ℂ K W}
    {C : η.IntertwiningMap ω} (D : StandardIntertwinerFactorization C)
    (hD5 : letI := D.space_add; letI := D.space_module
      ∀ j, Function.Injective (IntertwiningMap.llcomp τ _ _ (D.factor j))) :
    Function.Injective (IntertwiningMap.llcomp τ η ω C) := by
  letI := D.space_add
  letI := D.space_module
  rw [D.comp_eq, multiplicityMap_comp, multiplicityMap_comp]
  exact (multiplicityPostEquiv τ D.finish).injective.comp
    ((standardIntertwinerProduct_multiplicity_injective τ D.length D.action D.factor hD5).comp
      (multiplicityPostEquiv τ D.start).injective)

/-- A compact intertwiner out of the restricted detecting type takes
values in every subrepresentation containing all contributing local types. -/
theorem branching_intertwiner_mem
    {C U V B : Type*} [Group C] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]
    {L : B → Type*} [∀ b, AddCommGroup (L b)] [∀ b, Module ℂ (L b)]
    (τ : Representation ℂ C U) (ρ : Representation ℂ C V)
    (β : ∀ b, Representation ℂ C (L b)) (j : ∀ b, (β b).IntertwiningMap τ)
    (hspan : (⨆ b, (j b).toLinearMap.range) = ⊤)
    (S : Subrepresentation ρ) (hS : ∀ b, isotypic (β b) ρ ≤ S.toSubmodule)
    (f : τ.IntertwiningMap ρ) (x : U) : f x ∈ S.toSubmodule := by
  have hle : ⊤ ≤ S.toSubmodule.comap f.toLinearMap :=
    hspan.symm.le.trans (iSup_le fun b y hy ↦ by
      obtain ⟨v, rfl⟩ := hy
      exact hS b ⟨f.comp (j b) ⊗ₜ[ℂ] v, rfl⟩)
  exact hle (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ U))

/-- The actual compact realization and Frobenius evaluation identify
ambient and local multiplicity spaces. -/
def compactMultiplicityEvaluation
    {C K F V W E H : Type*} [Group C] [Group K] [TopologicalSpace K]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H K]
    (i : C →* K) (τ : Representation ℂ K F) (δ : Representation ℂ C V)
    (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ)
    {ρ : Representation ℂ K W}
    (e : ρ.Equiv (smoothLocallyFinitePart I (coind i δ)).toRepresentation) :
    (τ.IntertwiningMap ρ) ≃ₗ[ℂ] Representation.IntertwiningMap (τ.comp i) δ :=
  (multiplicityPostEquiv τ e).trans (smoothCompactCoinducedIntertwiningEquiv i τ δ inferInstance hτ)

/-- A local factor on the detecting multiplicities, described by its
compact realizations and its local coefficient map. The coefficient map
is defined only on a subrepresentation containing the contributing local
isotypic spaces. No value on other types is required. -/
structure LocalCompactFactor
    {K F V W E H : Type*} [Group K] [TopologicalSpace K]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H K]
    (τ : Representation ℂ K F) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ)
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (factor : (τ.IntertwiningMap ρ) →ₗ[ℂ] (τ.IntertwiningMap σ)) where
  localGroup : Type u
  [local_group : Group localGroup]
  source : Type u
  target : Type u
  [source_add : AddCommGroup source]
  [source_module : Module ℂ source]
  [target_add : AddCommGroup target]
  [target_module : Module ℂ target]
  inclusion : localGroup →* K
  sourceAction : Representation ℂ localGroup source
  targetAction : Representation ℂ localGroup target
  coefficientDomain : Subrepresentation sourceAction
  coefficient : coefficientDomain.toRepresentation.IntertwiningMap targetAction
  branches : Type u
  [branches_finite : Fintype branches]
  branchSpace : branches → Type u
  [branch_add : ∀ b, AddCommGroup (branchSpace b)]
  [branch_module : ∀ b, Module ℂ (branchSpace b)]
  [branch_finite : ∀ b, FiniteDimensional ℂ (branchSpace b)]
  branchAction : ∀ b, Representation ℂ localGroup (branchSpace b)
  branch_irreducible : ∀ b, IsIrreducible (branchAction b)
  branchMap : ∀ b, (branchAction b).IntertwiningMap (τ.comp inclusion)
  branch_span : (⨆ b, (branchMap b).toLinearMap.range) = ⊤
  branch_lies_domain : ∀ b, isotypic (branchAction b) sourceAction ≤ coefficientDomain.toSubmodule
  local_injective : ∀ b, Set.InjOn coefficient (isotypic (branchAction b) coefficientDomain.toRepresentation)
  sourceEquiv : ρ.Equiv (smoothLocallyFinitePart I (coind inclusion sourceAction)).toRepresentation
  targetEquiv : σ.Equiv (smoothLocallyFinitePart I (coind inclusion targetAction)).toRepresentation
  factor_identity : ∀ f x,
    compactMultiplicityEvaluation inclusion τ targetAction hτ targetEquiv (factor f) x =
      coefficient ⟨compactMultiplicityEvaluation inclusion τ sourceAction hτ sourceEquiv f x,
        branching_intertwiner_mem (τ.comp inclusion) sourceAction branchAction branchMap branch_span
          coefficientDomain branch_lies_domain
          (compactMultiplicityEvaluation inclusion τ sourceAction hτ sourceEquiv f) x⟩

namespace LocalCompactFactor

variable {K F V W E H : Type*} [Group K] [TopologicalSpace K]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H K]
  {τ : Representation ℂ K F} {hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ}
  {ρ : Representation ℂ K V} {σ : Representation ℂ K W}
  {factor : (τ.IntertwiningMap ρ) →ₗ[ℂ] (τ.IntertwiningMap σ)}

/-- Injectivity on the contributing local isotypic spaces implies
injectivity of the actual factor on detecting multiplicities. -/
theorem multiplicity_injective (D : LocalCompactFactor I τ hτ ρ σ factor) :
    Function.Injective factor := by
  letI := D.local_group
  letI := D.source_add
  letI := D.source_module
  letI := D.target_add
  letI := D.target_module
  letI := D.branch_add
  letI := D.branch_module
  let e := compactMultiplicityEvaluation D.inclusion τ D.sourceAction hτ D.sourceEquiv
  apply (injective_iff_map_eq_zero factor).mpr
  intro f hf
  let L : Representation.IntertwiningMap (τ.comp D.inclusion) D.coefficientDomain.toRepresentation :=
    { toLinearMap := (e f).toLinearMap.codRestrict D.coefficientDomain.toSubmodule
        (fun x ↦ branching_intertwiner_mem (τ.comp D.inclusion) D.sourceAction
          D.branchAction D.branchMap D.branch_span D.coefficientDomain D.branch_lies_domain (e f) x)
      isIntertwining' := fun c ↦ LinearMap.ext fun x ↦
        Subtype.ext ((e f).isIntertwining _ _ c x) }
  have hz (x : F) : D.coefficient (L x) = 0 :=
    (D.factor_identity f x).symm.trans (by rw [hf, map_zero]; rfl)
  have hk : L.toLinearMap.ker = ⊤ := by
    refine top_unique (D.branch_span.symm.le.trans (iSup_le fun b x hx ↦ ?_))
    obtain ⟨v, rfl⟩ := hx
    have hmem : L (D.branchMap b v) ∈ isotypic (D.branchAction b) D.coefficientDomain.toRepresentation :=
      ⟨L.comp (D.branchMap b) ⊗ₜ[ℂ] v, rfl⟩
    exact D.local_injective b hmem ((isotypic (D.branchAction b) D.coefficientDomain.toRepresentation).zero_mem)
      ((hz _).trans (map_zero D.coefficient).symm)
  apply e.injective
  rw [map_zero]
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val (LinearMap.congr_fun (LinearMap.ker_eq_top.mp hk) x)

end LocalCompactFactor

/-- Under the rank-one induction identifications, the local form of (D5)
gives the injectivity required by the standard factorization theorem. -/
theorem StandardIntertwinerFactorization.multiplicity_injective_of_local
    {K U W F E H : Type*} [Group K] [TopologicalSpace K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H K]
    (I : ModelWithCorners ℝ E H) (τ : Representation ℂ K F)
    (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ)
    {η : Representation ℂ K U} {ω : Representation ℂ K W}
    {C : η.IntertwiningMap ω} (D : StandardIntertwinerFactorization C)
    (localData : letI := D.space_add; letI := D.space_module
      ∀ j, LocalCompactFactor I τ hτ _ _ (IntertwiningMap.llcomp τ _ _ (D.factor j))) :
    Function.Injective (IntertwiningMap.llcomp τ η ω C) := by
  letI := D.space_add
  letI := D.space_module
  exact D.multiplicity_injective τ (fun j ↦ (localData j).multiplicity_injective)

/-- A finite local factorization of the complementary multiplicity map.
Each local map is specified only on the contributing compact types at the
chosen parameter. The factor identities are imposed on the actual compact
Frobenius realizations of the detecting multiplicities. -/
structure LocalBranchingFactorization
    {K F W N : Type*} [Group K]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup N] [Module ℂ N]
    (τ : Representation ℂ K F) (ω : Representation ℂ K W)
    (complement : N →ₗ[ℂ] (τ.IntertwiningMap ω)) where
  model : Type u
  charts : Type u
  [model_norm : NormedAddCommGroup model]
  [model_space : NormedSpace ℝ model]
  [charts_topology : TopologicalSpace charts]
  [compact_topology : TopologicalSpace K]
  I : ModelWithCorners ℝ model charts
  [compact_charts : ChartedSpace charts K]
  smooth_detecting : IsSmoothFiniteRepresentation (I := I) inferInstance τ
  length : ℕ
  spaces : Fin (length + 1) → Type u
  [space_add : ∀ i, AddCommGroup (spaces i)]
  [space_module : ∀ i, Module ℂ (spaces i)]
  action : ∀ i, Representation ℂ K (spaces i)
  factor : ∀ i : Fin length,
    (τ.IntertwiningMap (action i.castSucc)) →ₗ[ℂ] (τ.IntertwiningMap (action i.succ))
  localFactors : ∀ i, LocalCompactFactor.{u} I τ smooth_detecting _ _ (factor i)
  initial : N ≃ₗ[ℂ] (τ.IntertwiningMap (action 0))
  finalEquiv : (action (Fin.last length)).Equiv ω
  identifies : complement =
    ((multiplicityPostEquiv τ finalEquiv).toLinearMap.comp
      (multiplicityFactorProduct length (V := fun i ↦ τ.IntertwiningMap (action i)) factor)).comp
        initial.toLinearMap

namespace LocalBranchingFactorization

variable {K F W N : Type*} [Group K]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup N] [Module ℂ N]
  {τ : Representation ℂ K F} {ω : Representation ℂ K W}
  {complement : N →ₗ[ℂ] (τ.IntertwiningMap ω)}

/-- Complementary injectivity is a consequence of the local branching
and factor identities, rather than a hypothesis of the datum. -/
theorem injective (D : LocalBranchingFactorization τ ω complement) : Function.Injective complement := by
  letI := D.model_norm
  letI := D.model_space
  letI := D.charts_topology
  letI := D.compact_topology
  letI := D.compact_charts
  letI := D.space_add
  letI := D.space_module
  have h := multiplicityFactorProduct_injective D.length
    (V := fun i ↦ τ.IntertwiningMap (D.action i)) D.factor
    (fun i ↦ (D.localFactors i).multiplicity_injective)
  rw [D.identifies]
  exact (multiplicityPostEquiv τ D.finalEquiv).injective.comp (h.comp D.initial.injective)

/-- Restricted injectivity follows on every intermediate image, in
particular on the image of the fixed central factor. -/
theorem injOn (D : LocalBranchingFactorization τ ω complement) (S : Set N) :
    Set.InjOn complement S := D.injective.injOn

end LocalBranchingFactorization
end ClassicalFPP.SectionThree
