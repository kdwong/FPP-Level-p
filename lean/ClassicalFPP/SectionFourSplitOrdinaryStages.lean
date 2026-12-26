import ClassicalFPP.SectionFourSplitFlagEvaluation

/-! Comparison of relative parabolics for associated split flags. -/

noncomputable section

open CategoryTheory LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (d c : Fin n → ℝ)

local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d
local notation "C" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c
local notation "Lf" => lemma47OriginalSplitLeviLie n d
local notation "Lc" => lemma47OriginalSplitLeviLie n c
local notation "Df" => lemma47OriginalSplitParabolicLie n d
local notation "Dc" => lemma47OriginalSplitParabolicLie n c
local notation "Kf" => lemma47SplitLeviPair d
local notation "Kc" => lemma47SplitLeviPair c
local notation "rf" => lemma47SplitCompactComplexRestriction d
local notation "rc" => lemma47SplitCompactComplexRestriction c
local notation "πf" => lemma47OriginalSplitLeviProjection n d
local notation "πc" => lemma47OriginalSplitLeviProjection n c
local notation "ϕ" => symplecticComplexification (I := Fin n)

private local instance : Module.Free ℂ B := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ B := Module.Flat.of_free
private local instance : Module.Free ℂ C := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ C := Module.Flat.of_free
local notation "S" => splitStageParabolic d c
variable (h : ∀ i j : Fin n ⊕ Fin n, w c i < w c j → w d i < w d j)
variable (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ]
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d))
  (hf : f.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction d)
  (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d))

local notation "F" => lemma47SplitNormalizedData d
local notation "O" => lemma47SplitNormalizedData c
local notation "M" => splitStageNormalizedData d c f hf hB

section AssociatedRelative

/-- An isomorphism carrying one projection kernel onto the other identifies
the two restricted adjoint actions and hence their traces. -/
private theorem splitStage_kernel_trace_eq
    {p₀ p₁ : Type} [LieRing p₀] [LieAlgebra ℂ p₀] [LieRing p₁] [LieAlgebra ℂ p₁]
    (e : p₀ ≃ₗ⁅ℂ⁆ p₁) (K : Submodule ℂ p₀) (K' : Submodule ℂ p₁)
    (hk : ∀ y, e y ∈ K' ↔ y ∈ K) (x : p₀)
    (T₀ : Module.End ℂ K) (T₁ : Module.End ℂ K')
    (h₀ : ∀ y : K, (T₀ y).val = ⁅x, y.val⁆)
    (h₁ : ∀ y : K', (T₁ y).val = ⁅e x, y.val⁆) :
    LinearMap.trace ℂ K T₀ = LinearMap.trace ℂ K' T₁ := by
  have hK : K'.comap e.toLinearEquiv.toLinearMap = K := Submodule.ext hk
  let E := (LinearEquiv.ofEq _ _ hK.symm).trans (e.toLinearEquiv.ofSubmodule' K')
  have hconj : E.conj T₀ = T₁ := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change e (T₀ (E.symm y)).val = (T₁ y).val
    rw [h₀, LieEquiv.map_lie, h₁]
    exact congrArg (fun z : p₁ ↦ ⁅e x, z⁆) (e.apply_symm_apply y.val)
  rw [← hconj, LinearMap.trace_conj']

/-- Composition of coefficient and evaluation maps along a commutative
square of compact coordinate maps. -/
private theorem splitStage_coaction_comp
    {A₀ A₁ B₀ B₁ V₀ V₁ X : Type}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup X] [Module ℂ X]
    (r₀ : A₀ →ₗ[ℂ] B₀) (r₁ : A₁ →ₗ[ℂ] B₁)
    (α : A₀ →ₗ[ℂ] A₁) (β : B₀ →ₗ[ℂ] B₁) (hsq : β.comp r₀ = r₁.comp α)
    (ε : X →ₗ[ℂ] V₀) (u : V₀ →ₗ[ℂ] V₁)
    (ρ : X →ₗ[ℂ] X ⊗[ℂ] A₀) (δ₀ : V₀ →ₗ[ℂ] V₀ ⊗[ℂ] B₀) (δ₁ : V₁ →ₗ[ℂ] V₁ ⊗[ℂ] B₁)
    (hε : δ₀.comp ε = (TensorProduct.map ε r₀).comp ρ)
    (hu : δ₁.comp u = (TensorProduct.map u β).comp δ₀) :
    δ₁.comp (u.comp ε) = (TensorProduct.map (u.comp ε) r₁).comp
      ((TensorProduct.map LinearMap.id α).comp ρ) := by
  apply LinearMap.ext
  intro x
  have hu' := LinearMap.congr_fun hu (ε x)
  have hε' := LinearMap.congr_fun hε x
  simp only [LinearMap.comp_apply] at hu' hε' ⊢
  rw [hu', hε', TensorProduct.map_map, TensorProduct.map_map, LinearMap.comp_id, hsq]

private theorem splitStage_coaction_inverse
    {B₀ B₁ V₀ V₁ : Type}
    [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    (e : V₀ ≃ₗ[ℂ] V₁) (α : B₀ →ₗ[ℂ] B₁) (β : B₁ →ₗ[ℂ] B₀)
    (hβα : β.comp α = LinearMap.id)
    (δ₀ : V₀ →ₗ[ℂ] V₀ ⊗[ℂ] B₀) (δ₁ : V₁ →ₗ[ℂ] V₁ ⊗[ℂ] B₁)
    (he : δ₁.comp e.toLinearMap = (TensorProduct.map e.toLinearMap α).comp δ₀) :
    δ₀.comp e.symm.toLinearMap = (TensorProduct.map e.symm.toLinearMap β).comp δ₁ := by
  have hi : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
    LinearMap.ext e.symm_apply_apply
  apply LinearMap.ext
  intro v
  have h := LinearMap.congr_fun he (e.symm v)
  change δ₁ (e (e.symm v)) = TensorProduct.map e.toLinearMap α (δ₀ (e.symm v)) at h
  rw [e.apply_symm_apply] at h
  change δ₀ (e.symm v) = TensorProduct.map e.symm.toLinearMap β (δ₁ v)
  rw [h, TensorProduct.map_map, hi, hβα, TensorProduct.map_id, LinearMap.id_apply]

/-- The two lifts are mutually inverse as soon as their evaluations
compose to the original evaluation. -/
private theorem splitStage_lift_comp_id
    {A₀ B₀ g₀ l₀ V : Type}
    [CommRing A₀] [HopfAlgebra ℂ A₀] [CommRing B₀] [HopfAlgebra ℂ B₀]
    [LieRing g₀] [LieAlgebra ℂ g₀] [LieRing l₀] [LieAlgebra ℂ l₀]
    [AddCommGroup V] [Module ℂ V]
    {P₀ : PairCoordinates A₀ g₀} {L₀ : PairCoordinates B₀ l₀}
    (N₀ : OrdinaryInduction.NormalizedData P₀ L₀)
    (hP : EnvelopingCoaction.PreservesBracket P₀.adjoint)
    (χ : PairCharacter N₀.parabolicData.parabolicPair) (Z₀ : GKModule.{0} L₀)
    (Y : GKModule.{0} P₀) (u : Z₀.V ≃ₗ[ℂ] V) (η : Y.V →ₗ[ℂ] V) :
    let X := (N₀.parameterFunctor χ hP).obj Z₀
    let ε := N₀.parameterEvaluation hP χ Z₀
    ∀ (j : X.V →ₗ[ℂ] Y.V) (k : Y.V →ₗ[ℂ] X.V), X.Intertwines Y j → Y.Intertwines X k →
      η.comp j = u.toLinearMap.comp ε → ε.comp k = u.symm.toLinearMap.comp η →
      k.comp j = LinearMap.id := by
  intro X ε j k hj hk hje hke
  have he : ε.comp (k.comp j) = ε := by
    have hi : u.symm.toLinearMap.comp u.toLinearMap = LinearMap.id :=
      LinearMap.ext u.symm_apply_apply
    rw [← LinearMap.comp_assoc, hke, LinearMap.comp_assoc, hje, ← LinearMap.comp_assoc,
      hi, LinearMap.id_comp]
  have hm := N₀.parameterEvaluation_existsUnique_lift hP χ Z₀ X ε
    (N₀.parameterEvaluation_intertwinesRestriction hP χ Z₀)
  exact hm.unique ⟨GKModule.intertwines_comp hk hj, he⟩
    ⟨GKModule.intertwines_id X, LinearMap.comp_id _⟩

section

variable {A₀ g₀ U₀ : Type} [CommRing A₀] [HopfAlgebra ℂ A₀]
  [LieRing g₀] [LieAlgebra ℂ g₀] [AddCommGroup U₀] [Module ℂ U₀]
  {P₀ : PairCoordinates A₀ g₀} (X Y : GKModule.{0} P₀)
  (η : Y.V →ₗ[ℂ] U₀) (ψ : X.V →ₗ[ℂ] U₀)

private theorem splitStage_morphism_of_lift
    (hl : ∃ f : X.V →ₗ[ℂ] Y.V, X.Intertwines Y f ∧ η.comp f = ψ) :
    ∃ j : X ⟶ Y, η.comp (GKModule.linearMap j) = ψ := by
  obtain ⟨f, hf, he⟩ := hl
  exact ⟨GKModule.ofMap f hf, he⟩

private theorem splitStage_iso_of_lift
    (j : X ⟶ Y) (k : Y.V →ₗ[ℂ] X.V)
    (he : η.comp (GKModule.linearMap j) = ψ)
    (hjk : (GKModule.linearMap j).comp k = LinearMap.id)
    (hkj : k.comp (GKModule.linearMap j) = LinearMap.id) :
    ∃ e : X ≅ Y, η.comp (GKModule.linearMap e.hom) = ψ :=
  ⟨GKModule.isoOfLinearEquiv (LinearEquiv.ofLinearMap (GKModule.linearMap j) k hjk hkj)
    (GKModule.morphism_intertwines j), he⟩

end

variable (d' c' : Fin n → ℝ)
variable (hc : ∀ i j : Fin n ⊕ Fin n, w c i = w c j ↔ w c' i = w c' j)
variable (hd : ∀ i j : Fin n ⊕ Fin n, w c i = w c j →
  (w d i < w d j ↔ w d' i < w d' j))

include hd in
/-- In a common coarse Levi, the relative parabolic is specified by the
comparisons of the fine flags within each common coarse block. -/
theorem splitStageParabolic_mem_iff_of_associated (X : g)
    (hX : X ∈ lemma47OriginalSplitLeviLie n c) :
    X ∈ Df ↔ X ∈ lemma47OriginalSplitParabolicLie n d' := by
  let Y := ϕ X
  change Y ∈ lemma47SplitLeviMatrixLie c at hX
  have hzero := (mem_lemma47SplitLeviMatrixLie c Y).mp hX
  change Y.val.BlockTriangular (fun i ↦ -w d i) ↔ Y.val.BlockTriangular (fun i ↦ -w d' i)
  constructor
  · intro h i column hij
    by_cases he : w c i = w c column
    · exact h (neg_lt_neg ((hd i column he).mpr (neg_lt_neg_iff.mp hij)))
    · exact hzero i column he
  · intro h i column hij
    by_cases he : w c i = w c column
    · exact h (neg_lt_neg ((hd i column he).mp (neg_lt_neg_iff.mp hij)))
    · exact hzero i column he

/-- Transport of the relative parabolic through the identity on the
ambient tangent algebra. The two coarse gradings may be opposite. -/
def splitStageParabolicEquiv : splitStageParabolic d c ≃ₗ⁅ℂ⁆ splitStageParabolic d' c' := by
  let e := lemma47OriginalSplitLeviLie_eq_of_same_blocks n c c' hc
  let step (X : splitStageParabolic d c) : splitStageParabolic d' c' :=
    ⟨⟨X.val.val, e ▸ X.val.property⟩,
      (splitStageParabolic_mem_iff_of_associated d c d' hd X.val.val X.val.property).mp X.property⟩
  let back (Y : splitStageParabolic d' c') : splitStageParabolic d c := by
    have hY : Y.val.val ∈ lemma47OriginalSplitLeviLie n c := e.symm ▸ Y.val.property
    exact ⟨⟨Y.val.val, hY⟩,
      (splitStageParabolic_mem_iff_of_associated d c d' hd Y.val.val hY).mpr Y.property⟩
  exact
    { toFun := step
      invFun := back
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      map_lie' := fun {_ _} ↦ Subtype.ext (Subtype.ext rfl) }

@[simp] theorem splitStageParabolicEquiv_val (X : splitStageParabolic d c) :
    ((splitStageParabolicEquiv d c d' c' hc hd X).val).val = X.val.val := rfl

variable (hfine : ∀ i j : Fin n ⊕ Fin n, w d i = w d j ↔ w d' i = w d' j)
variable (f' : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c') →ₐc[ℂ]
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d'))
variable (hf' : f'.comp (lemma47SplitCompactComplexRestriction c') = lemma47SplitCompactComplexRestriction d')
variable (hB' : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d'))

include hf hf' in
/-- The two compact restrictions from a common coarse Levi agree
after transporting the fine and coarse compact coordinates. -/
theorem splitStage_associatedCompact_square
    (jC : C →ₐc[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c'))
    (hjC : jC.comp rc = lemma47SplitCompactComplexRestriction c')
    (jF : B →ₐc[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d'))
    (hjF : jF.comp rf = lemma47SplitCompactComplexRestriction d') :
    f'.comp jC = jF.comp f := by
  apply DFunLike.ext
  intro x
  obtain ⟨z, rfl⟩ := lemma47SplitCompactComplexRestriction_surjective c x
  change f' (jC (rc z)) = jF (f (rc z))
  calc
    _ = f' (lemma47SplitCompactComplexRestriction c' z) := congrArg f' (DFunLike.congr_fun hjC z)
    _ = lemma47SplitCompactComplexRestriction d' z := DFunLike.congr_fun hf' z
    _ = jF (rf z) := (DFunLike.congr_fun hjF z).symm
    _ = _ := congrArg jF (DFunLike.congr_fun hf z).symm

include hfine in
/-- The relative comparison carries the fine projection kernel onto
the other fine projection kernel. This uses the original projections,
including for a nonabelian fine Levi. -/
theorem splitStageParabolicEquiv_kernel (X : splitStageParabolic d c) :
    (splitStageNormalizedData d' c' f' hf' hB').parabolicData.projection
      (splitStageParabolicEquiv d c d' c' hc hd X) = 0 ↔
    (splitStageNormalizedData d c f hf hB).parabolicData.projection X = 0 := by
  let Y := splitStageParabolicEquiv d c d' c' hc hd X
  let fineLeviMap := lemma47AssociatedLeviLieMap d d' hfine
  have hproj : fineLeviMap (lemma47OriginalSplitLeviProjection n d' (splitStageToFine d' c' Y)) =
      lemma47OriginalSplitLeviProjection n d (splitStageToFine d c X) :=
    lemma47AssociatedLevi_projection d d' hfine _ _ rfl
  have hi : Function.Injective fineLeviMap := fun _ _ he ↦
    Subtype.ext (congrArg (fun x : Lf ↦ x.val) he)
  change lemma47OriginalSplitLeviProjection n d' (splitStageToFine d' c' Y) = 0 ↔
    lemma47OriginalSplitLeviProjection n d (splitStageToFine d c X) = 0
  rw [← hproj, ← map_zero fineLeviMap]
  exact hi.eq_iff.symm

include hfine in
/-- The relative normalized half-density is invariant under the actual
common-Levi comparison, including for opposite coarse gradings. -/
theorem splitStage_halfDensity_eq_of_associated (X : splitStageParabolic d c) :
    (splitStageNormalizedData d c f hf hB).halfDensity.differential X =
      (splitStageNormalizedData d' c' f' hf' hB').halfDensity.differential
        (splitStageParabolicEquiv d c d' c' hc hd X) := by
  let targetData := splitStageNormalizedData d' c' f' hf' hB'
  let e := splitStageParabolicEquiv d c d' c' hc hd
  have ht := splitStage_kernel_trace_eq e (M).parabolicData.projection.toLinearMap.ker
    targetData.parabolicData.projection.toLinearMap.ker
    (splitStageParabolicEquiv_kernel d c f hf hB d' c' hc hd hfine f' hf' hB') X
    ((M).kernelAdjoint X) (targetData.kernelAdjoint (e X)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact ((M).halfDensity_eq_kernelTrace X).trans
    ((congrArg (fun t : ℂ ↦ (1 / 2 : ℂ) * t) ht).trans
      (targetData.halfDensity_eq_kernelTrace (e X)).symm)

local notation "C'" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c'
local notation "B'" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d'
local notation "M'" => splitStageNormalizedData d' c' f' hf' hB'
local notation "ξ₀" => splitStageInnerParameter d c f hf hB
  (zeroPrincipalStageParameter d (fun _ ↦ 0))
local notation "ξ₁" => splitStageInnerParameter d' c' f' hf' hB'
  (zeroPrincipalStageParameter d' (fun _ ↦ 0))

private theorem splitStage_zeroParameter_differential (X : splitStageParabolic d c) :
    (ξ₀).differential X = 0 := by
  change (zeroPrincipalStageParameter d (fun _ ↦ 0)).differential (splitStageToFine d c X) = 0
  rw [zeroPrincipalStageParameter_differential d (fun _ ↦ 0) (fun _ ↦ neg_zero.symm)]
  simp

variable (eC : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) ≃ₐc[ℂ]
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c'))
  (heC : eC.toBialgHom.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction c')
variable (eF : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d) ≃ₐc[ℂ]
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d'))
  (heF : eF.toBialgHom.comp (lemma47SplitCompactComplexRestriction d) = lemma47SplitCompactComplexRestriction d')
variable (Z : GKModule.{0} (lemma47SplitLeviPair d)) (Z' : GKModule.{0} (lemma47SplitLeviPair d'))
variable (U : Z.V ≃ₗ[ℂ] Z'.V)
variable (hU : ∀ X v, U (Z.action (lemma47AssociatedLeviLieMap d d' hfine X) v) = Z'.action X (U v))
variable (hUK : Z'.coact.comp U.toLinearMap =
  (TensorProduct.map U.toLinearMap eF.toBialgHom.toCoalgHom.toLinearMap).comp Z.coact)

local notation "tr" => lemma47AssociatedLeviTransport c c' hc eC.toBialgHom heC
local notation "X₀" => ((M).parameterFunctor (ξ₀) (splitStage_levi_preservesBracket c)).obj Z
local notation "X₁" => ((M').parameterFunctor (ξ₁) (splitStage_levi_preservesBracket c')).obj Z'
local notation "ev₀" => (M).parameterEvaluation (splitStage_levi_preservesBracket c) (ξ₀) Z
local notation "ev₁" => (M').parameterEvaluation (splitStage_levi_preservesBracket c') (ξ₁) Z'

local notation "p₀₁" => splitStageParabolicEquiv d c d' c' hc hd
local notation "W₀" => pairCharacterTwist (ξ₀) ((M).inflationFunctor.obj Z)
local notation "W₁" => pairCharacterTwist (ξ₁) ((M').inflationFunctor.obj Z')

include hfine hU in
/-- The action on the normalized inducing fibre agrees under the fine
Levi identification, before applying induction. -/
private theorem splitStage_associated_fibre_action (y : splitStageParabolic d' c') (v : Z.V) :
    U ((W₀).action ((p₀₁).symm y) v) = (W₁).action y (U v) := by
  let x := (p₀₁).symm y
  have hp := lemma47AssociatedLevi_projection d d' hfine
    (splitStageToFine d c x) (splitStageToFine d' c' y) rfl
  have hz : U (Z.action ((M).parabolicData.projection x) v) =
      Z'.action ((M').parabolicData.projection y) (U v) :=
    (congrArg (fun t : Lf ↦ U (Z.action t v)) hp.symm).trans
      (hU ((M').parabolicData.projection y) v)
  have hρ := (splitStage_halfDensity_eq_of_associated d c f hf hB d' c' hc hd hfine
    f' hf' hB' x).trans (congrArg (M').halfDensity.differential ((p₀₁).apply_symm_apply y))
  have hχ := (splitStage_zeroParameter_differential d c f hf hB x).trans
    (splitStage_zeroParameter_differential d' c' f' hf' hB' y).symm
  have hs := congrArg₂ (fun a b : ℂ ↦ a + b) hρ hχ
  have hsmul := (U.map_smul ((M).halfDensity.differential x + (ξ₀).differential x) v).trans
    (congrArg (fun t : ℂ ↦ t • U v) hs)
  have h₀ := (M).parameterFibre_action (ξ₀) Z x v
  have h₁ := (M').parameterFibre_action (ξ₁) Z' y (U v)
  exact (congrArg U h₀).trans ((U.map_add _ _).trans
    ((congrArg₂ (fun a b : Z'.V ↦ a + b) hz hsmul).trans h₁.symm))

set_option maxHeartbeats 650000 in
include hd hfine eF heF hU hUK in
/-- Lift the coefficient comparison to the relative ordinary induction
at zero by algebraic reciprocity and retain the specified evaluation. -/
private theorem splitStage_associated_zero_lift :
    ∃ liftMap : (tr).obj (X₀) ⟶ (X₁),
      (ev₁).comp (GKModule.linearMap liftMap) = U.toLinearMap.comp (ev₀) := by
  let r₀ := f.toCoalgHom.toLinearMap
  let r₁ := f'.toCoalgHom.toLinearMap
  let α := eC.toBialgHom.toCoalgHom.toLinearMap
  let β := eF.toBialgHom.toCoalgHom.toLinearMap
  have hK : β.comp r₀ = r₁.comp α := by
    have h := splitStage_associatedCompact_square d c f hf d' c' f' hf'
      eC.toBialgHom heC eF.toBialgHom heF
    exact (congrArg (fun φ : C →ₐc[ℂ] B' ↦ φ.toCoalgHom.toLinearMap) h).symm
  have hev := (M).parameterEvaluation_intertwinesRestriction
    (splitStage_levi_preservesBracket c) (ξ₀) Z
  have hco : (W₁).coact.comp U.toLinearMap =
      (TensorProduct.map U.toLinearMap β).comp (W₀).coact := by
    have hw₀ := (M).parameterFibre_coaction_eq (ξ₀) Z rfl
    have hw₁ := (M').parameterFibre_coaction_eq (ξ₁) Z' rfl
    exact (congrArg (fun t : TauCeti.Comodule ℂ B' Z'.V ↦ t.coact.comp U.toLinearMap) hw₁).trans
      (hUK.trans (congrArg (fun t : TauCeti.Comodule ℂ B Z.V ↦
        (TensorProduct.map U.toLinearMap β).comp t.coact) hw₀.symm))
  have hcomp := splitStage_coaction_comp r₀ r₁ α β hK (ev₀) U.toLinearMap
    (X₀).coact (W₀).coact (W₁).coact hev.2 hco
  have hact := splitStage_associated_fibre_action d c f hf hB d' c' hc hd hfine f' hf' hB'
    Z Z' U hU
  have hres : GKModule.IntertwinesRestriction
      (M').parabolicData.parabolic.incl r₁ ((tr).obj (X₀)) (W₁)
        (U.toLinearMap.comp (ev₀)) := by
    refine ⟨fun y v ↦ ?_, hcomp⟩
    exact (congrArg U (hev.1 ((p₀₁).symm y) v)).trans (hact y ((ev₀) v))
  have hlift := (M').parameterEvaluation_exists_lift
    (splitStage_levi_preservesBracket c') (ξ₁) Z' ((tr).obj (X₀)) (U.toLinearMap.comp (ev₀)) hres
  exact splitStage_morphism_of_lift ((tr).obj (X₀)) (X₁) (ev₁) (U.toLinearMap.comp (ev₀)) hlift

set_option maxHeartbeats 650000 in
include hd hfine eF heF hU hUK in
/-- Opposite coarse flags with the same relative parabolic induce
isomorphic modules in their common Levi at zero continuous parameter.
The comparison is characterized by the original inducing evaluations. -/
theorem splitStage_associated_zeroIso :
    ∃ E : (tr).obj (X₀) ≅ (X₁),
      (ev₁).comp (GKModule.linearMap E.hom) = U.toLinearMap.comp (ev₀) := by
  let hc' (i column : Fin n ⊕ Fin n) := (hc i column).symm
  let hd' (i column : Fin n ⊕ Fin n) (he : w c' i = w c' column) :=
    (hd i column ((hc i column).mpr he)).symm
  let hfine' (i column : Fin n ⊕ Fin n) := (hfine i column).symm
  let heC' := lemma47AssociatedLevi_inverse_compact c c' eC heC
  let heF' := lemma47AssociatedLevi_inverse_compact d d' eF heF
  let tr' := lemma47AssociatedLeviTransport c' c hc' eC.symm.toBialgHom heC'
  have hU' (x : lemma47OriginalSplitLeviLie n d) (v : Z'.V) :
      U.symm (Z'.action (lemma47AssociatedLeviLieMap d' d hfine' x) v) =
        Z.action x (U.symm v) := by
    apply U.injective
    have hLie : lemma47AssociatedLeviLieMap d d' hfine
        (lemma47AssociatedLeviLieMap d' d hfine' x) = x := Subtype.ext rfl
    have he := hU (lemma47AssociatedLeviLieMap d' d hfine' x) (U.symm v)
    rw [hLie, U.apply_symm_apply] at he
    exact (U.apply_symm_apply _).trans he.symm
  have hUK' := splitStage_coaction_inverse U eF.toBialgHom.toCoalgHom.toLinearMap
    eF.symm.toBialgHom.toCoalgHom.toLinearMap (LinearMap.ext eF.symm_apply_apply) Z.coact Z'.coact hUK
  obtain ⟨forwardMap, hF⟩ := splitStage_associated_zero_lift d c f hf hB d' c' hc hd hfine f' hf' hB'
    eC heC eF heF Z Z' U hU hUK
  obtain ⟨G, hG⟩ := splitStage_associated_zero_lift d' c' f' hf' hB' d c hc' hd' hfine' f hf hB
    eC.symm heC' eF.symm heF' Z' Z U.symm hU' hUK'
  let Jlin := GKModule.linearMap forwardMap
  let k := GKModule.linearMap G
  have hj := GKModule.morphism_intertwines forwardMap
  have hk := GKModule.morphism_intertwines G
  have hj' := lemma47AssociatedLeviTransport_intertwines_inverse c c' hc eC heC (X₀) (X₁) Jlin hj
  have hk' := lemma47AssociatedLeviTransport_intertwines_inverse c' c hc' eC.symm heC' (X₁) (X₀) k hk
  have hkj := splitStage_lift_comp_id (M) (splitStage_levi_preservesBracket c) (ξ₀) Z
    (tr'.obj (X₁)) U (ev₁) Jlin k hj' hk hF hG
  have hjk := splitStage_lift_comp_id (M') (splitStage_levi_preservesBracket c') (ξ₁) Z'
    ((tr).obj (X₀)) U.symm (ev₀) k Jlin hk' hj hG hF
  exact splitStage_iso_of_lift ((tr).obj (X₀)) (X₁) (ev₁) (U.toLinearMap.comp (ev₀))
    forwardMap k hF hjk hkj

end AssociatedRelative

end ClassicalFPP.SectionFour
