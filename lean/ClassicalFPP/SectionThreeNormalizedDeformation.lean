import AlgebraicFPP.HCTheorem23
import ClassicalFPP.SectionThreeAlgebraicDeformation
import ClassicalFPP.SectionThreeDeformationTransfer
import ClassicalFPP.SectionThreeCompactDirection
import ClassicalFPP.SectionThreeCentralFactor
import ClassicalFPP.SelectedLowestTypeNormalization
import ClassicalFPP.SectionThreeLocalFactors
import ClassicalFPP.SectionThreeTensorTransfer
import ClassicalFPP.SectionThreeLeviProductTransfer
import ClassicalFPP.SectionThreeSortingSpecialization
import ClassicalFPP.SectionFourCharacterTwistTypes
import ClassicalFPP.RealPointHermitianAlgebraic
import AlgebraicFPP.HCBottomLayerApplications
import Mathlib.Tactic.Ring

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct InnerProductSpace

namespace ClassicalFPP.SectionThree

universe w

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Ray" => Set.Ici (0 : ℝ)
private abbrev deformationZero : Ray := ⟨0, Set.mem_Ici.mpr le_rfl⟩
local notation "zeroRay" => deformationZero

private local instance deformationCompactGroup
    {C K E : Type*} [Group C] [Group K] [AddCommGroup E] [Module ℂ E]
    (i : C →* K) (δ : Representation ℂ C E) (V : Subrepresentation (coind i δ)) :
    AddCommGroup V.toSubmodule := Submodule.addCommGroup (R := ℂ) V.toSubmodule

section NormalizedData

variable
    {C E g₀ F L : Type*} {K : Type u} [Group C] [Group K] [MeasurableSpace K]
    [AddCommGroup E] [Module ℂ E] [LieRing g₀] [LieAlgebra ℝ g₀]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    (i : C →* K) (δ : Representation ℂ C E) (V : Subrepresentation (coind i δ))
    [IsSemisimpleRepresentation V.toRepresentation]
    (μ : Representation ℂ K L) (τ : Representation ℂ K F)
    [IsIrreducible μ] [IsIrreducible τ]
    (hm : Module.finrank ℂ (μ.IntertwiningMap V.toRepresentation) = 1)
    (j : μ.IntertwiningMap V.toRepresentation)
    (H₀ : V.toSubmodule →ₗ⋆[ℂ] V.toSubmodule →ₗ[ℂ] ℂ)
    (hs₀ : H₀.IsSymm) (hp₀ : ∀ v, v ≠ 0 → 0 < (H₀ v v).re)
    (hk₀ : ∀ k x y, H₀ (V.toRepresentation k x) (V.toRepresentation k y) = H₀ x y)
    (νK : MeasureTheory.Measure K) (bE : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hIntegral₀ : ∀ f g, H₀ f g = ∫ k, bE (f.val.val k) (g.val.val k) ∂νK)
    (bμ : L →ₗ⋆[ℂ] L →ₗ[ℂ] ℂ) (hsμ : bμ.IsSymm)
    (hpμ : ∀ v, v ≠ 0 → 0 < (bμ v v).re)
    (hiμ : ∀ k x y, bμ (μ k x) (μ k y) = bμ x y)
    (bτ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hsτ : bτ.IsSymm)
    (hpτ : ∀ v, v ≠ 0 → 0 < (bτ v v).re)
    (hiτ : ∀ k x y, bτ (τ k x) (τ k y) = bτ x y)
    (ρ : Ray → UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀) →ₐ[ℂ] Module.End ℂ V.toSubmodule)
    (constant Δ : (ℂ ⊗[ℝ] g₀) →ₗ[ℂ] Module.End ℂ V.toSubmodule)
    (ha : ∀ t X, ρ t (ι ℂ X) = constant X + (t.val : ℂ) • Δ X)
    (α : Representation ℂ K (ℂ ⊗[ℝ] g₀))
    (hΔ : ∀ k X f, V.toRepresentation k (Δ X f) = Δ (α k X) (V.toRepresentation k f))
    (a : K → g₀ → g₀) (hα : ∀ k Y, α k (1 ⊗ₜ[ℝ] Y) = 1 ⊗ₜ[ℝ] a k Y)
    (z : g₀ → ℝ)
    (he : ∀ Y f, (Δ (1 ⊗ₜ[ℝ] Y) f).val.val 1 = (z Y : ℂ) • f.val.val 1)
    (hD4 : ∃ x : isotypic τ (α.tprod μ),
      (compactDirectionTensorMap i δ V μ j α Δ hΔ x).val.val 1 ≠ 0)
    {J : Ray → Type*} [∀ t, AddCommGroup (J t)] [∀ t, Module ℂ (J t)]
    (κ : ∀ t, Representation ℂ K (J t)) [∀ t, IsSemisimpleRepresentation (κ t)]
    (σ : ∀ t, (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ (J t))
    (hIr : ∀ t, IsSimpleModule (jointActionAlgebra (κ t) (σ t)) (J t))
    (hc : ∀ t k X v, κ t k (σ t X v) = σ t (α k X) (κ t k v))
    (N : Ray → Subrepresentation V.toRepresentation)
    (q : ∀ t, (N t).toRepresentation.IntertwiningMap (κ t))
    (hSurj : ∀ t, Function.Surjective (q t))
    (hOccurs : ∀ t, Occurs μ (κ t))
    (hj : ∀ t (v : isotypic μ V.toRepresentation), v.val ∈ (N t).toSubmodule)
    (hN : ∀ t D x, x ∈ (N t).toSubmodule → ρ t D x ∈ (N t).toSubmodule)
    (hq : ∀ t D (x : (N t).toSubmodule),
      q t ⟨ρ t D x, hN t D x x.property⟩ = lift ℂ (σ t) D (q t x))
    (H : ∀ t, J t →ₗ⋆[ℂ] J t →ₗ[ℂ] ℂ)
    (hs : ∀ t, (H t).IsSymm) (hl : ∀ t, (H t).SeparatingLeft)
    (hH : ∀ t k x y, H t (κ t k x) (κ t k y) = H t x y)
    (hAdj : ∀ t D x y, H t (lift ℂ (σ t) D x) y =
      H t x (lift ℂ (σ t) (complexEnvelopingAdjoint g₀ D) y))
    (hpositiveU : ∀ t (v : isotypic μ V.toRepresentation), v ≠ 0 →
      0 < (H t (q t ⟨v, hj t v⟩) (q t ⟨v, hj t v⟩)).re)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ω : Representation ℂ K W)
    [FiniteDimensional ℂ (τ.IntertwiningMap V.toRepresentation)]
    (longOperator : Ray → V.toRepresentation.IntertwiningMap ω)
    (image : ∀ t, (longOperator t).range.toRepresentation.Equiv (κ t))
    {Ω N₀ A H₁ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup N₀] [NormedSpace ℂ N₀] [CompleteSpace N₀]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup H₁] [Module ℂ H₁]
    (νΩ : MeasureTheory.Measure Ω) (derived : H₁ →ₗ[ℂ] A) (parameter ζ direction : A →ₗ[ℂ] ℂ)
    (hz : direction.comp derived = 0) (split : Ω → A) (hsplit : ∀ n, split n ∈ derived.range)
    (kernel : (τ.IntertwiningMap V.toRepresentation) → Ω → N₀)
    (B : ℂ → ℂ → (τ.IntertwiningMap V.toRepresentation) →ₗ[ℂ] N₀)
    (hBI : ∀ (v : ℂ) (s : ℝ), 0 < s → ∀ u,
      B v s u = ∫ n, Complex.exp ((parameter + (s : ℂ) • ζ + v • direction) (split n)) • kernel u n ∂νΩ)
    (hBm : ∀ v u, MeromorphicOn (fun s ↦ B v s u) Set.univ)
    (regular : ℂ)
    (hr : ∀ (t : Ray) u, ContinuousAt (fun s ↦ B (t.val : ℂ) s u) regular)
    (hr₀ : ∀ u, ContinuousAt (fun s ↦ B 0 s u) regular)
    (complement : Ray → N₀ →ₗ[ℂ] (τ.IntertwiningMap ω))
    (factor : ∀ t, IntertwiningMap.llcomp τ V.toRepresentation ω (longOperator t) =
      (complement t).comp (B (t.val : ℂ) regular))
    (localFactors : ∀ t, LocalBranchingFactorization τ ω (complement t))

include i δ V μ τ hm j H₀ hs₀ hp₀ hk₀ νK bE hIntegral₀
  bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ ρ constant Δ ha α hΔ a hα z he hD4
  κ σ hIr hc N q hSurj hOccurs hj hN hq H hs hl hH hAdj hpositiveU
  ω longOperator image νΩ derived parameter ζ direction hz split hsplit kernel B hBI hBm
  regular hr hr₀ complement factor localFactors

omit νΩ derived parameter ζ direction hz split hsplit kernel B hBI hBm
  regular hr hr₀ complement factor localFactors in
/-- The signature argument needs only the fixed intermediate operator and
injectivity of the complementary operator on its image. -/
theorem normalized_compact_deformation_witnesses_of_fixed_intertwiner
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (B₀ : (τ.IntertwiningMap V.toRepresentation) →ₗ[ℂ] M)
    (complement : Ray → M →ₗ[ℂ] (τ.IntertwiningMap ω))
    (hfactor : ∀ t, IntertwiningMap.llcomp τ V.toRepresentation ω (longOperator t) =
      (complement t).comp B₀)
    (injective : ∀ t, Set.InjOn (complement t) B₀.range) :
    (∃ u : isotypic μ V.toRepresentation,
      0 < (H zeroRay (q zeroRay ⟨u, hj zeroRay u⟩) (q zeroRay ⟨u, hj zeroRay u⟩)).re) ∧
      ∃ v : isotypic τ (κ zeroRay), (H zeroRay v v).re < 0 := by
  have hcovReal (k : K) (Y : g₀) (f : V.toSubmodule) :
      V.toRepresentation k (Δ (1 ⊗ₜ[ℝ] Y) f) =
        Δ (1 ⊗ₜ[ℝ] a k Y) (V.toRepresentation k f) := by
    simpa only [hα] using hΔ k (1 ⊗ₜ[ℝ] Y) f
  obtain ⟨Y, u, w, hne, hSym⟩ := exists_real_detecting_coefficient_of_compact_evaluation
    i δ V τ μ j α Δ hΔ a z hcovReal he νK bE H₀ hs₀ hp₀ hk₀ hIntegral₀
    bτ hsτ hpτ hiτ hD4
  exact algebraic_compact_deformation_witnesses_of_fixed_intertwiner V.toRepresentation μ τ hm
    H₀ hs₀ hp₀ hk₀ bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ ρ constant Δ ha α κ σ hIr hc
    N q hSurj hOccurs hj hN hq H hs hl hH hAdj hpositiveU ω longOperator image
    Y u w hSym hne B₀ complement hfactor injective

omit νΩ derived parameter ζ direction hz split hsplit kernel B hBI hBm
  regular hr hr₀ complement factor localFactors in
/-- Deformation using the Knapp–Stein factorization on the selected standard
representation. The compact multiplicity maps are obtained by postcomposition
with its operators, as in ABPTV (13.12). The intermediate operator is taken
in the fixed compact picture after removing the central twist in (D2). -/
theorem normalized_compact_deformation_witnesses_of_standard_factorization
    {U : Type*} [AddCommGroup U] [Module ℂ U] (η : Representation ℂ K U)
    (Bstd : Ray → V.toRepresentation.IntertwiningMap η)
    (C : Ray → η.IntertwiningMap ω)
    (hA : ∀ t, longOperator t = (C t).comp (Bstd t))
    (hB : ∀ t, IntertwiningMap.llcomp τ _ _ (Bstd t) =
      IntertwiningMap.llcomp τ _ _ (Bstd zeroRay))
    (rankOne : ∀ t, StandardIntertwinerFactorization (C t))
    (hD5 : ∀ t, letI := (rankOne t).space_add; letI := (rankOne t).space_module
      ∀ j, Function.Injective (IntertwiningMap.llcomp τ _ _ ((rankOne t).factor j))) :
    (∃ u : isotypic μ V.toRepresentation,
      0 < (H zeroRay (q zeroRay ⟨u, hj zeroRay u⟩) (q zeroRay ⟨u, hj zeroRay u⟩)).re) ∧
      ∃ v : isotypic τ (κ zeroRay), (H zeroRay v v).re < 0 := by
  exact normalized_compact_deformation_witnesses_of_fixed_intertwiner
    i δ V μ τ hm j H₀ hs₀ hp₀ hk₀ νK bE hIntegral₀
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ ρ constant Δ ha α hΔ a hα z he hD4
    κ σ hIr hc N q hSurj hOccurs hj hN hq H hs hl hH hAdj hpositiveU
    ω longOperator image (IntertwiningMap.llcomp τ _ _ (Bstd zeroRay))
    (fun t ↦ IntertwiningMap.llcomp τ _ _ (C t))
    (fun t ↦ by rw [hA, multiplicityMap_comp, hB])
    (fun t ↦ ((rankOne t).multiplicity_injective τ (hD5 t)).injOn)

/-- The residual conclusion of Theorem 3.12. Positive normalization,
compact detection, central integral constancy and local factorization
produce opposite signs on the prescribed lowest and detecting spaces.
No ambient Cartan pair or semisimplicity assumption is used. -/
theorem normalized_compact_deformation_witnesses :
    (∃ u : isotypic μ V.toRepresentation,
      0 < (H zeroRay (q zeroRay ⟨u, hj zeroRay u⟩) (q zeroRay ⟨u, hj zeroRay u⟩)).re) ∧
      ∃ v : isotypic τ (κ zeroRay), (H zeroRay v v).re < 0 := by
  have hfixed (t : Ray) : B (t.val : ℂ) regular = B 0 regular :=
    meromorphic_central_twist_operator_constant νΩ derived parameter ζ direction hz split hsplit
      (fun _ ↦ kernel) B hBI hBm (t.val : ℂ) regular (hr t) hr₀
  exact normalized_compact_deformation_witnesses_of_fixed_intertwiner
    i δ V μ τ hm j H₀ hs₀ hp₀ hk₀ νK bE hIntegral₀
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ ρ constant Δ ha α hΔ a hα z he hD4
    κ σ hIr hc N q hSurj hOccurs hj hN hq H hs hl hH hAdj hpositiveU
    ω longOperator image (B 0 regular) complement
    (fun t ↦ (factor t).trans (congrArg ((complement t).comp) (hfixed t)))
    (fun t ↦ (localFactors t).injOn _)

/-- Bottom-layer transfer into an arbitrary specified subspace. This is
independent of the structure or semisimplicity of the ambient Lie algebra. -/
theorem normalized_compact_deformation_and_subspace_transfer
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (HX : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ) (S : Submodule ℂ X)
    (bottom : J zeroRay →ₗ[ℂ] X) (c : ℝ) (hcnz : c ≠ 0)
    (hbottomU : ∀ u : isotypic μ V.toRepresentation, bottom (q zeroRay ⟨u, hj zeroRay u⟩) ∈ S)
    (hbottomT : ∀ v : isotypic τ (κ zeroRay), bottom v ∈ S)
    (hformU : ∀ u : isotypic μ V.toRepresentation,
      (HX (bottom (q zeroRay ⟨u, hj zeroRay u⟩)) (bottom (q zeroRay ⟨u, hj zeroRay u⟩))).re =
        c * (H zeroRay (q zeroRay ⟨u, hj zeroRay u⟩) (q zeroRay ⟨u, hj zeroRay u⟩)).re)
    (hformT : ∀ v : isotypic τ (κ zeroRay),
      (HX (bottom v) (bottom v)).re = c * (H zeroRay v v).re) :
    (∃ v : isotypic τ (κ zeroRay), (H zeroRay v v).re < 0) ∧ IndefiniteOn HX S := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := normalized_compact_deformation_witnesses i δ V μ τ hm j H₀ hs₀ hp₀ hk₀ νK bE hIntegral₀
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ ρ constant Δ ha α hΔ a hα z he hD4
    κ σ hIr hc N q hSurj hOccurs hj hN hq H hs hl hH hAdj hpositiveU
    ω longOperator image νΩ derived parameter ζ direction hz split hsplit kernel B hBI hBm
    regular hr hr₀ complement factor localFactors
  exact ⟨⟨v, hv⟩, indefiniteOn_of_scaled_witnesses (H zeroRay) HX bottom S c hcnz
    (q zeroRay ⟨u, hj zeroRay u⟩) v (hbottomU u) (hbottomT v) hu hv (hformU u) (hformT v)⟩

/-- Theorem 3.12 for the first level defined by the given compact types,
tangent representation and lowest-type cost. In a real reductive group
these are all irreducible compact types and their squared Vogan norms.
The proof requires no semisimplicity of the ambient Lie algebra. -/
theorem normalized_compact_deformation_and_firstLevel_transfer
    {KX X PX ι : Type*} [Group KX] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup PX] [Module ℂ PX]
    {FX : ι → Type*} [∀ l, AddCommGroup (FX l)] [∀ l, Module ℂ (FX l)]
    (types : ∀ l, Representation ℂ KX (FX l)) (kX : Representation ℂ KX X)
    (pX : Representation ℂ KX PX) (cost : ι → ℝ) (μX τX : ι)
    (hμX : IsLowest types kX cost μX) (hτX : Occurs (types τX) ((types μX).tprod pX))
    (HX : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ) (bottom : J zeroRay →ₗ[ℂ] X) (c : ℝ) (hcnz : c ≠ 0)
    (hbottomU : ∀ u : isotypic μ V.toRepresentation,
      bottom (q zeroRay ⟨u, hj zeroRay u⟩) ∈ isotypic (types μX) kX)
    (hbottomT : ∀ v : isotypic τ (κ zeroRay), bottom v ∈ isotypic (types τX) kX)
    (hformU : ∀ u : isotypic μ V.toRepresentation,
      (HX (bottom (q zeroRay ⟨u, hj zeroRay u⟩)) (bottom (q zeroRay ⟨u, hj zeroRay u⟩))).re =
        c * (H zeroRay (q zeroRay ⟨u, hj zeroRay u⟩) (q zeroRay ⟨u, hj zeroRay u⟩)).re)
    (hformT : ∀ v : isotypic τ (κ zeroRay),
      (HX (bottom v) (bottom v)).re = c * (H zeroRay v v).re) :
    (∃ v : isotypic τ (κ zeroRay), (H zeroRay v v).re < 0) ∧
      IndefiniteOn HX (firstLevel types kX pX cost) := by
  exact normalized_compact_deformation_and_subspace_transfer i δ V μ τ hm j H₀ hs₀ hp₀ hk₀ νK bE hIntegral₀
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ ρ constant Δ ha α hΔ a hα z he hD4
    κ σ hIr hc N q hSurj hOccurs hj hN hq H hs hl hH hAdj hpositiveU
    ω longOperator image νΩ derived parameter ζ direction hz split hsplit kernel B hBI hBm
    regular hr hr₀ complement factor localFactors
    HX (firstLevel types kX pX cost) bottom c hcnz
    (fun u ↦ isotypic_le_firstLevel types kX pX cost hμX (Or.inl rfl) (hbottomU u))
    (fun v ↦ isotypic_le_firstLevel types kX pX cost hμX (Or.inr hτX) (hbottomT v)) hformU hformT

/-- The residual deformation transfers through an actual tensor bottom
layer. Nondegeneracy on the specified spectator lowest-type subspace
supplies the required nonisotropic vector. -/
theorem normalized_compact_deformation_and_tensor_transfer
    {Z X : Type*} [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup X] [Module ℂ X]
    (s : Z →ₗ⋆[ℂ] Z →ₗ[ℂ] ℂ) (hss : s.IsSymm)
    (Z₀ : Submodule ℂ Z) (hZ₀ : Z₀ ≠ ⊥) (hns : (s.domRestrict₁₂ Z₀ Z₀).Nondegenerate)
    (HX : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ) (S : Submodule ℂ X)
    (bottom : (J zeroRay ⊗[ℂ] Z) →ₗ[ℂ] X) (c : ℝ) (hcnz : c ≠ 0)
    (hbottomU : ∀ u : isotypic μ V.toRepresentation, ∀ w ∈ Z₀,
      bottom (q zeroRay ⟨u, hj zeroRay u⟩ ⊗ₜ[ℂ] w) ∈ S)
    (hbottomT : ∀ v : isotypic τ (κ zeroRay), ∀ w ∈ Z₀, bottom (v.val ⊗ₜ[ℂ] w) ∈ S)
    (hformU : ∀ u : isotypic μ V.toRepresentation, ∀ w ∈ Z₀,
      (HX (bottom (q zeroRay ⟨u, hj zeroRay u⟩ ⊗ₜ[ℂ] w))
        (bottom (q zeroRay ⟨u, hj zeroRay u⟩ ⊗ₜ[ℂ] w))).re =
        c * (H zeroRay (q zeroRay ⟨u, hj zeroRay u⟩) (q zeroRay ⟨u, hj zeroRay u⟩) * s w w).re)
    (hformT : ∀ v : isotypic τ (κ zeroRay), ∀ w ∈ Z₀,
      (HX (bottom (v.val ⊗ₜ[ℂ] w)) (bottom (v.val ⊗ₜ[ℂ] w))).re =
        c * (H zeroRay v v * s w w).re) :
    (∃ v : isotypic τ (κ zeroRay), (H zeroRay v v).re < 0) ∧ IndefiniteOn HX S := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := normalized_compact_deformation_witnesses
    i δ V μ τ hm j H₀ hs₀ hp₀ hk₀ νK bE hIntegral₀
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ ρ constant Δ ha α hΔ a hα z he hD4
    κ σ hIr hc N q hSurj hOccurs hj hN hq H hs hl hH hAdj hpositiveU
    ω longOperator image νΩ derived parameter ζ direction hz split hsplit kernel B hBI hBm
    regular hr hr₀ complement factor localFactors
  let lowestMap : isotypic μ V.toRepresentation →ₗ[ℂ] J zeroRay :=
    (q zeroRay).toLinearMap.comp
      ((isotypic μ V.toRepresentation).subtype.codRestrict (N zeroRay).toSubmodule (hj zeroRay))
  refine ⟨⟨v, hv⟩, indefiniteOn_of_tensor_bottom_layer_comparison
    (H zeroRay) s hss Z₀ hZ₀ hns HX lowestMap.range (isotypic τ (κ zeroRay)) S
    bottom c hcnz ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rintro x ⟨y, rfl⟩ w hw
    exact hbottomU y w hw
  · intro x hx w hw
    exact hbottomT ⟨x, hx⟩ w hw
  · rintro x ⟨y, rfl⟩ w hw
    exact hformU y w hw
  · intro x hx w hw
    exact hformT ⟨x, hx⟩ w hw
  · exact ⟨lowestMap u, ⟨u, rfl⟩, hu⟩
  · exact ⟨v, v.property, hv⟩

/-- The Cartan-pair formulation of Theorem 3.12 follows from the general
subspace transfer. Theorem 2.3 remains an external comparison input. -/
theorem normalized_compact_deformation_and_transfer
    {A₀ g₁ : Type w} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁]
    [LieAlgebra.IsSemisimple ℝ g₁]
    {P : CartanPair A₀ g₁} [RX : P.pairCoordinates.Presentation] (X : HC.{w} RX.pair) (D : CompactWeightData P)
    (HX : ABPTV.InvariantHermitianForm (P := P) RX X) (μX τX : CompactType A₀)
    (hμX : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) RX X).coaction μX) (hτX : D.IsNeighbor μX τX)
    (bottom : J zeroRay →ₗ[ℂ] X.obj.V) (c : ℝ) (hcnz : c ≠ 0)
    (hbottomU : ∀ v : isotypic μ V.toRepresentation,
      bottom (q zeroRay ⟨v, hj zeroRay v⟩) ∈ μX.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) RX X).coaction)
    (hbottomT : ∀ v : isotypic τ (κ zeroRay), bottom v ∈ τX.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) RX X).coaction)
    (hformU : ∀ v : isotypic μ V.toRepresentation,
      (HX.toForm (bottom (q zeroRay ⟨v, hj zeroRay v⟩))
        (bottom (q zeroRay ⟨v, hj zeroRay v⟩))).re =
          c * (H zeroRay (q zeroRay ⟨v, hj zeroRay v⟩) (q zeroRay ⟨v, hj zeroRay v⟩)).re)
    (hformT : ∀ v : isotypic τ (κ zeroRay),
      (HX.toForm (bottom v) (bottom v)).re = c * (H zeroRay v v).re) :
    (∃ v : isotypic τ (κ zeroRay), (H zeroRay v v).re < 0) ∧
      IndefiniteOn HX.toForm (ABPTV.firstLevel RX D X) := by
  exact normalized_compact_deformation_and_subspace_transfer i δ V μ τ hm j H₀ hs₀ hp₀ hk₀ νK bE hIntegral₀
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ ρ constant Δ ha α hΔ a hα z he hD4
    κ σ hIr hc N q hSurj hOccurs hj hN hq H hs hl hH hAdj hpositiveU
    ω longOperator image νΩ derived parameter ζ direction hz split hsplit kernel B hBI hBm
    regular hr hr₀ complement factor localFactors
    HX.toForm (ABPTV.firstLevel RX D X) bottom c hcnz
    (fun u ↦ ABPTV.isotypic_le_firstLevel RX X D hμX (Or.inl rfl) (hbottomU u))
    (fun v ↦ ABPTV.isotypic_le_firstLevel RX X D hμX (Or.inr hτX) (hbottomT v)) hformU hformT

section Theorem23

variable {A₀ B₁ g₁ : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [LieAlgebra.IsSemisimple ℝ g₁]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  {P : CartanPair A₀ g₁} [RX : P.pairCoordinates.Presentation] {X : HC.{v} RX.pair} {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B₁} [Q.ambientPair.Presentation] {C₁ : BottomLayerCartan D Q}
  (I : ABPTV.BottomLayerInput C₁ X)

/-- Theorem 3.12 with ambient transfer from Theorem 2.3. The two slice
maps identify the residual types inside the selected Levi module, for
example by tensoring with a fixed spectator lowest-type vector. Their
common scale concerns only the form on the Levi. -/
theorem normalized_compact_deformation_and_transfer_of_theorem23
    (HX : ABPTV.InvariantHermitianForm (P := P) RX X) (hHX : HX.Nondegenerate)
    (b : (I.selectedLevi (ABPTV.theorem23 P)).LeviForm) (hb : b.toForm.Nondegenerate)
    (T : LeviCompactType B₁) (τX : CompactType A₀) (shift : C₁.Weight)
    (hT : T.Occurs (I.selectedLevi (ABPTV.theorem23 P)).inducing.coaction)
    (hTweight : C₁.IsLeviHighestWeight T ((I.selectedLevi (ABPTV.theorem23 P)).lowestWeight + shift))
    (hdom : C₁.compactDominant (I.weight + shift))
    (hτweight : D.IsHighestWeight τX (I.weight + shift)) (hτX : D.IsNeighbor I.lowestType τX)
    (lowestSlice : isotypic μ V.toRepresentation →ₗ[ℂ] (I.selectedLevi (ABPTV.theorem23 P)).lowestType.isotypic (I.selectedLevi (ABPTV.theorem23 P)).inducing.coaction)
    (targetSlice : isotypic τ (κ zeroRay) →ₗ[ℂ] T.isotypic (I.selectedLevi (ABPTV.theorem23 P)).inducing.coaction)
    (scale : ℝ) (hscale : scale ≠ 0)
    (lowestForm : ∀ u : isotypic μ V.toRepresentation,
      (b.toForm (lowestSlice u) (lowestSlice u)).re =
        scale * (H zeroRay (q zeroRay ⟨u, hj zeroRay u⟩) (q zeroRay ⟨u, hj zeroRay u⟩)).re)
    (targetForm : ∀ v : isotypic τ (κ zeroRay),
      (b.toForm (targetSlice v) (targetSlice v)).re = scale * (H zeroRay v v).re) :
    (∃ v : isotypic τ (κ zeroRay), (H zeroRay v v).re < 0) ∧
      IndefiniteOn HX.toForm (ABPTV.firstLevel RX D X) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := normalized_compact_deformation_witnesses
    i δ V μ τ hm j H₀ hs₀ hp₀ hk₀ νK bE hIntegral₀
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ ρ constant Δ ha α hΔ a hα z he hD4
    κ σ hIr hc N q hSurj hOccurs hj hN hq H hs hl hH hAdj hpositiveU
    ω longOperator image νΩ derived parameter ζ direction hz split hsplit kernel B hBI hBm
    regular hr hr₀ complement factor localFactors
  refine ⟨⟨v, hv⟩, I.first_level_indefinite (ABPTV.theorem23 P) HX hHX b hb T τX shift hT hTweight
    hdom hτweight hτX (lowestSlice u) (targetSlice v) ?_⟩
  rw [lowestForm, targetForm, mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hscale) (mul_neg_of_pos_of_neg hu hv)

end Theorem23

section ProductLevi

variable {A₀ B₁ g₁ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [LieAlgebra.IsSemisimple ℝ g₁]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  {P : CartanPair A₀ g₁} [RX : P.pairCoordinates.Presentation] {X : HC.{u} RX.pair} {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B₁} [Q.ambientPair.Presentation] {C₁ : BottomLayerCartan D Q}
  (I : ABPTV.BottomLayerInput C₁ X)

variable {Ares Au gres gu Ku : Type u}
  [CommRing Ares] [HopfAlgebra ℝ Ares] [CommRing Au] [HopfAlgebra ℝ Au]
  [LieRing gres] [LieAlgebra ℂ gres] [LieRing gu] [LieAlgebra ℂ gu]
  {Pres : GKCoordinates (ℂ ⊗[ℝ] Ares) gres} [Pres.Presentation] {Pu : GKCoordinates (ℂ ⊗[ℝ] Au) gu} [Pu.Presentation]
  [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K] [BorelSpace K]
  [Group Ku] [TopologicalSpace Ku] [IsTopologicalGroup Ku] [T2Space Ku] [CompactSpace Ku]
  [MeasurableSpace Ku] [BorelSpace Ku]

omit kernel B hBI hBm hr hr₀ complement factor localFactors in
/-- Theorem 3.12 for the prescribed product decomposition of the selected
Levi. The standard operators give the residual negative vector. The product
isomorphism supplies the two Levi vectors, and Theorem 2.3 transfers their signs. -/
theorem normalized_compact_deformation_and_transfer_of_levi_product
    {U : Type*} [AddCommGroup U] [Module ℂ U] (η : Representation ℂ K U)
    (Bstd : ℂ → ℂ → V.toRepresentation.IntertwiningMap η)
    (evaluation : (τ.IntertwiningMap η) →ₗ[ℂ] N₀) (hEval : Function.Injective evaluation)
    (Bkernel : ℝ → (τ.IntertwiningMap V.toRepresentation) → Ω → N₀)
    (hIntegralB : ∀ (v : ℂ) (s : ℝ), 0 < s → ∀ f, evaluation ((Bstd v s).comp f) =
      ∫ n, Complex.exp ((parameter + (s : ℂ) • ζ + v • direction) (split n)) • Bkernel s f n ∂νΩ)
    (hMeromorphicB : ∀ v f, MeromorphicOn (fun s ↦ evaluation ((Bstd v s).comp f)) Set.univ)
    (hRegularB : ∀ (t : Ray) f, ContinuousAt
      (fun s ↦ evaluation ((Bstd (t.val : ℂ) s).comp f)) regular)
    (C : Ray → η.IntertwiningMap ω)
    (hA : ∀ t, longOperator t = (C t).comp (Bstd (t.val : ℂ) regular))
    (rankOne : ∀ t, StandardIntertwinerFactorization (C t))
    (hD5 : ∀ t, letI := (rankOne t).space_add; letI := (rankOne t).space_module
      ∀ j, Function.Injective (IntertwiningMap.llcomp τ _ _ ((rankOne t).factor j)))
    (HX : ABPTV.InvariantHermitianForm (P := P) RX X) (hHX : HX.Nondegenerate)
    (b : (I.selectedLevi (ABPTV.theorem23 P)).LeviForm) (hb : b.toForm.Nondegenerate)
    {γres : PairConjugation Pres} {γu : PairConjugation Pu}
    (Jres : Representations.{u} Pres) (Ju : Representations.{u} Pu)
    (PZ : LeviProductPresentation (Q.leviPairConjugation C₁.realAdjoint)
      γres γu (I.selectedLevi (ABPTV.theorem23 P)).inducing Jres Ju)
    (hJres : Jres.IsIrreducible) (hJresAdm : HasFiniteMultiplicities Jres.coaction)
    (hJu : Ju.IsIrreducible)
    (εres : K →* WithConv ((ℂ ⊗[ℝ] Ares) →ₐ[ℂ] ℂ))
    (hsepRes : SeparatingPointFamily fun k ↦ (εres k).ofConv)
    (hcRes : ∀ a, Continuous fun k ↦ (εres k).ofConv a)
    (hrealRes : ∀ k, γres.coordinate.point (εres k) = εres k)
    (εu : Ku →* WithConv ((ℂ ⊗[ℝ] Au) →ₐ[ℂ] ℂ))
    (hsepU : SeparatingPointFamily fun k ↦ (εu k).ofConv)
    (hcU : ∀ a, Continuous fun k ↦ (εu k).ofConv a)
    (hrealU : ∀ k, γu.coordinate.point (εu k) = εu k)
    (residual : (κ zeroRay).Equiv ((pointRepresentation Jres.coaction).comp εres))
    (residualLie : gres ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g₀))
    (hresLie : ∀ z x, Jres.action z (residual x) = residual (σ zeroRay (residualLie z) x))
    (hresConj : ∀ z, residualLie (γres.lie z) = complexificationConjugation g₀ (residualLie z))
    (μres τres : CompactType Ares) (σu : CompactType Au) (hσu : σu.Occurs Ju.coaction)
    (lowestType : μ.Equiv ((pointRepresentation μres.action).comp εres))
    (detectingType : τ.Equiv ((pointRepresentation τres.action).comp εres))
    (μprod τprod : CompactType (Ares ⊗[ℝ] Au))
    (hμprod : SectionFour.IsRationalProductCompactType μres σu μprod)
    (hτprod : SectionFour.IsRationalProductCompactType τres σu τprod)
    (lowestProduct : letI : TauCeti.Comodule ℂ B₁ (Fin (I.selectedLevi (ABPTV.theorem23 P)).lowestType.dim → ℂ) :=
        (I.selectedLevi (ABPTV.theorem23 P)).lowestType.action
      letI : TauCeti.Comodule ℂ B₁ (Fin μprod.dim → ℂ) :=
        (productLeviCompactType PZ.coordinates μprod).action
      TauCeti.Comodule.Hom ℂ B₁ (Fin (I.selectedLevi (ABPTV.theorem23 P)).lowestType.dim → ℂ) (Fin μprod.dim → ℂ))
    (hlowestProduct : letI : TauCeti.Comodule ℂ B₁ (Fin (I.selectedLevi (ABPTV.theorem23 P)).lowestType.dim → ℂ) :=
        (I.selectedLevi (ABPTV.theorem23 P)).lowestType.action
      letI : TauCeti.Comodule ℂ B₁ (Fin μprod.dim → ℂ) :=
        (productLeviCompactType PZ.coordinates μprod).action
      Function.Surjective lowestProduct)
    (τX : CompactType A₀) (shift : C₁.Weight)
    (hTweight : C₁.IsLeviHighestWeight (productLeviCompactType PZ.coordinates τprod)
      ((I.selectedLevi (ABPTV.theorem23 P)).lowestWeight + shift))
    (hdom : C₁.compactDominant (I.weight + shift))
    (hτweight : D.IsHighestWeight τX (I.weight + shift)) (hτX : D.IsNeighbor I.lowestType τX) :
    (∃ v : isotypic τ (κ zeroRay), (H zeroRay v v).re < 0) ∧
      IndefiniteOn HX.toForm (ABPTV.firstLevel RX D X) := by
  have hB (t : Ray) : IntertwiningMap.llcomp τ _ _ (Bstd (t.val : ℂ) regular) =
      IntertwiningMap.llcomp τ _ _ (Bstd ((zeroRay).val : ℂ) regular) :=
    standardIntertwiner_on_multiplicity_constant_of_central_integral τ V.toRepresentation η
      evaluation hEval νΩ derived parameter ζ direction hz split hsplit
      Bkernel Bstd hIntegralB hMeromorphicB (t.val : ℂ) regular (hRegularB t) (hRegularB zeroRay)
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := normalized_compact_deformation_witnesses_of_standard_factorization
    i δ V μ τ hm j H₀ hs₀ hp₀ hk₀ νK bE hIntegral₀
    bμ hsμ hpμ hiμ bτ hsτ hpτ hiτ ρ constant Δ ha α hΔ a hα z he hD4
    κ σ hIr hc N q hSurj hOccurs hj hN hq H hs hl hH hAdj hpositiveU
    ω longOperator image η (fun t ↦ Bstd (t.val : ℂ) regular) C hA hB rankOne hD5
  let x := q zeroRay ⟨u, hj zeroRay u⟩
  have hx : x ∈ isotypic μ (κ zeroRay) :=
    intertwiner_mem_isotypic μ (q zeroRay)
      (lowest_lift_mem_isotypic μ V.toRepresentation (N zeroRay) (hj zeroRay) u)
  have hxres : residual x ∈ μres.isotypic Jres.coaction := by
    rw [compactType_isotypic_eq_point_isotypic εres hsepRes, isotypic_source_equiv_eq lowestType]
    exact intertwiner_mem_isotypic μ residual.toIntertwiningMap hx
  have hvres : residual v ∈ τres.isotypic Jres.coaction := by
    rw [compactType_isotypic_eq_point_isotypic εres hsepRes, isotypic_source_equiv_eq detectingType]
    exact intertwiner_mem_isotypic τ residual.toIntertwiningMap v.property
  let h₀ : Jres.InvariantHermitianForm γres :=
    { toForm := ((H zeroRay).compl₂ residual.symm.toLinearEquiv.toLinearMap).comp
        residual.symm.toLinearEquiv.toLinearMap
      hermitian := ⟨fun x y ↦ (hs zeroRay).eq (residual.symm x) (residual.symm y)⟩
      lieInvariant := by
        intro z x y
        obtain ⟨x, rfl⟩ := residual.surjective x
        obtain ⟨y, rfl⟩ := residual.surjective y
        change H zeroRay (residual.symm (Jres.action z (residual x))) (residual.symm (residual y)) =
          H zeroRay (residual.symm (residual x))
            (residual.symm (-Jres.action (γres.lie z) (residual y)))
        rw [hresLie, hresLie, hresConj, map_neg]
        simp only [Representation.Equiv.symm_apply_apply]
        simpa only [complexEnvelopingAdjoint_ι, map_neg, LinearMap.neg_apply, lift_ι_apply] using
          hAdj zeroRay (ι ℂ (residualLie z)) x y
      compactInvariant := by
        apply hermitian_at_complexPoints_of_fixedPoints γres.coordinate Jres.coaction _
          (fun k ↦ εres k) hsepRes hrealRes
        intro k x y
        obtain ⟨x, rfl⟩ := residual.surjective x
        obtain ⟨y, rfl⟩ := residual.surjective y
        have hK (z : J zeroRay) :
            atPoint (εres k).ofConv Jres.coaction (residual z) = residual (κ zeroRay k z) :=
          (residual.toIntertwiningMap.isIntertwining _ _ k z).symm
        change H zeroRay (residual.symm (atPoint (εres k).ofConv Jres.coaction (residual x)))
          (residual.symm (atPoint (εres k).ofConv Jres.coaction (residual y))) =
            H zeroRay (residual.symm (residual x)) (residual.symm (residual y))
        simpa only [hK, Representation.Equiv.symm_apply_apply] using hH zeroRay k x y }
  have hresidual (x y : J zeroRay) :
      h₀.toForm (residual x) (residual y) = H zeroRay x y := by
    change H zeroRay (residual.symm (residual x)) (residual.symm (residual y)) = _
    rw [Representation.Equiv.symm_apply_apply, Representation.Equiv.symm_apply_apply]
  have hh₀ : h₀.toForm ≠ 0 := by
    intro hz
    apply (ne_of_lt hv)
    rw [← hresidual, hz]
    rfl
  have hbnz : b.toForm ≠ 0 := by
    intro hz
    letI := (I.selectedLevi (ABPTV.theorem23 P)).irreducible.1
    obtain ⟨z, hz₀⟩ := exists_ne (0 : (I.selectedLevi (ABPTV.theorem23 P)).inducing.V)
    exact hz₀ (hb.1 z (fun y ↦ by rw [hz]; rfl))
  obtain ⟨w, _, c, hc, hform, htype⟩ := PZ.spectator_slice b hbnz hJres hJresAdm hJu
    εres hsepRes hcRes hrealRes εu hsepU hcU hrealU h₀ hh₀ σu hσu
  let T := productLeviCompactType PZ.coordinates τprod
  let xZ : (I.selectedLevi (ABPTV.theorem23 P)).lowestType.isotypic (I.selectedLevi (ABPTV.theorem23 P)).inducing.coaction :=
    ⟨PZ.tensorMap (residual x ⊗ₜ[ℂ] w), leviCompactType_isotypic_le_of_type_surjection
      (I.selectedLevi (ABPTV.theorem23 P)).lowestType (productLeviCompactType PZ.coordinates μprod)
      (I.selectedLevi (ABPTV.theorem23 P)).inducing lowestProduct hlowestProduct (htype μres μprod hμprod _ hxres)⟩
  let vZ : T.isotypic (I.selectedLevi (ABPTV.theorem23 P)).inducing.coaction :=
    ⟨PZ.tensorMap (residual v ⊗ₜ[ℂ] w), htype τres τprod hτprod _ hvres⟩
  have hdiag (y : J zeroRay) :
      (b.toForm (PZ.tensorMap (residual y ⊗ₜ[ℂ] w)) (PZ.tensorMap (residual y ⊗ₜ[ℂ] w))).re =
        c * (H zeroRay y y).re := by
    rw [hform, hresidual]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hvZ : (vZ : (I.selectedLevi (ABPTV.theorem23 P)).inducing.V) ≠ 0 := by
    intro hz
    have hd := hdiag v
    change (b.toForm vZ vZ).re = c * (H zeroRay v v).re at hd
    simp only [hz, map_zero, Complex.zero_re] at hd
    exact (mul_ne_zero hc (ne_of_lt hv)) hd.symm
  have hT := SectionFour.leviType_occurs_of_mem_isotypic T
    (I.selectedLevi (ABPTV.theorem23 P)).inducing.coaction vZ.property hvZ
  refine ⟨⟨v, hv⟩, I.first_level_indefinite (ABPTV.theorem23 P) HX hHX b hb T τX shift hT
    hTweight hdom hτweight hτX xZ vZ ?_⟩
  change (b.toForm (PZ.tensorMap (residual x ⊗ₜ[ℂ] w)) _).re *
    (b.toForm (PZ.tensorMap (residual v ⊗ₜ[ℂ] w)) _).re < 0
  rw [hdiag, hdiag, mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hc) (mul_neg_of_pos_of_neg hu hv)

end ProductLevi

end NormalizedData
end ClassicalFPP.SectionThree
