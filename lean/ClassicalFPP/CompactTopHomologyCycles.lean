import ClassicalFPP.CompactTopLieHomology

set_option maxHeartbeats 300000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


noncomputable section

open CategoryTheory Limits TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {B W U ι : Type*} [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup U] [Module ℂ U]
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U)
  (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
  (hB : AlgebraicPointsSeparate B)
  (hg : ∀ (p : B →ₐ[ℂ] ℂ) x y, atPoint p c (b x y) = b (atPoint p c x) (atPoint p c y))
  (hf : ∀ (p : B →ₐ[ℂ] ℂ) x u, atPoint p d (ρ x u) = ρ (atPoint p c x) (atPoint p d u))
  (hsk : ∀ x y, b y x = -b x y)
  (hρ : ∀ x y u, ρ x (ρ y u) = ρ (b x y) u + ρ y (ρ x u))
  (hb : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))

local instance topHomologyCyclesExteriorAddCommGroup {E : Type*} [AddCommGroup E] [Module ℂ E] (n : ℕ) :
    AddCommGroup (Chains W E n) := TensorProduct.addCommGroup

local notation "K" => compactAbsoluteChainComplex c d ρ b hB hg hf hsk hρ hb
local notation "cI" => actionInvariantComodule c d ρ hB hf
local notation "cZ" => topCycleComodule c d ρ hB hf b hg hsk

variable (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))
  (htrace : ∀ x, LinearMap.trace ℂ W (b x) = 0)

/-- The established top-homology isomorphism retains the complete original
determinant representative, including degree zero. -/
theorem compactTopHomologyIso_cycle {m : ℕ} (hm : Module.finrank ℂ W = m) :
    letI := rationalChainComodule c (cI) m
    ∀ q : Chains W (actionInvariantSubmodule ρ) m,
      ∃ ξ : (K).cycles m,
        (compactTopHomologyIso c d ρ b hB hg hf hsk hρ hb D hD i₀ h₀ htrace hm).hom
            ((CompactHecke.coinvariantRelations B _).mkQ q) = (K).homologyπ m ξ ∧
          (K).iCycles m ξ = compactAbsoluteChainProjection c d m (invariantChainInclusion ρ m q) := by
  letI := rationalChainComodule c (cI) m
  letI := rationalChainComodule c d m
  letI := rationalChainComodule c d (m - 1)
  letI := (cZ) m
  intro q
  let F : Hom ℂ B (Chains W U m) (Chains W U (m - 1)) :=
    ⟨topDegreeBoundary ρ b m, topDegreeBoundary_colinear c d ρ hB hf b hg hsk m⟩
  let e₁ := compactTopDegreeCyclesEquiv c d ρ hB hf b hg hsk htrace hm
  let e₂ := CompactHecke.coinvariantKernelEquiv D hD i₀ h₀ F
  let S := (K).sc' (m + 1) m (m - 1)
  have hout : S.g.hom = CompactHecke.coinvariantMap F := by
    change ((K).d m (m - 1)).hom = _
    cases m with
    | zero =>
      have hz : (K).d 0 0 = 0 := (K).shape 0 0 (by decide)
      apply LinearMap.ext
      intro z
      obtain ⟨v, rfl⟩ := (CompactHecke.coinvariantRelations B (Chains W U 0)).mkQ_surjective z
      rw [hz]
      exact (map_zero (compactAbsoluteChainProjection c d 0)).symm
    | succ n =>
      change ((K).d (n + 1) n).hom = _
      simp only [compactAbsoluteChainComplex, ChainComplex.of_d]
      rfl
  let e₃ := LinearEquiv.ofEq _ _ (congrArg LinearMap.ker hout.symm)
  have hzero : IsZero ((K).X (m + 1)) :=
    compactAbsoluteChain_isZero_above_dim c d ρ b hB hg hf hsk hρ hb (m + 1) (by omega)
  have hS : S.f = 0 := hzero.eq_of_src _ _
  let eS := (K).isoSc' (m + 1) m (m - 1) (by simp) (by cases m <;> simp)
  have he : compactTopHomologyIso c d ρ b hB hg hf hsk hρ hb D hD i₀ h₀ htrace hm =
      ((e₁.trans e₂).trans e₃).toModuleIso ≪≫ S.moduleCatCyclesIso.symm ≪≫
        S.asIsoHomologyπ hS ≪≫ (ShortComplex.homologyMapIso eS).symm := rfl
  let qk := e₃ (e₂ (e₁ ((CompactHecke.coinvariantRelations B _).mkQ q)))
  let zS := S.moduleCatCyclesIso.inv qk
  let zC := ((K).cyclesIsoSc' (m + 1) m (m - 1) (by simp) (by cases m <;> simp)).inv zS
  refine ⟨zC, ?_, ?_⟩
  · rw [he]
    change ShortComplex.homologyMap eS.inv (S.homologyπ zS) = (K).homologyπ m zC
    exact congrArg (fun f ↦ f zS)
      ((K).π_homologyIsoSc'_inv (m + 1) m (m - 1) (by simp) (by cases m <;> simp))
  · have h₁ : (K).iCycles m zC = S.iCycles zS :=
      congrArg (fun f ↦ f zS)
        ((K).cyclesIsoSc'_inv_iCycles (m + 1) m (m - 1) (by simp) (by cases m <;> simp))
    have h₂ : S.iCycles zS = qk.val :=
      congrArg (fun f ↦ f qk) S.moduleCatCyclesIso_inv_iCycles
    exact h₁.trans (h₂.trans (by rfl))

/-- Every COMPLETE top cycle has the determinant-invariant representative
specified by the inverse of the ORIGINAL top-homology isomorphism. -/
theorem compactTopHomologyIso_inv_cycle {m : ℕ} (hm : Module.finrank ℂ W = m) :
    letI := rationalChainComodule c (cI) m
    ∀ ξ : (K).cycles m,
      ∃ q : Chains W (actionInvariantSubmodule ρ) m,
        (compactTopHomologyIso c d ρ b hB hg hf hsk hρ hb D hD i₀ h₀ htrace hm).inv
            ((K).homologyπ m ξ) = (CompactHecke.coinvariantRelations B _).mkQ q ∧
          (K).iCycles m ξ = compactAbsoluteChainProjection c d m (invariantChainInclusion ρ m q) := by
  letI := rationalChainComodule c (cI) m
  intro ξ
  let E := compactTopHomologyIso c d ρ b hB hg hf hsk hρ hb D hD i₀ h₀ htrace hm
  obtain ⟨q, hq⟩ := (CompactHecke.coinvariantRelations B
    (Chains W (actionInvariantSubmodule ρ) m)).mkQ_surjective (E.inv ((K).homologyπ m ξ))
  obtain ⟨ξ', hclass, hrep⟩ :=
    compactTopHomologyIso_cycle c d ρ b hB hg hf hsk hρ hb D hD i₀ h₀ htrace hm q
  have hreturn : E.hom (E.inv ((K).homologyπ m ξ)) = (K).homologyπ m ξ :=
    congrArg (fun f ↦ f ((K).homologyπ m ξ)) E.inv_hom_id
  have hπ : (K).homologyπ m ξ' = (K).homologyπ m ξ :=
    hclass.symm.trans ((congrArg E.hom hq).trans hreturn)
  have hzero : IsZero ((K).X (m + 1)) :=
    compactAbsoluteChain_isZero_above_dim c d ρ b hB hg hf hsk hρ hb (m + 1) (by omega)
  have hboundary : ((K).sc m).f = 0 := by
    change (K).d ((ComplexShape.down ℕ).prev m) m = 0
    rw [ChainComplex.prev]
    exact hzero.eq_of_src _ _
  letI : IsIso ((K).homologyπ m) :=
    ((K).sc m).isIso_homologyπ hboundary
  have hξ : ξ' = ξ :=
    (ModuleCat.mono_iff_injective ((K).homologyπ m)).mp inferInstance hπ
  exact ⟨q, hq.symm, hξ ▸ hrep⟩


end ClassicalFPP.LieCochain

