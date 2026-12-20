import ClassicalFPP.DeterminantChainContraction
import ClassicalFPP.CompactExteriorCoinvariantDuality
import ClassicalFPP.CoinvariantQuotient
import ClassicalFPP.RationalRelativeChain
import ClassicalFPP.RationalTensorMaps

noncomputable section

open scoped TensorProduct
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.CompactHecke

namespace ClassicalFPP.LieCochain

variable {B W U ι : Type*} [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup U] [Module ℂ U]
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U) (hB : AlgebraicPointsSeparate B)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

local notation "Ext[" j "]" => ⋀[ℂ]^j W
local notation "Det[" m "]" => Module.Dual ℂ (⋀[ℂ]^m W)

local instance compactDeterminantInnerGroup (j m : ℕ) : AddCommGroup (Ext[j] ⊗[ℂ] Det[m]) :=
  TensorProduct.addCommGroup

local instance compactDeterminantChainGroup {E : Type*} [AddCommGroup E] [Module ℂ E] (j : ℕ) :
    AddCommGroup (Chains W E j) := TensorProduct.addCommGroup

local notation "Assoc[" j "," m "]" => LinearEquiv.symm (TensorProduct.assoc ℂ (Ext[j]) (Det[m]) U)
local notation "cDet[" m "]" => exteriorPowerDualComodule c hB m
local notation "cExt[" j "]" => exteriorPowerComodule c j

/-- The rational coefficient coaction after tensoring with the dual determinant line. -/
abbrev determinantCoefficientComodule (m : ℕ) : TauCeti.Comodule ℂ B (Det[m] ⊗[ℂ] U) :=
  letI := cDet[m]
  letI := d
  tensor ℂ B (Det[m]) U

local notation "cU[" m "]" => determinantCoefficientComodule c d hB m
local notation "cCh[" j "," m "]" => rationalChainComodule c (cU[m]) j

/-- The exterior chain term with dual determinant coefficient, modulo rational compact relations. -/
abbrev CompactDeterminantChains (m j : ℕ) :=
  letI := cCh[j, m]
  RationalCoinvariants (C := B) (V := Chains W (Det[m] ⊗[ℂ] U) j)

private def contractionThroughDual {j k : ℕ} (hm : Module.finrank ℂ W = j + k) :
    Chains W (Det[j + k] ⊗[ℂ] U) j →ₗ[ℂ] Cochain W U k :=
  (exteriorPower.alternatingMapLinearEquiv (R := ℂ) (M := W) (N := U) (n := k)).symm.toLinearMap.comp
    ((dualTensorHom ℂ (Ext[k]) U).comp
      ((TensorProduct.congr (exteriorDeterminantDuality hm) (LinearEquiv.refl ℂ U)).toLinearMap.comp
        (Assoc[j, j + k]).toLinearMap))

private theorem contractionThroughDual_eq {j k : ℕ} (hm : Module.finrank ℂ W = j + k) :
    contractionThroughDual (U := U) hm = determinantChainContraction (j + k) j k := by
  apply TensorProduct.ext'
  intro x z
  let F := (contractionThroughDual (U := U) hm).comp (TensorProduct.mk ℂ (Ext[j]) (Det[j + k] ⊗[ℂ] U) x)
  let G := (determinantChainContraction (j + k) j k).comp (TensorProduct.mk ℂ (Ext[j]) (Det[j + k] ⊗[ℂ] U) x)
  suffices F = G from LinearMap.congr_fun this z
  apply TensorProduct.ext'
  intro ω u
  apply AlternatingMap.ext
  intro v
  simp only [F, G, contractionThroughDual, LinearMap.comp_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    exteriorPower.alternatingMapLinearEquiv_symm_apply, LinearMap.compAlternatingMap_apply]
  rw [dualTensorHom_apply, exteriorDeterminantDuality_tmul, determinantChainContraction_apply]

private def determinantChainReassociate (j k : ℕ) :
    letI := cCh[j, j + k]
    letI := exteriorDeterminantSource c hB j k
    letI := d
    letI := tensor ℂ B (Ext[j] ⊗[ℂ] Det[j + k]) U
    Hom ℂ B (Chains W (Det[j + k] ⊗[ℂ] U) j) ((Ext[j] ⊗[ℂ] Det[j + k]) ⊗[ℂ] U) := by
  letI := cExt[j]
  letI := cDet[j + k]
  letI := d
  exact tensorAssocInv

local notation "A" => determinantChainReassociate c d hB

/-- The exterior contraction on coinvariants is the complementary equivariant cochain map. -/
private def compactDeterminantCochainEquivInDegree {j k : ℕ} (hm : Module.finrank ℂ W = j + k) :
    letI := cCh[j, j + k]
    letI := cExt[k]
    letI := d
    RationalCoinvariants (C := B) (V := Chains W (Det[j + k] ⊗[ℂ] U) j) ≃ₗ[ℂ]
      Hom ℂ B (Ext[k]) U := by
  letI := cCh[j, j + k]
  letI := cExt[k]
  letI := d
  letI := exteriorDeterminantSource c hB j k
  letI := tensor ℂ B (Ext[j] ⊗[ℂ] Det[j + k]) U
  have hA : Function.Injective (A j k).toLinearMap := (Assoc[j, j + k]).injective
  exact (coinvariantEquivOfSurjective (A j k) (Assoc[j, j + k]).surjective
    ((LinearMap.ker_eq_bot.mpr hA).trans_le bot_le)).trans
    (exteriorCoinvariantHomEquiv c d hB D hD i₀ h₀ hm)

/-- The map on coinvariants evaluates by contracting an averaged representative. -/
private theorem compactDeterminantCochainEquivInDegree_mkQ {j k : ℕ} (hm : Module.finrank ℂ W = j + k)
    (z : Chains W (Det[j + k] ⊗[ℂ] U) j) :
    letI := cCh[j, j + k]
    letI := cExt[k]
    letI := d
    (compactDeterminantCochainEquivInDegree c d hB D hD i₀ h₀ hm
      ((coinvariantRelations B _).mkQ z)).toLinearMap.compAlternatingMap (exteriorPower.ιMulti ℂ k) =
      determinantChainContraction (j + k) j k (averageAtTrivial D hD i₀ z) := by
  let _ := cCh[j, j + k]
  let _ := cExt[k]
  let _ := d
  let _ := exteriorDeterminantSource c hB j k
  let _ := tensor ℂ B (Ext[j] ⊗[ℂ] Det[j + k]) U
  change (exteriorCoinvariantHomEquiv c d hB D hD i₀ h₀ hm
    ((coinvariantRelations B _).mkQ ((A j k).toLinearMap z))).toLinearMap.compAlternatingMap _ = _
  rw [exteriorCoinvariantHomEquiv_mkQ, ← map_averageAtTrivial D hD i₀ (A j k)]
  apply AlternatingMap.ext
  intro v
  rw [← exteriorPower.alternatingMapLinearEquiv_symm_apply]
  exact DFunLike.congr_fun (LinearMap.congr_fun (contractionThroughDual_eq hm) (averageAtTrivial D hD i₀ z)) v

/-- The complementary cochain equivalence with a fixed determinant degree. -/
def compactDeterminantCochainEquiv {m j k : ℕ} (hm : Module.finrank ℂ W = m) (h : j + k = m) :
    letI := cExt[k]
    letI := d
    CompactDeterminantChains c d hB m j ≃ₗ[ℂ] Hom ℂ B (Ext[k]) U := by
  cases h
  exact compactDeterminantCochainEquivInDegree c d hB D hD i₀ h₀ hm

/-- The complementary cochain is contraction after normalized rational averaging. -/
theorem compactDeterminantCochainEquiv_mkQ {m j k : ℕ}
    (hm : Module.finrank ℂ W = m) (h : j + k = m) (z : Chains W (Det[m] ⊗[ℂ] U) j) :
    letI := cCh[j, m]
    letI := cExt[k]
    letI := d
    (compactDeterminantCochainEquiv c d hB D hD i₀ h₀ hm h
      ((coinvariantRelations B _).mkQ z)).toLinearMap.compAlternatingMap (exteriorPower.ιMulti ℂ k) =
      determinantChainContraction m j k (averageAtTrivial D hD i₀ z) := by
  cases h
  exact compactDeterminantCochainEquivInDegree_mkQ c d hB D hD i₀ h₀ hm z

variable (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
  (hsk : ∀ x y, b y x = -b x y)

include hsk in
/-- The signed contraction identity on averaged representatives. Averaging commutes
with the chain boundary by rational equivariance. -/
theorem determinantChainContraction_average_boundary {m j k : ℕ}
    (hm : Module.finrank ℂ W = j + 1 + k)
    (τ : W →ₗ[ℂ] Module.End ℂ (Det[m] ⊗[ℂ] U))
    (hτ : ∀ x (ω : Det[m]) u,
      τ x (ω ⊗ₜ[ℂ] u) = ω ⊗ₜ[ℂ] ((ρ - determinantCoefficientAction (E := U) b) x u))
    (hg : ∀ (p : B →ₐ[ℂ] ℂ) x y, atPoint p c (b x y) = b (atPoint p c x) (atPoint p c y))
    (hf : ∀ (p : B →ₐ[ℂ] ℂ) x u,
      atPoint p (cU[m]) (τ x u) = τ (atPoint p c x) (atPoint p (cU[m]) u))
    (z : Chains W (Det[m] ⊗[ℂ] U) (j + 1)) :
    letI := cCh[j, m]
    letI := cCh[j + 1, m]
    determinantChainContraction m j (k + 1) (averageAtTrivial D hD i₀ (boundary τ b j z)) =
      (-1 : ℂ)^(j + 1) • differential ρ b k
        (determinantChainContraction m (j + 1) k (averageAtTrivial D hD i₀ z)) := by
  let _ := cCh[j, m]
  let _ := cCh[j + 1, m]
  let F : Hom ℂ B (Chains W (Det[m] ⊗[ℂ] U) (j + 1)) (Chains W (Det[m] ⊗[ℂ] U) j) :=
    ⟨boundary τ b j, exteriorBoundary_colinear c (cU[m]) τ b hB hg hf hsk j⟩
  rw [← show boundary τ b j (averageAtTrivial D hD i₀ z) =
    averageAtTrivial D hD i₀ (boundary τ b j z) from map_averageAtTrivial D hD i₀ F z]
  exact LinearMap.congr_fun (determinantChainContraction_boundary ρ b hsk hm τ hτ)
    (averageAtTrivial D hD i₀ z)

include hsk in
/-- In quotient coordinates the compact exterior boundary corresponds to the
cochain differential in complementary degree, with its chain-degree sign. -/
private theorem compactDeterminantCochain_boundary_mkQ {m j k : ℕ}
    (hm : Module.finrank ℂ W = m) (hj : j + 1 + k = m)
    (τ : W →ₗ[ℂ] Module.End ℂ (Det[m] ⊗[ℂ] U))
    (hτ : ∀ x (ω : Det[m]) u,
      τ x (ω ⊗ₜ[ℂ] u) = ω ⊗ₜ[ℂ] ((ρ - determinantCoefficientAction (E := U) b) x u))
    (hg : ∀ (p : B →ₐ[ℂ] ℂ) x y, atPoint p c (b x y) = b (atPoint p c x) (atPoint p c y))
    (hf : ∀ (p : B →ₐ[ℂ] ℂ) x u,
      atPoint p (cU[m]) (τ x u) = τ (atPoint p c x) (atPoint p (cU[m]) u))
    (z : Chains W (Det[m] ⊗[ℂ] U) (j + 1)) :
    letI := cCh[j, m]
    letI := cCh[j + 1, m]
    letI := cExt[k + 1]
    letI := cExt[k]
    letI := d
    (compactDeterminantCochainEquiv c d hB D hD i₀ h₀ hm (show j + (k + 1) = m by omega)
        ((coinvariantRelations B _).mkQ (boundary τ b j z))).toLinearMap.compAlternatingMap
        (exteriorPower.ιMulti ℂ (k + 1)) =
      (-1 : ℂ)^(j + 1) • differential ρ b k
        ((compactDeterminantCochainEquiv c d hB D hD i₀ h₀ hm hj
          ((coinvariantRelations B _).mkQ z)).toLinearMap.compAlternatingMap
            (exteriorPower.ιMulti ℂ k)) := by
  let _ := cCh[j, m]
  let _ := cCh[j + 1, m]
  let _ := cExt[k + 1]
  let _ := cExt[k]
  let _ := d
  rw [compactDeterminantCochainEquiv_mkQ, compactDeterminantCochainEquiv_mkQ]
  exact determinantChainContraction_average_boundary c d hB D hD i₀ ρ b hsk
    (hm.trans hj.symm) τ hτ hg hf z

include hsk in
/-- The rationally equivariant exterior boundary on determinant-twisted coinvariants. -/
def compactDeterminantBoundary {m : ℕ}
    (τ : W →ₗ[ℂ] Module.End ℂ (Det[m] ⊗[ℂ] U))
    (hg : ∀ (p : B →ₐ[ℂ] ℂ) x y, atPoint p c (b x y) = b (atPoint p c x) (atPoint p c y))
    (hf : ∀ (p : B →ₐ[ℂ] ℂ) x u,
      atPoint p (cU[m]) (τ x u) = τ (atPoint p c x) (atPoint p (cU[m]) u))
    (j : ℕ) : CompactDeterminantChains c d hB m (j + 1) →ₗ[ℂ] CompactDeterminantChains c d hB m j := by
  letI := cCh[j, m]
  letI := cCh[j + 1, m]
  exact coinvariantMap ⟨boundary τ b j, exteriorBoundary_colinear c (cU[m]) τ b hB hg hf hsk j⟩

include hsk in
/-- Complementary contraction carries the boundary on determinant-twisted coinvariants
to the signed coboundary on equivariant cochains. -/
theorem compactDeterminantCochain_boundary {m j k : ℕ}
    (hm : Module.finrank ℂ W = m) (hj : j + 1 + k = m)
    (τ : W →ₗ[ℂ] Module.End ℂ (Det[m] ⊗[ℂ] U))
    (hτ : ∀ x (ω : Det[m]) u,
      τ x (ω ⊗ₜ[ℂ] u) = ω ⊗ₜ[ℂ] ((ρ - determinantCoefficientAction (E := U) b) x u))
    (hg : ∀ (p : B →ₐ[ℂ] ℂ) x y, atPoint p c (b x y) = b (atPoint p c x) (atPoint p c y))
    (hf : ∀ (p : B →ₐ[ℂ] ℂ) x u,
      atPoint p (cU[m]) (τ x u) = τ (atPoint p c x) (atPoint p (cU[m]) u))
    (x : letI := cCh[j + 1, m]
      RationalCoinvariants (C := B) (V := Chains W (Det[m] ⊗[ℂ] U) (j + 1))) :
    letI := cExt[k + 1]
    letI := cExt[k]
    letI := d
    (compactDeterminantCochainEquiv c d hB D hD i₀ h₀ hm (show j + (k + 1) = m by omega)
        (compactDeterminantBoundary c d hB b hsk τ hg hf j x)).toLinearMap.compAlternatingMap
        (exteriorPower.ιMulti ℂ (k + 1)) =
      (-1 : ℂ)^(j + 1) • differential ρ b k
        ((compactDeterminantCochainEquiv c d hB D hD i₀ h₀ hm hj x).toLinearMap.compAlternatingMap
            (exteriorPower.ιMulti ℂ k)) := by
  let _ := cCh[j + 1, m]
  obtain ⟨z, rfl⟩ := (coinvariantRelations B (Chains W (Det[m] ⊗[ℂ] U) (j + 1))).mkQ_surjective x
  exact compactDeterminantCochain_boundary_mkQ c d hB D hD i₀ h₀ ρ b hsk hm hj τ hτ hg hf z

end ClassicalFPP.LieCochain

