import ClassicalFPP.CompactDeterminantContraction
import ClassicalFPP.ExteriorCoefficientHom

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.CompactHecke

namespace ClassicalFPP.LieCochain

universe u

variable {B W ι : Type*} {U V : Type u} [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U) (d' : TauCeti.Comodule ℂ B V)
  (hB : AlgebraicPointsSeparate B)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

local notation "Ext[" j "]" => ⋀[ℂ]^j W
local notation "Det[" m "]" => Module.Dual ℂ (Ext[m])
local notation "cU[" m "]" => determinantCoefficientComodule c d hB m
local notation "cV[" m "]" => determinantCoefficientComodule c d' hB m

local instance (m : ℕ) (X : Type*) [AddCommGroup X] [Module ℂ X] :
    AddCommGroup (Det[m] ⊗[ℂ] X) := TensorProduct.addCommGroup

/-- Tensoring a rational map with the dual determinant gives the twisted coefficient map. -/
def determinantCoefficientHom (m : ℕ) (f : letI := d; letI := d'; Hom ℂ B U V) :
    letI := cU[m]
    letI := cV[m]
    Hom ℂ B (Det[m] ⊗[ℂ] U) (Det[m] ⊗[ℂ] V) := by
  let _ := exteriorPowerDualComodule c hB m
  let _ := d
  let _ := d'
  exact Hom.tensorMap (Hom.id ℂ B (Det[m])) f

variable (f : letI := d; letI := d'; Hom ℂ B U V)

local notation "F[" j "," m "]" => exteriorCoefficientHom c (cU[m]) (cV[m])
  (determinantCoefficientHom c d d' hB m f) j

private theorem determinantChainContraction_natural (m j k : ℕ) (h : j + k = m) :
    letI := rationalChainComodule c (cU[m]) j
    letI := rationalChainComodule c (cV[m]) j
    letI := d
    letI := d'
    ∀ (z : Chains W (Det[m] ⊗[ℂ] U) j) (w : Fin k → W),
      determinantChainContraction m j k ((F[j, m]).toLinearMap z) w =
        f.toLinearMap (determinantChainContraction m j k z w) := by
  let _ := rationalChainComodule c (cU[m]) j
  let _ := rationalChainComodule c (cV[m]) j
  let _ := d
  let _ := d'
  subst m
  intro z w
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, AlternatingMap.add_apply, hx, hy]
  | tmul x y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      rw [TensorProduct.tmul_add]
      simp only [map_add, AlternatingMap.add_apply, ha, hb]
    | tmul ω u =>
      change determinantChainContraction (j + k) j k
        (x ⊗ₜ[ℂ] (ω ⊗ₜ[ℂ] f.toLinearMap u)) w =
        f.toLinearMap (determinantChainContraction (j + k) j k (x ⊗ₜ[ℂ] (ω ⊗ₜ[ℂ] u)) w)
      rw [determinantChainContraction_apply, determinantChainContraction_apply, map_smul]

set_option maxHeartbeats 700000 in
/-- Complementary contraction on compact coinvariants commutes with a change of coefficients. -/
theorem compactDeterminantCochainEquiv_natural_mkQ {m j k : ℕ}
    (hm : Module.finrank ℂ W = m) (h : j + k = m)
    (z : Chains W (Det[m] ⊗[ℂ] U) j) (w : Fin k → W) :
    letI := rationalChainComodule c (cU[m]) j
    letI := rationalChainComodule c (cV[m]) j
    letI := exteriorPowerComodule c k
    letI := d
    letI := d'
    (compactDeterminantCochainEquiv c d' hB D hD i₀ h₀ hm h
      ((coinvariantRelations B _).mkQ ((F[j, m]).toLinearMap z))).toLinearMap
        (exteriorPower.ιMulti ℂ k w) =
      f.toLinearMap ((compactDeterminantCochainEquiv c d hB D hD i₀ h₀ hm h
        ((coinvariantRelations B _).mkQ z)).toLinearMap (exteriorPower.ιMulti ℂ k w)) := by
  let _ := rationalChainComodule c (cU[m]) j
  let _ := rationalChainComodule c (cV[m]) j
  let _ := exteriorPowerComodule c k
  let _ := d
  let _ := d'
  let F := (F[j, m])
  have hu := congrArg (fun a : Cochain W U k ↦ a w)
    (compactDeterminantCochainEquiv_mkQ c d hB D hD i₀ h₀ hm h z)
  have hv := congrArg (fun a : Cochain W V k ↦ a w)
    (compactDeterminantCochainEquiv_mkQ c d' hB D hD i₀ h₀ hm h (F.toLinearMap z))
  refine hv.trans ?_
  change determinantChainContraction m j k (averageAtTrivial D hD i₀ (F.toLinearMap z)) w = _
  let A := Chains W (Det[m] ⊗[ℂ] U) j
  let A' := Chains W (Det[m] ⊗[ℂ] V) j
  let U₀ : Module.End ℂ A := @averageAtTrivial B ι _ _ _ D hD i₀ A _ _
    (rationalChainComodule c (cU[m]) j)
  let V₀ : Module.End ℂ A' := @averageAtTrivial B ι _ _ _ D hD i₀ A' _ _
    (rationalChainComodule c (cV[m]) j)
  have ha : F.toLinearMap (U₀ z) = V₀ (F.toLinearMap z) :=
    @map_averageAtTrivial B ι _ _ _ D hD i₀ A _ _ (rationalChainComodule c (cU[m]) j)
      A' _ _ (rationalChainComodule c (cV[m]) j) F z
  let hV (a : A') := determinantChainContraction m j k a w
  change hV (V₀ (F.toLinearMap z)) = _
  have he : hV (V₀ (F.toLinearMap z)) = hV (F.toLinearMap (U₀ z)) :=
    congrArg hV ha.symm
  exact he.trans ((determinantChainContraction_natural c d d' hB f m j k h (U₀ z) w).trans
    (congrArg f.toLinearMap hu.symm))

set_option maxHeartbeats 600000 in
/-- Complementary contraction is natural on the determinant-twisted exterior coinvariants. -/
theorem compactDeterminantCochainEquiv_natural {m j k : ℕ}
    (hm : Module.finrank ℂ W = m) (h : j + k = m)
    (z : CompactDeterminantChains c d hB m j) (w : Fin k → W) :
    letI := rationalChainComodule c (cU[m]) j
    letI := rationalChainComodule c (cV[m]) j
    letI := exteriorPowerComodule c k
    letI := d
    letI := d'
    (compactDeterminantCochainEquiv c d' hB D hD i₀ h₀ hm h
      (coinvariantMap (F[j, m]) z)).toLinearMap (exteriorPower.ιMulti ℂ k w) =
      f.toLinearMap ((compactDeterminantCochainEquiv c d hB D hD i₀ h₀ hm h z).toLinearMap
        (exteriorPower.ιMulti ℂ k w)) := by
  let _ := rationalChainComodule c (cU[m]) j
  let _ := rationalChainComodule c (cV[m]) j
  let _ := exteriorPowerComodule c k
  let _ := d
  let _ := d'
  let A := Chains W (Det[m] ⊗[ℂ] U) j
  let _ : AddCommGroup A := TensorProduct.addCommGroup
  let _ : Module ℂ A := TensorProduct.instModule
  let R := coinvariantRelations B A
  change A ⧸ R at z
  obtain ⟨x, hx⟩ : ∃ x : A, R.mkQ x = z := R.mkQ_surjective z
  rw [← hx, coinvariantMap_mkQ]
  exact compactDeterminantCochainEquiv_natural_mkQ c d d' hB D hD i₀ h₀ f hm h x w

end ClassicalFPP.LieCochain

