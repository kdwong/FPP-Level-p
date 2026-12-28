import ClassicalFPP.HomAlongCoaction
import ClassicalFPP.OppositeInducedCompactFiltration
import ClassicalFPP.CompactFiniteMultiplicityCuts
import Mathlib.RingTheory.Finiteness.Subalgebra

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open TauCeti.Comodule WithConv
open scoped TensorProduct Pointwise

namespace ClassicalFPP.ProperThetaStableParabolic

open private inducing_covariance from ClassicalFPP.ParabolicRationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "PBW" => TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ 𝔤

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Opposite induction preserves finite compact Levi multiplicities when the
grading element acts on the inducing module by a scalar. -/
theorem oppositeInduced_finiteMultiplicity
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h1 : l (1 : B) = 1)
    (Z : Representations.{u} Q.leviPair) (s : ℂ)
    (hs : ∀ v, Z.action Q.gradingInLevi v = s • v)
    (hZ : ∀ (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (c : TauCeti.Comodule ℂ B T), letI := c; letI := Z.coaction
      Module.Finite ℂ (Hom ℂ B T Z.V))
    {T : Type u} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ B T) :
    letI := c; letI := (Q.oppositeInducedPair Z).coaction
    Module.Finite ℂ (Hom ℂ B T (Q.oppositeInducedPair Z).V) := by
  let X := Q.oppositeInducedPair Z
  let _ := c
  let _ := X.coaction
  let _ := Z.coaction
  obtain ⟨n, hn⟩ := Q.exists_oppositeInducedFiltration_of_compactMaps hC Z s hs c
  let _ : FiniteDimensional ℂ 𝔤 := inferInstance
  have hfg : (PBW n).FG := by
    rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_eq_pow]
    apply Submodule.FG.pow
    apply Submodule.FG.sup
    · rw [Submodule.one_eq_span]
      exact Submodule.fg_span_singleton _
    · exact Module.Finite.iff_fg.mp (Module.Finite.range (ι : 𝔤 →ₗ⁅ℂ⁆ U).toLinearMap)
  let _ := Q.ambientEnvelopingCoaction
  obtain ⟨S, hS, hle⟩ :=
    TauCeti.Subcomodule.exists_finite_subcomodule_of_fg (C := B) (PBW n) hfg
  let _ : FiniteDimensional ℂ ↥S := hS
  let d := tensor ℂ B S Z.V
  let _ := d
  let _ := tensor ℂ B U Z.V
  let _ := Q.oppositeInducedCoaction Z
  let q := RationalInduction.quotientHom Q.oppositeParabolic (Z.action.comp Q.oppositeLeviProjection)
    Q.ambientPair.adjoint Q.ambient_preservesBracket Q.oppositePair.adjoint Z.coaction
    Q.oppositePair_adjoint (inducing_covariance Q Z)
  let f₀ := q.comp (Hom.tensorMap S.subtype (Hom.id ℂ B Z.V))
  let f : linearIntertwiners d X.coaction :=
    homAlongCoaction (rfl : d = d) (Q.oppositeInducedPair_coaction Z).symm f₀
  let _ := X.coaction
  have hsub : compactLieInducedFiltration Q.oppositeParabolic
      (Z.action.comp Q.oppositeLeviProjection) n ≤ f.toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, z, rfl⟩
    refine ⟨(⟨a, hle ha⟩ : S) ⊗ₜ[ℂ] z, ?_⟩
    let N := compactLieInductionRelations Q.oppositeParabolic (Z.action.comp Q.oppositeLeviProjection)
    change q (Hom.tensorMap S.subtype (Hom.id ℂ B Z.V) ((⟨a, hle ha⟩ : S) ⊗ₜ[ℂ] z)) =
      a • compactLieInducedGenerator Q.oppositeParabolic (Z.action.comp Q.oppositeLeviProjection) z
    rw [Hom.tensorMap_tmul]
    change N.mkQ (a ⊗ₜ[ℂ] z) = a • N.mkQ ((1 : U) ⊗ₜ[ℂ] z)
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  apply finite_hom_of_range_le X.coaction d c hB l hl h1 f.toLinearMap f.map_coact
    (finite_hom_tensor_of_finiteMultiplicity Z.coaction inferInstance c hB hZ)
  intro g w ⟨t, ht⟩
  rw [← ht]
  exact hsub (hn g.toLinearMap g.map_coact t)

end ClassicalFPP.ProperThetaStableParabolic
