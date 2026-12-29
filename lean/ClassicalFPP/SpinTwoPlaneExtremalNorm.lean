import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SpinTwoPlaneOccurrenceNorm
import ClassicalFPP.HarishChandraCircleSpectrum

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix Module Representation RealCoveringGroup
open Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct BigOperators Matrix.Norms.Operator

namespace ClassicalFPP.SpinClifford

attribute [local instance] LieRing.ofAssociativeRing
  canonicalComplexRealModule canonicalComplexScalarTower

private local instance extremalRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {n : ℕ} {L V : Type*} [Group L] [TopologicalSpace L]
  [IsTopologicalGroup L] [T2Space L] [ConnectedSpace L]
  [TopologicalSpace (CliffordAlgebra (realForm (Fin (n + 1))))]
  [IsModuleTopology ℝ (CliffordAlgebra (realForm (Fin (n + 1))))]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  [AddCommGroup V] [Module ℂ V]
  (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V) [IsIrreducible ρ]
  (hρ : IsCompactSpinSmooth C hp hV ρ)
  (E : L ≃ₜ* compactSpin (Fin (n + 1)))
  (hz : (E C.z : CliffordAlgebra (realForm (Fin (n + 1)))) = -1)
  (hx : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (realForm (Fin (n + 1))) (E g) : Module.End ℝ (Fin (n + 1) → ℝ)))
  (hg : C.IsGenuine ρ)
  (Ξ : TypeBRightCompactRowCoordinates C hp) (weight : Fin ((n + 1) / 2) → ℂ)
  (H : HasCompactSpinHighestWeight C hp hV ρ hρ Ξ weight)

include hz hx hg H

local notation "r" => ((n + 1) / 2)
local notation "𝔤[" I "," A "]" => ℂ ⊗[ℝ] GroupLieAlgebra I A

/-- The original occurrence and extremal generators imply the norm estimate without a spectral-gap hypothesis. -/
theorem genuine_twoPlane_norm_of_extremal_generators
    (hodd : Odd (n + 1)) (hr : 1 ≤ r)
    (k : ℕ) (hk : 2 ≤ k) (hkr : k ≤ 2 * r + 1) (t : ℝ)
    {G M K Y EG HG EM HM : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    [Group M] [TopologicalSpace M] [ChartedSpace HM M] [LieGroup IM ∞ M]
    [CompactSpace M] [T2Space M] [Group K] [AddCommGroup Y] [Module ℂ Y]
    [LieRingModule 𝔤[IG,G] Y] [LieModule ℂ 𝔤[IG,G] Y]
    (j : M →* G) (σ : Representation ℂ M Y)
    (Hσ : SmoothCompactCompatibility (IG := IG) (IK := IM) j σ (LieModule.toEnd ℂ 𝔤[IG,G] Y))
    (i : M →* K × L) (χ : K →* ℂˣ)
    (hτ : IsSmoothFiniteRepresentation (I := IM) hV
      ((scalarCharacterTwist (χ.comp (MonoidHom.fst K L))
        (ρ.comp (MonoidHom.snd K L))).comp i))
    (T : IntertwiningMap
      (scalarCharacterTwist (χ.comp (MonoidHom.fst K L)) (ρ.comp (MonoidHom.snd K L)))
      (coind i σ)) (hT : T ≠ 0)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) IM ∞ γ) (hγ₀ : γ 0 = 1)
    (hc : HasDerivAt (fun s ↦ (χ (i (γ s)).1 : ℂ)) (-Complex.I * (t : ℂ)) 0)
    (hplane : ∀ s, (i (γ s)).2 = typeACoveredCompactPlaneRotation C hp (Ξ.e ⟨0, hr⟩) s)
    (e f : 𝔤[IG,G])
    (ht : IsSl2Triple (Complex.I ⊗ₜ[ℝ]
      LieGroups.homLieDifferential (I := IM) (J := IG) j (rootCompactGenerator (I := IM) γ hγ₀)) e f)
    {ι : Type*} (w : ι → Y)
    (hgen : LieSubmodule.lieSpan ℂ (ht.toLieSubalgebra ℂ) (Set.range w) = ⊤)
    (hw : ∀ a, ht.HasPrimitiveVectorWith (w a) (-(k : ℂ)) ∨
      ht.symm.HasPrimitiveVectorWith (w a) (-(k : ℂ))) :
    (∑ a : Fin r, (1 / 2 + twiceCompactRho true a) ^ 2) + ((k : ℝ) - 1 / 2) ^ 2 ≤
      (∑ a : Fin r, ((weight a).re + twiceCompactRho true a) ^ 2) + t ^ 2 := by
  apply genuine_twoPlane_norm_of_product_occurrence C hp hV ρ hρ E hz hx hg Ξ weight H
    hodd hr k hk hkr t IM i χ σ hτ Hσ.isSmoothLocallyFinite T hT γ hγ hγ₀ hc hplane
  intro u hu
  exact Sl2Spectrum.harishChandra_circle_abs_bound IG IM j σ Hσ
    (rootCompactGenerator (I := IM) γ hγ₀) e f ht (k : ℝ) w hgen hw u hu

end ClassicalFPP.SpinClifford
