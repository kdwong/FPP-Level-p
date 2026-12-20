import ClassicalFPP.SectionFourCentralOrdinaryCompactSubspaces
import ClassicalFPP.ParabolicDeterminantTwist
import ClassicalFPP.RationalComplementProjection

/-! Equivariance of the actual central ordinary Levi projection. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
  TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "P" => centralOriginalOrdinaryAmbientPair s hs
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "S" => centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform
local notation "Q" => centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform
local notation "L" => centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform
local notation "U" => positiveRootSubalgebra (G).cartan (G).splitGrading

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ g :=
  Langlands.RealCoveringGroups.isKilling_complexification

private theorem subalgebra_inclusion_comp
    {v : Type} [LieRing v] [LieAlgebra ℂ v]
    {R E : LieSubalgebra ℂ v} (h : R ≤ E) :
    E.incl.toLinearMap.comp (LieSubalgebra.inclusion h).toLinearMap =
      R.incl.toLinearMap := by
  ext x
  rfl

theorem centralOriginalOrdinaryLeviProjection_inclusion :
    (centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform).comp
        (Q).inclusion = (L).inclusion := by
  apply LieHom.ext
  intro D
  have he : (Q).inclusion D =
      LieSubalgebra.inclusion
        (centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform)
        ((L).inclusion D) := by
    apply Subtype.ext
    exact (DFunLike.congr_fun
      (centralOriginalOrdinaryParabolicPair_inclusion s hs hpos μ hμ hlen hform) D).trans
      (DFunLike.congr_fun
        (centralOriginalOrdinaryLeviPair_inclusion s hs hpos μ hμ hlen hform) D).symm
  change centralOriginalOrdinaryLeviProjection s hs hpos μ hμ hlen hform
      ((Q).inclusion D) = (L).inclusion D
  rw [he]
  exact centralOriginalOrdinaryLeviProjection_retraction s hs hpos μ hμ hlen hform _

theorem centralOriginalOrdinaryLeviInclusion_adjoint :
    (((LieSubalgebra.inclusion
      (centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform)).toLinearMap).rTensor B).comp
        (L).adjoint.coact =
      (Q).adjoint.coact.comp
        (LieSubalgebra.inclusion
          (centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform)).toLinearMap := by
  let j := (LieSubalgebra.inclusion
    (centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform)).toLinearMap
  let i := (S).incl.toLinearMap
  exact ProperThetaStableParabolic.coact_inclusion _ _ (P).adjoint.coact j i
    Subtype.val_injective
    (centralOriginalOrdinaryLeviPair_adjoint s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryParabolicPair_adjoint s hs hpos μ hμ hlen hform)


theorem centralOriginalOrdinaryRadicalInclusion_adjoint :
    (((LieSubalgebra.inclusion
      (centralOriginalOrdinaryRadical_le_parabolic s hs hpos μ hμ hlen hform)).toLinearMap).rTensor B).comp
        (centralOriginalOrdinaryRadicalCoaction s hs hpos μ hμ hlen hform).coact =
      (Q).adjoint.coact.comp
        (LieSubalgebra.inclusion
          (centralOriginalOrdinaryRadical_le_parabolic s hs hpos μ hμ hlen hform)).toLinearMap := by
  let k := (LieSubalgebra.inclusion
    (centralOriginalOrdinaryRadical_le_parabolic s hs hpos μ hμ hlen hform)).toLinearMap
  let i := (S).incl.toLinearMap
  have hik : i.comp k = (U).incl.toLinearMap :=
    subalgebra_inclusion_comp
      (centralOriginalOrdinaryRadical_le_parabolic s hs hpos μ hμ hlen hform)
  have hrad : ((i.comp k).rTensor B).comp
        (centralOriginalOrdinaryRadicalCoaction s hs hpos μ hμ hlen hform).coact =
      (P).adjoint.coact.comp (i.comp k) := by
    rw [hik]
    exact centralOriginalOrdinaryRadicalCoaction_adjoint s hs hpos μ hμ hlen hform
  exact ProperThetaStableParabolic.coact_inclusion _ _ (P).adjoint.coact k i
    Subtype.val_injective hrad
    (centralOriginalOrdinaryParabolicPair_adjoint s hs hpos μ hμ hlen hform)

theorem centralOriginalOrdinaryLeviProjection_radical_zero (x : U) :
    (centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform).toLinearMap
      ((LieSubalgebra.inclusion
        (centralOriginalOrdinaryRadical_le_parabolic s hs hpos μ hμ hlen hform)).toLinearMap x) = 0 := by
  let y : S := ⟨x.val,
    (centralOriginalOrdinaryRadical_le_parabolic s hs hpos μ hμ hlen hform) x.property⟩
  have hy : y.val ∈ U := x.property
  have hz := (centralOriginalOrdinaryLeviProjection_kernel
    s hs hpos μ hμ hlen hform y).mpr hy
  exact hz


theorem centralOriginalOrdinaryLeviRadical_decomposition
    (Y : S) : ∃ T : (G).levi, ∃ N : U,
      Y = (LieSubalgebra.inclusion
          (centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform)).toLinearMap T +
        (LieSubalgebra.inclusion
          (centralOriginalOrdinaryRadical_le_parabolic s hs hpos μ hμ hlen hform)).toLinearMap N := by
  letI : (G).cartan.IsCartanSubalgebra := (G).isCartan
  let j := (LieSubalgebra.inclusion
    (centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform)).toLinearMap
  let k := (LieSubalgebra.inclusion
    (centralOriginalOrdinaryRadical_le_parabolic s hs hpos μ hμ hlen hform)).toLinearMap
  let p := (centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform).toLinearMap
  let T := p Y
  have hj : p (j T) = T :=
    centralOriginalOrdinaryLeviProjection_retraction s hs hpos μ hμ hlen hform T
  let N : U := ⟨(Y - j T : S),
    (centralOriginalOrdinaryLeviProjection_kernel s hs hpos μ hμ hlen hform (Y - j T)).mp
      (by change p (Y - j T) = 0; rw [map_sub, hj, sub_self])⟩
  refine ⟨T, N, ?_⟩
  change Y = j T + (Y - j T)
  abel


/-- The actual ordinary Levi retraction intertwines the rational
coactions of the full compact split-element stabilizer. -/
theorem centralOriginalOrdinaryLeviProjection_adjoint :
    ((centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform).toLinearMap.rTensor B).comp
        (Q).adjoint.coact =
      (L).adjoint.coact.comp
        (centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform).toLinearMap := by
  letI : (G).cartan.IsCartanSubalgebra := (G).isCartan
  let j := (LieSubalgebra.inclusion
    (centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform)).toLinearMap
  let k := (LieSubalgebra.inclusion
    (centralOriginalOrdinaryRadical_le_parabolic s hs hpos μ hμ hlen hform)).toLinearMap
  let p := (centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform).toLinearMap
  let i := (S).incl.toLinearMap
  have hL : (j.rTensor B).comp (L).adjoint.coact =
      (Q).adjoint.coact.comp j :=
    centralOriginalOrdinaryLeviInclusion_adjoint s hs hpos μ hμ hlen hform
  have hU : (k.rTensor B).comp
        (centralOriginalOrdinaryRadicalCoaction s hs hpos μ hμ hlen hform).coact =
      (Q).adjoint.coact.comp k :=
    centralOriginalOrdinaryRadicalInclusion_adjoint s hs hpos μ hμ hlen hform
  have hj (T : (G).levi) : p (j T) = T :=
    centralOriginalOrdinaryLeviProjection_retraction s hs hpos μ hμ hlen hform T
  have hpL : p.comp j = LinearMap.id := LinearMap.ext hj
  have hk (x : U) : p (k x) = 0 :=
    centralOriginalOrdinaryLeviProjection_radical_zero s hs hpos μ hμ hlen hform x
  have hpU : p.comp k = 0 := LinearMap.ext hk
  have hsum (Y : S) : ∃ T : (G).levi, ∃ N : U, Y = j T + k N :=
    centralOriginalOrdinaryLeviRadical_decomposition s hs hpos μ hμ hlen hform Y
  exact RationalComodule.projection_equivariant_of_complement
    (Q).adjoint (L).adjoint
    (centralOriginalOrdinaryRadicalCoaction s hs hpos μ hμ hlen hform)
    j k p hL hU hpL hpU hsum

end ClassicalFPP.SectionFour
