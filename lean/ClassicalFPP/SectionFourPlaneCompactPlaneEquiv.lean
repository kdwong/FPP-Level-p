import ClassicalFPP.SectionFourPlaneCompactPlaneSection

/-! The original compact inducing intersection is the original orthogonal plane group. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "L" => typeAParabolicLeviSubgroup planeRealWeights
local notation "C" => planeOriginalCompactIntersection
local notation "O₂" => planeOriginalPlaneCompact

theorem planeOriginalCompactPlaneProjection_injective :
    Function.Injective planeOriginalCompactPlaneProjection := by
  apply planeOriginalCompactPlaneProjection.ker_eq_bot_iff.mp
  apply le_antisymm ?_ bot_le
  intro c hc
  change c = 1
  have hc₁ := congrArg Subtype.val (MonoidHom.mem_ker.mp hc)
  let cP : planeRealParabolicGroup := ⟨c.val, c.property.1⟩
  let c₀ := planeOriginalIntersectionInclusion c
  let l := parabolicCompactLeviEquiv planeRealWeights c₀
  have hr : typeAParabolicLeviRetraction planeRealWeights cP = l.val :=
    DFunLike.congr_fun (parabolicCompactLeviEquiv_retraction planeRealWeights) c₀
  have he : typeATwoBlockLeviMulEquiv planeBlockIndices
      (leviBlocks planeBlockIndices cP) = l.val := by
    change typeATwoBlockLeviMulEquiv planeBlockIndices
      ((typeATwoBlockLeviMulEquiv planeBlockIndices).symm
        (typeAParabolicLeviRetraction planeRealWeights cP)) = l.val
    exact (MulEquiv.apply_symm_apply _ _).trans hr
  have hb : (leviBlocks planeBlockIndices cP).2 = 1 := hc₁
  have hd := det_eq_mul_leviBlocks planeBlockIndices cP
  rw [hb, Units.val_one, Matrix.det_one, mul_one] at hd
  have hd₁ : (leviBlocks planeBlockIndices cP).1.val.det = 1 :=
    hd.symm.trans ((Matrix.mem_specialOrthogonalGroup_iff.mp
      ((mem_planeOriginalCompactSubgroup c.val).mp c.property.2)).2)
  have ha : (leviBlocks planeBlockIndices cP).1 = 1 := by
    apply Units.ext
    ext i j
    fin_cases i
    fin_cases j
    simpa [Matrix.det_fin_one] using hd₁
  have hblocks : leviBlocks planeBlockIndices cP = (1, 1) := Prod.ext ha hb
  rw [hblocks] at he
  have hl : l.val = 1 := he.symm.trans (map_one (typeATwoBlockLeviMulEquiv planeBlockIndices).toMonoidHom)
  apply Subtype.ext
  exact congrArg (fun a : L ↦ a.val) hl

/-- Projection to the actual plane Levi factor identifies the original
compact inducing intersection with the original full orthogonal plane group. -/
def planeOriginalCompactPlaneEquiv : C ≃* O₂ :=
  MulEquiv.ofBijective planeOriginalCompactPlaneProjection
    ⟨planeOriginalCompactPlaneProjection_injective, planeOriginalCompactPlaneProjection_surjective⟩

@[simp] theorem planeOriginalCompactPlaneEquiv_symm (B : O₂) :
    planeOriginalCompactPlaneEquiv.symm B = planeOriginalCompactPlaneSection B := by
  apply planeOriginalCompactPlaneProjection_injective
  exact (planeOriginalCompactPlaneEquiv.apply_symm_apply B).trans
    (planeOriginalCompactPlaneProjection_section B).symm

/-- The compact inducing identification retains the inherited matrix-group topologies. -/
def planeOriginalCompactPlaneHomeomorph : C ≃ₜ* O₂ := by
  let e := planeOriginalCompactPlaneEquiv
  have he : Topology.IsClosedEmbedding planeOriginalCompactPlaneProjection :=
    planeOriginalCompactPlaneProjection_smooth.continuous.isClosedEmbedding
      planeOriginalCompactPlaneProjection_injective
  let H := e.toEquiv.toHomeomorphOfIsInducing he.isEmbedding.isInducing
  exact { e with continuous_toFun := H.continuous, continuous_invFun := H.symm.continuous }

theorem planeOriginalCompactPlaneEquiv_smooth :
    ContMDiff 𝓘(ℝ, planeOriginalIntersectionModel) 𝓘(ℝ, planeOriginalPlaneCompactModel) ∞
      planeOriginalCompactPlaneEquiv :=
  planeOriginalCompactPlaneProjection_smooth

theorem planeOriginalCompactPlaneEquiv_symm_smooth :
    ContMDiff 𝓘(ℝ, planeOriginalPlaneCompactModel) 𝓘(ℝ, planeOriginalIntersectionModel) ∞
      planeOriginalCompactPlaneEquiv.symm :=
  TauCeti.Lie.contMDiff_of_continuous_monoidHom
    planeOriginalCompactPlaneEquiv.symm.toMonoidHom planeOriginalCompactPlaneHomeomorph.symm.continuous

end ClassicalFPP.SectionFour.RealPlane
