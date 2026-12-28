import ClassicalFPP.CompactNilradicalExteriorFiltration
import ClassicalFPP.TopNilradicalCohomology
import ClassicalFPP.SectionSixShift
import Mathlib.LinearAlgebra.Dual.Basis

noncomputable section

open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain Langlands.RealCoveringGroups
open TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (N).toSubmodule
local notation "V" => Q.noncompactRadicalSubspace
local notation "E" => fun r ↦ ⋀[ℂ]^r T
local notation "cT" => Q.transverseRadicalCoaction C.leviPoints C.ambientPoints
local notation "cV" => Q.noncompactRadicalCoaction C.ambientPoints C.leviPoints
local notation "q" => Q.transverseRadicalEquivNoncompact.symm

private local instance (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower r)

/-- The inverse comparison of the transverse quotient with the noncompact
summand intertwines the two rational Levi coactions. -/
theorem noncompactToTransverse_colinear :
    ((q).toLinearMap.rTensor B).comp (cV).coact = (cT).coact.comp (q).toLinearMap := by
  let _ := Q.radicalCoaction
  let _ := cV
  let _ := cT
  let j : Hom ℂ B V Q.u :=
    ⟨(V).subtype, Q.noncompactRadicalCoaction_inclusion C.ambientPoints C.leviPoints⟩
  let p : Hom ℂ B Q.u T :=
    ⟨(N).toSubmodule.mkQ, Q.transverseRadicalCoaction_projection C.leviPoints C.ambientPoints⟩
  exact (p.comp j).map_coact

/-- The noncompact weight basis gives the same weights on the transverse
quotient under the quotient map. -/
theorem transverseWeightBasis_of_noncompact {I : Type*}
    (b : Module.Basis I ℂ V) (a : I → C.Weight)
    (hb : ∀ (i : I) (H : D.h),
      ⁅(C.includeCompact H : 𝔤), (((b i : V) : Q.u) : 𝔤)⁆ =
        a i H • (((b i : V) : Q.u) : 𝔤)) :
    let _ := cT
    ∀ (i : I) (H : D.h), lieAction (B := B) T (C.tangent H) ((b.map (q)) i) =
      a i H • ((b.map (q)) i) := by
  dsimp only
  let _ := cT
  let _ := cV
  let j : Hom ℂ B V T := ⟨(q).toLinearMap, C.noncompactToTransverse_colinear⟩
  intro i H
  have he : lieAction (B := B) V (C.tangent H) (b i) = a i H • b i := by
    apply Subtype.ext
    apply Subtype.ext
    change (((lieAction (B := B) V (C.tangent H) (b i) : V) : Q.u) : 𝔤) =
      a i H • (((b i : V) : Q.u) : 𝔤)
    rw [SectionSix.noncompact_lieAction_bracket Q C.ambientPoints C.leviPoints,
      C.tangent_eq, ← C.include_eq]
    exact hb i H
  rw [Module.Basis.map_apply]
  exact ((differential_natural (C.tangent H) j (b i)).trans (congrArg j he)).trans
    (j.toLinearMap.map_smul _ _)

end ClassicalFPP.BottomLayerCartan
