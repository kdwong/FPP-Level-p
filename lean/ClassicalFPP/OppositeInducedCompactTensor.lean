import ClassicalFPP.CompactFreeMixedCohomology
import ClassicalFPP.OppositeInducedCompactFreeness
import ClassicalFPP.EnvelopingDiagonalTensorFree
import ClassicalFPP.PairFiniteDual

noncomputable section

open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "N" => P.k.comap Q.u.incl
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- Normalized opposite induction, restricted to the compact Lie algebra, tensored
with an arbitrary coefficient for the compact Lie algebra and compact Levi group. -/
abbrev normalizedOppositeCompactTensor (Z : GKModule.{u} Q.leviPair)
    (W : GKModule.{u} (Q.compactLieAtLeviGroup hC)) :
    GKModule.{u} (Q.compactLieAtLeviGroup hC) :=
  GKModule.tensorProduct
    ((GKModule.restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
      (Q.compactLieAtLeviGroup_adjoint hC)).obj (Q.oppositeInducedPair (Q.normalizedLevi Z))) W hB

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Tensoring normalized opposite induction with a compact pair coefficient
preserves freeness over the compact nilradical enveloping algebra. -/
theorem normalizedOppositeCompactTensor_free (Z : GKModule.{u} Q.leviPair)
    (W : GKModule.{u} (Q.compactLieAtLeviGroup hC)) :
    let Y := Q.normalizedOppositeCompactTensor hC hB Z W
    letI := Module.compHom Y.V (Q.compactRadicalEnvelopingAction hC Y).toRingHom
    Module.Free (U N) Y.V := by
  intro Y
  let M := Q.oppositeInducedPair (Q.normalizedLevi Z)
  let Mₖ := (GKModule.restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
    (Q.compactLieAtLeviGroup_adjoint hC)).obj M
  let V := compactLieInducedModule Q.oppositeParabolic (Q.inflateOpposite (Q.normalizedLevi Z)).action
  let _ : Module (U 𝔤) M.V := inferInstanceAs (Module (U 𝔤) V)
  let _ : IsScalarTower ℂ (U 𝔤) M.V := inferInstanceAs (IsScalarTower ℂ (U 𝔤) V)
  let φ := (Umap Q.u.incl).comp (Umap (P.k.comap Q.u.incl).incl)
  let _ : Module (U N) M.V := Module.compHom M.V φ.toRingHom
  let _ : IsScalarTower ℂ (U N) M.V := IsScalarTower.of_algebraMap_smul (by
    intro a v
    change φ (algebraMap ℂ (U N) a) • v = a • v
    rw [AlgHom.commutes, algebraMap_smul])
  let _ : Module.Free (U N) M.V := Q.normalizedOppositeInduced_free_over_compactRadical Z
  let _ : Module (U N) Mₖ.V := inferInstanceAs (Module (U N) M.V)
  let _ : IsScalarTower ℂ (U N) Mₖ.V := inferInstanceAs (IsScalarTower ℂ (U N) M.V)
  let _ : Module.Free (U N) Mₖ.V := inferInstanceAs (Module.Free (U N) M.V)
  let τ := UniversalEnvelopingAlgebra.lift ℂ (W.action.comp Q.compactRadicalCompactIncl)
  let δ := envelopingDiagonalTensorAction (Algebra.lsmul ℂ ℂ M.V) τ
  have hM (x : N) (v : M.V) : Mₖ.action (Q.compactRadicalCompactIncl x) v =
      UniversalEnvelopingAlgebra.ι ℂ x • v := by
    change UniversalEnvelopingAlgebra.ι ℂ (Q.u.incl ((P.k.comap Q.u.incl).incl x)) • v =
      φ (UniversalEnvelopingAlgebra.ι ℂ x) • v
    simp only [φ, AlgHom.comp_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι]
  have hδ : Q.compactRadicalEnvelopingAction hC Y = δ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    apply TensorProduct.ext'
    intro v w
    change (UniversalEnvelopingAlgebra.lift ℂ (Y.action.comp Q.compactRadicalCompactIncl))
        (UniversalEnvelopingAlgebra.ι ℂ x) (v ⊗ₜ[ℂ] w) =
      envelopingDiagonalTensorAction (Algebra.lsmul ℂ ℂ M.V) τ
        (UniversalEnvelopingAlgebra.ι ℂ x) (v ⊗ₜ[ℂ] w)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, envelopingDiagonalTensorAction_ι_tmul]
    change (GKModule.tensorProduct Mₖ W hB).action (Q.compactRadicalCompactIncl x) (v ⊗ₜ[ℂ] w) = _
    rw [GKModule.tensorProduct_action_tmul, hM]
    have hτ : τ (UniversalEnvelopingAlgebra.ι ℂ x) = W.action (Q.compactRadicalCompactIncl x) :=
      UniversalEnvelopingAlgebra.lift_ι_apply ℂ (W.action.comp Q.compactRadicalCompactIncl) x
    rw [hτ]
    rfl
  rw [hδ]
  exact envelopingDiagonalTensor_free τ

/-- The coefficient used to calculate a finite compact-type multiplicity. -/
abbrev normalizedOppositeCompactMultiplicityCoefficient (Z : GKModule.{u} Q.leviPair)
    (T : GKModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V] :
    GKModule.{u} (Q.compactLieAtLeviGroup hC) :=
  let R := (GKModule.restrictCompactFunctor (Q.compactLiePairRestriction hC)).obj T
  letI : FiniteDimensional ℂ R.V := inferInstanceAs (FiniteDimensional ℂ T.V)
  Q.normalizedOppositeCompactTensor hC hB Z (GKModule.finiteDualModule hB R)

/-- Every finite compact-type multiplicity coefficient is free over the compact nilradical. -/
theorem normalizedOppositeCompactMultiplicityCoefficient_free
    (Z : GKModule.{u} Q.leviPair) (T : GKModule.{u} (P.compactLiePair hC))
    [FiniteDimensional ℂ T.V] :
    let Y := Q.normalizedOppositeCompactMultiplicityCoefficient hC hB Z T
    letI := Module.compHom Y.V (Q.compactRadicalEnvelopingAction hC Y).toRingHom
    Module.Free (U N) Y.V := by
  let R := (GKModule.restrictCompactFunctor (Q.compactLiePairRestriction hC)).obj T
  letI : FiniteDimensional ℂ R.V := inferInstanceAs (FiniteDimensional ℂ T.V)
  exact Q.normalizedOppositeCompactTensor_free hC hB Z (GKModule.finiteDualModule hB R)

end ClassicalFPP.ProperThetaStableParabolic
