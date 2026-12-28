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

private theorem tensorEnvelopingAction_eq {A g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {D : GKCoordinates A g} [D.Presentation]
    (X Y : Representations.{u} D) (hA : AlgebraicPointsSeparate A) (j : l →ₗ⁅ℂ⁆ g)
    (σ : UniversalEnvelopingAlgebra ℂ l →ₐ[ℂ] Module.End ℂ X.V)
    (hσ : ∀ x v, X.action (j x) v = σ (UniversalEnvelopingAlgebra.ι ℂ x) v) :
    UniversalEnvelopingAlgebra.lift ℂ ((Representations.tensorProduct X Y hA).action.comp j) =
      envelopingDiagonalTensorAction σ (UniversalEnvelopingAlgebra.lift ℂ (Y.action.comp j)) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  apply TensorProduct.ext'
  intro v w
  let W := Representations.tensorProduct X Y hA
  let τ := UniversalEnvelopingAlgebra.lift ℂ (Y.action.comp j)
  let a := UniversalEnvelopingAlgebra.ι ℂ x
  have h₁ := UniversalEnvelopingAlgebra.lift_ι_apply ℂ (W.action.comp j) x
  have h₂ : τ a w = Y.action (j x) w :=
    LinearMap.congr_fun (UniversalEnvelopingAlgebra.lift_ι_apply ℂ (Y.action.comp j) x) w
  refine (LinearMap.congr_fun h₁ (v ⊗ₜ[ℂ] w)).trans ?_
  refine (Representations.tensorProduct_action_tmul X Y hA (j x) v w).trans ?_
  exact (congrArg₂ (fun (p : X.V) (q : Y.V) ↦ p ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] q) (hσ x v) h₂.symm).trans
    (envelopingDiagonalTensorAction_ι_tmul σ τ x v w).symm

/-- Freeness over a Lie subalgebra persists under tensoring with a second coefficient. -/
private theorem tensorFree_of_generator {A g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {D : GKCoordinates A g} [D.Presentation]
    (X Y : Representations.{u} D) (hA : AlgebraicPointsSeparate A) (j : l →ₗ⁅ℂ⁆ g)
    [Module (UniversalEnvelopingAlgebra ℂ l) X.V]
    [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ l) X.V]
    [Module.Free (UniversalEnvelopingAlgebra ℂ l) X.V]
    (hX : ∀ (x : l) (v : X.V), X.action (j x) v = UniversalEnvelopingAlgebra.ι ℂ x • v) :
    let Z := Representations.tensorProduct X Y hA
    letI := Module.compHom Z.V (UniversalEnvelopingAlgebra.lift ℂ (Z.action.comp j)).toRingHom
    Module.Free (UniversalEnvelopingAlgebra ℂ l) Z.V := by
  let σ : UniversalEnvelopingAlgebra ℂ l →ₐ[ℂ] Module.End ℂ X.V := Algebra.lsmul ℂ ℂ X.V
  let τ := UniversalEnvelopingAlgebra.lift ℂ (Y.action.comp j)
  let free := fun a : UniversalEnvelopingAlgebra ℂ l →ₐ[ℂ] Module.End ℂ (X.V ⊗[ℂ] Y.V) ↦
    letI := Module.compHom (X.V ⊗[ℂ] Y.V) a.toRingHom
    Module.Free (UniversalEnvelopingAlgebra ℂ l) (X.V ⊗[ℂ] Y.V)
  exact (congrArg free (tensorEnvelopingAction_eq X Y hA j σ hX)).mpr
    (envelopingDiagonalTensor_free (M := X.V) τ)

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "N" => P.k.comap Q.u.incl
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- Normalized opposite induction, restricted to the compact Lie algebra, tensored
with an arbitrary coefficient for the compact Lie algebra and compact Levi group. -/
abbrev normalizedOppositeCompactTensor (Z : Representations.{u} Q.leviPair)
    (W : Representations.{u} (Q.compactLieAtLeviGroup hC)) :
    Representations.{u} (Q.compactLieAtLeviGroup hC) :=
  Representations.tensorProduct
    ((Representations.restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
      (Q.compactLieAtLeviGroup_adjoint hC)).obj (Q.oppositeInducedPair (Q.normalizedLevi Z))) W hB

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Tensoring normalized opposite induction with a compact pair coefficient
preserves freeness over the compact nilradical enveloping algebra. -/
theorem normalizedOppositeCompactTensor_free (Z : Representations.{u} Q.leviPair)
    (W : Representations.{u} (Q.compactLieAtLeviGroup hC)) :
    let Y := Q.normalizedOppositeCompactTensor hC hB Z W
    letI := Module.compHom Y.V (Q.compactRadicalEnvelopingAction hC Y).toRingHom
    Module.Free (U N) Y.V := by
  intro Y
  let M := Q.oppositeInducedPair (Q.normalizedLevi Z)
  let Mₖ := (Representations.restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
    (Q.compactLieAtLeviGroup_adjoint hC)).obj M
  let V := compactLieInducedModule Q.oppositeParabolic (Q.inflateOpposite (Q.normalizedLevi Z)).action
  let _ : Module (U 𝔤) M.V := (inferInstance : Module (U 𝔤) V)
  let _ : IsScalarTower ℂ (U 𝔤) M.V := (inferInstance : IsScalarTower ℂ (U 𝔤) V)
  let φ := (Umap Q.u.incl).comp (Umap (P.k.comap Q.u.incl).incl)
  let _ : Module (U N) M.V := Module.compHom M.V φ.toRingHom
  let _ : IsScalarTower ℂ (U N) M.V := IsScalarTower.of_algebraMap_smul (by
    intro a v
    change φ (algebraMap ℂ (U N) a) • v = a • v
    rw [AlgHom.commutes, algebraMap_smul])
  let _ : Module.Free (U N) M.V := Q.normalizedOppositeInduced_free_over_compactRadical Z
  let _ : Module (U N) Mₖ.V := (inferInstance : Module (U N) M.V)
  let _ : IsScalarTower ℂ (U N) Mₖ.V := (inferInstance : IsScalarTower ℂ (U N) M.V)
  let _ : Module.Free (U N) Mₖ.V := (inferInstance : Module.Free (U N) M.V)
  have hM (x : N) (v : M.V) : Mₖ.action (Q.compactRadicalCompactIncl x) v =
      UniversalEnvelopingAlgebra.ι ℂ x • v := by
    change UniversalEnvelopingAlgebra.ι ℂ (Q.u.incl ((P.k.comap Q.u.incl).incl x)) • v =
      φ (UniversalEnvelopingAlgebra.ι ℂ x) • v
    simp only [φ, AlgHom.comp_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι]
  exact tensorFree_of_generator Mₖ W hB Q.compactRadicalCompactIncl hM

/-- The coefficient used to calculate a finite compact-type multiplicity. -/
abbrev normalizedOppositeCompactMultiplicityCoefficient (Z : Representations.{u} Q.leviPair)
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V] :
    Representations.{u} (Q.compactLieAtLeviGroup hC) :=
  let R := (Representations.restrictCompactFunctor (Q.compactLiePairRestriction hC)).obj T
  letI : FiniteDimensional ℂ R.V := inferInstanceAs (FiniteDimensional ℂ T.V)
  Q.normalizedOppositeCompactTensor hC hB Z (Representations.finiteDualModule hB R)

/-- Every finite compact-type multiplicity coefficient is free over the compact nilradical. -/
theorem normalizedOppositeCompactMultiplicityCoefficient_free
    (Z : Representations.{u} Q.leviPair) (T : Representations.{u} (P.compactLiePair hC))
    [FiniteDimensional ℂ T.V] :
    let Y := Q.normalizedOppositeCompactMultiplicityCoefficient hC hB Z T
    letI := Module.compHom Y.V (Q.compactRadicalEnvelopingAction hC Y).toRingHom
    Module.Free (U N) Y.V := by
  let R := (Representations.restrictCompactFunctor (Q.compactLiePairRestriction hC)).obj T
  letI : FiniteDimensional ℂ R.V := inferInstanceAs (FiniteDimensional ℂ T.V)
  exact Q.normalizedOppositeCompactTensor_free hC hB Z (Representations.finiteDualModule hB R)

end ClassicalFPP.ProperThetaStableParabolic
