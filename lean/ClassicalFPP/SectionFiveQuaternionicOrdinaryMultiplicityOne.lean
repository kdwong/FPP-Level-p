import ClassicalFPP.SectionFiveQuaternionicOrdinaryNonzeroHom
import ClassicalFPP.SectionFiveQuaternionicOrdinaryStandardMultiplicity

/-! Multiplicity one for the original type in actual normalized ordinary induction. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "A" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

/-- The original compact type of highest weight (0 to the power s+m,
lambda) has rational branching multiplicity exactly one in the actual
finite inducing coefficient, in every rank. -/
theorem quaternionicResidualOrdinaryHom_finrank_eq_one
    (δ : CompactType A) (lam : Weight s)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) lam)) :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z lam).coaction
    Module.finrank ℂ (Hom ℂ B (Fin δ.dim → ℂ) (Z lam).V) = 1 := by
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z lam).coaction
  let T := Hom ℂ B (Fin δ.dim → ℂ) (Z lam).V
  letI : AddCommGroup T := Module.addCommMonoidToAddCommGroup ℂ
  let J : T →ₗ[ℂ] ((Fin δ.dim → ℂ) →ₗ[ℂ] (Z lam).V) :=
    { toFun := Hom.toLinearMap
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  letI : Module.Finite ℂ T := Module.Finite.of_injective J
    (fun f g h ↦ Hom.ext (fun v ↦ LinearMap.congr_fun h v))
  have hex := quaternionicResidualOrdinaryHom_nonzero s m δ lam hδ
  let f : T := hex.choose
  have hf : f ≠ 0 := hex.choose_spec
  letI : Nontrivial T := nontrivial_of_ne f 0 hf
  exact Nat.le_antisymm (quaternionicResidualOrdinaryHom_finrank_le_one s m δ lam hδ)
    (Nat.succ_le_iff.mpr (Module.finrank_pos (R := ℂ) (M := T)))

/-- The type (0 to the power s+m, lambda) occurs with multiplicity one
in the actual normalized standard module for every real continuous parameter. -/
theorem quaternionicResidualOrdinaryStandardModule_multiplicity_one
    (δ : CompactType A) (lam : Weight s) (x : Fin s → ℝ)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) lam)) :
    letI := δ.action
    let S := quaternionicResidualOrdinaryStandardModule s m lam x
    letI := S.coaction
    Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] A) (Fin δ.dim → ℂ) S.V) = 1 := by
  letI := δ.action
  let S := quaternionicResidualOrdinaryStandardModule s m lam x
  letI := S.coaction
  exact (quaternionicResidualOrdinaryStandardModule_finrank s m lam x δ.action).trans
    (quaternionicResidualOrdinaryHom_finrank_eq_one s m δ lam hδ)

end ClassicalFPP.SectionFive
