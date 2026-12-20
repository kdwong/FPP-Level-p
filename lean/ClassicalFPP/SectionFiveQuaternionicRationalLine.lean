import ClassicalFPP.RationalSymmetricPowerDifferential
import ClassicalFPP.SectionFiveQuaternionicDefiningPointBlocks
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactCoefficient
import ClassicalFPP.SectionFiveQuaternionicLineCompactType

/-! The literal rational symmetric powers of the original compact quaternionic line. -/

noncomputable section
open Matrix ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

local notation "B" => ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1

/-- The ordered pair of complex coordinates on a symplectic line. -/
def quaternionicCompactLinePairCoordinates : (ℂ × ℂ) ≃ₗ[ℂ] (Fin 1 ⊕ Fin 1 → ℂ) where
  toFun z := Sum.elim (fun _ ↦ z.1) (fun _ ↦ z.2)
  invFun v := (v (.inl 0), v (.inr 0))
  left_inv _ := rfl
  right_inv v := by
    funext j
    rcases j with j | j <;> fin_cases j <;> rfl
  map_add' _ _ := by
    funext j
    rcases j with j | j <;> rfl
  map_smul' _ _ := by
    funext j
    rcases j with j | j <;> rfl

/-- The original rational defining action on the literal space C squared. -/
@[instance_reducible] def quaternionicCompactLineDefining : TauCeti.Comodule ℂ B (ℂ × ℂ) :=
  transport (quaternionicCompactBlockDefining 1) quaternionicCompactLinePairCoordinates

/-- Every complex point acts by its prescribed two-by-two symplectic matrix. -/
theorem quaternionicCompactLineDefining_atPoint (p : B →ₐ[ℂ] ℂ) (z : ℂ × ℂ) :
    atPoint p quaternionicCompactLineDefining z =
      symplecticLinePairAction
        (toSymplecticBlocks 1 ℂ ((quaternionicCompactUniversal 1).val.map p)) z := by
  letI := quaternionicCompactBlockDefining 1
  letI := quaternionicCompactLineDefining
  let e := quaternionicCompactLinePairCoordinates
  apply e.injective
  change e.toLinearMap (atPoint p (transport (quaternionicCompactBlockDefining 1) e) z) =
    e.toLinearMap _
  rw [← atPoint_natural p e.toLinearMap
    (transportHom (quaternionicCompactBlockDefining 1) e).map_coact z,
    quaternionicCompactBlockDefining_atPoint]
  funext j
  rcases j with j | j <;> fin_cases j <;>
    simp [e, quaternionicCompactLinePairCoordinates, symplecticLinePairAction,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- The rational representation on the paper's literal symmetric power. -/
@[instance_reducible] def quaternionicCompactLineSymmetric (k : ℕ) :
    TauCeti.Comodule ℂ B (Sym[ℂ]^k (ℂ × ℂ)) :=
  symmetricPowerComodule quaternionicCompactLineDefining
    (quaternionicCompactAlgebraicPointsSeparate 1) k

/-- The rational symmetric power has its prescribed action at every
complex symplectic point. -/
theorem quaternionicCompactLineSymmetric_atPoint (k : ℕ)
    (g : Matrix.symplecticGroup (Fin 1) ℂ) :
    atPoint (quaternionicCompactComplexEval 1 g) (quaternionicCompactLineSymmetric k) =
      symmetricPowerLinearMap (symplecticLinePairAction g.val) k := by
  rw [quaternionicCompactLineSymmetric, symmetricPowerComodule_atPoint]
  congr 1
  apply LinearMap.ext
  intro z
  rw [quaternionicCompactLineDefining_atPoint, quaternionicCompactComplexEval_matrix]

/-- On the original compact line this is exactly the established
irreducible quaternionic symmetric-power representation. -/
theorem quaternionicCompactLineSymmetric_atOriginalCompact (k : ℕ)
    (g : endQuaternionUnitaryGroup 1) :
    atPoint (quaternionicCompactComplexEval 1 (endQuaternionSymplecticHom 1 g))
      (quaternionicCompactLineSymmetric k) = quaternionicCompactLineCoefficient k g := by
  rw [quaternionicCompactLineSymmetric_atPoint]
  have h : symplecticLinePairAction (endQuaternionSymplecticHom 1 g).val =
      quaternionicLineComplexNormalized (quaternionicCompactLineUnits g) :=
    LinearMap.ext (symplecticLinePairAction_endQuaternionMatrix g)
  rw [h]
  apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin k) (ℂ × ℂ))
  intro v
  rw [symmetricPowerLinearMap_tprod]
  exact ((exists_symmetricPower_representation quaternionicLineComplexNormalized k).choose_spec
    (quaternionicCompactLineUnits g) v).symm

/-- The literal rational symmetric power is simple for the original
compact quaternionic coordinate algebra, in every degree. -/
theorem quaternionicCompactLineSymmetric_simple (k : ℕ) :
    letI := quaternionicCompactLineSymmetric k
    Nontrivial (Sym[ℂ]^k (ℂ × ℂ)) ∧
      ∀ S : TauCeti.Subcomodule ℂ B (Sym[ℂ]^k (ℂ × ℂ)), S = ⊥ ∨ S = ⊤ := by
  letI := quaternionicCompactLineSymmetric k
  haveI : Nontrivial (Sym[ℂ]^k (ℂ × ℂ)) :=
    ⟨⟨quaternionicLineComplexHighest k, 0, quaternionicLineComplexHighest_ne_zero k⟩⟩
  letI := quaternionicCompactLineCoefficient_irreducible k
  refine ⟨inferInstance, fun S ↦ ?_⟩
  let T : Subrepresentation (quaternionicCompactLineCoefficient k) :=
    ⟨S.toSubmodule, by
      intro g v hv
      rw [← quaternionicCompactLineSymmetric_atOriginalCompact k g]
      exact S.rid_lTensor_coact_mem
        (quaternionicCompactComplexEval 1 (endQuaternionSymplecticHom 1 g)).toLinearMap hv⟩
  rcases eq_bot_or_eq_top T with h | h
  · exact Or.inl (TauCeti.Subcomodule.toSubmodule_eq_bot.mp
      (congrArg Subrepresentation.toSubmodule h))
  · exact Or.inr (TauCeti.Subcomodule.toSubmodule_eq_top.mp
      (congrArg Subrepresentation.toSubmodule h))

end ClassicalFPP.SectionFive
