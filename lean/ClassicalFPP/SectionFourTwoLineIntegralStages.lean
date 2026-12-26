import ClassicalFPP.SectionFourTwoLineWallRefinement
import ClassicalFPP.SectionFourTwoLineBruhatCharacter
import ClassicalFPP.TwistedCoinductionStages

/-! Induction in stages on the two-line intertwining integral. -/

noncomputable section

open Matrix MeasureTheory Representation Langlands.RealCoveringGroups

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

private abbrev SL₂ := RealCoveringGroup.RealSL 2

/-- A scalar character of the two-line special linear group is trivial
on the representatives in the opposite-unipotent intertwining integral. -/
theorem twoLine_character_oppositeUnipotent_rotation {C : Type*} [CommGroup C]
    (χ : SL₂ →* C) (a : ℝ) :
    χ (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2)) = 1 := by
  have hup (t : ℝ) : χ (sl2Unipotent t) = 1 :=
    twoLineBorel_character_unipotent (χ.comp sl2UpperTriangular.subtype) t
  have hlow (t : ℝ) : χ (twoLineOppositeUnipotent t) = 1 := by
    have h : twoLineOppositeUnipotent t * sl2Rotation (Real.pi / 2) =
        sl2Rotation (Real.pi / 2) * sl2Unipotent (-t) := by
      apply Subtype.ext
      simp only [Matrix.SpecialLinearGroup.coe_mul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [twoLineOppositeUnipotent, sl2Rotation, sl2Unipotent,
          Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]
    have he := congrArg χ h
    simp only [map_mul, hup, mul_one] at he
    exact mul_right_cancel (he.trans (one_mul _).symm)
  have hw : sl2Rotation (Real.pi / 2) =
      sl2Unipotent 1 * twoLineOppositeUnipotent (-1) * sl2Unipotent 1 := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [twoLineOppositeUnipotent, sl2Rotation, sl2Unipotent,
        Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hw]
  simp only [map_mul, hup, hlow, mul_one]

/-- Under normalized induction in stages, the opposite-unipotent integral
in the intermediate representation is the ambient integral on the
embedded representatives. The intermediate character is trivial there. -/
theorem twoLine_oppositeUnipotent_integral_inductionInStages
    {B P G V : Type*} [Group B] [Group P] [Group G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (φ : B →* P) (ψ : P →* G) (ι : SL₂ →* P)
    (χ : P →* ℂˣ) (σ : Representation ℂ B V)
    (F : coindV ψ (scalarCharacterTwist χ (coind φ σ))) (g : G) :
    (∫ a : ℝ, (F.val g).val (ι (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2)))) =
      ∫ a : ℝ, (coinducedTwistedTransitivity φ ψ χ σ F).val
        (ψ (ι (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2))) * g) := by
  apply integral_congr_ae
  filter_upwards with a
  rw [coinducedTwistedTransitivity_eval,
    show χ (ι (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2))) = 1 from
      twoLine_character_oppositeUnipotent_rotation (χ.comp ι) a,
    inv_one, Units.val_one, one_smul]


section Transport

variable {B B' P G V : Type*} [Group B] [Group B'] [Group P] [Group G]
  [AddCommGroup V] [Module ℂ V]
  (φ : B →* P) (φ' : B' →* P) (ψ : P →* G) (χ : P →* ℂˣ)
  (σ : Representation ℂ B V) (σ' : Representation ℂ B' V)

private def twistStageMap (T : (coind φ σ).IntertwiningMap (coind φ' σ')) :
    (scalarCharacterTwist χ (coind φ σ)).IntertwiningMap
      (scalarCharacterTwist χ (coind φ' σ')) where
  toLinearMap := T.toLinearMap
  isIntertwining' p := by
    apply LinearMap.ext
    intro f
    change T ((χ p : ℂ) • coind φ σ p f) = (χ p : ℂ) • coind φ' σ' p (T f)
    rw [map_smul, T.isIntertwining]

/-- Coinduce an intermediate intertwiner and transport it to the two
ambient realizations under normalized induction in stages. -/
def coinducedTwistedStageMap (T : (coind φ σ).IntertwiningMap (coind φ' σ')) :
    (coind (ψ.comp φ) (scalarCharacterTwist (χ.comp φ) σ)).IntertwiningMap
      (coind (ψ.comp φ') (scalarCharacterTwist (χ.comp φ') σ')) :=
  (coinducedTwistedTransitivity φ' ψ χ σ').toIntertwiningMap.comp
    ((coindMap ψ (twistStageMap φ φ' χ σ σ' T)).comp
      (coinducedTwistedTransitivity φ ψ χ σ).symm.toIntertwiningMap)

end Transport

/-- If an intermediate intertwiner is given by the normalized rank-one
integral at the identity, its induction to the ambient group has the
same integral at every ambient point. The map on the inducing fibre
may include the scalar normalization and the compact representative. -/
theorem twoLine_inducedStageMap_apply
    {B B' P G V : Type*} [Group B] [Group B'] [Group P] [Group G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (φ : B →* P) (φ' : B' →* P) (ψ : P →* G) (ι : SL₂ →* P) (χ : P →* ℂˣ)
    (σ : Representation ℂ B V) (σ' : Representation ℂ B' V)
    (T : (coind φ σ).IntertwiningMap (coind φ' σ')) (c : V →ₗ[ℂ] V)
    (hT : ∀ f : coindV φ σ, (T f).val 1 =
      c (∫ a : ℝ, f.val (ι (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2)))))
    (f : coindV (ψ.comp φ) (scalarCharacterTwist (χ.comp φ) σ)) (g : G) :
    (coinducedTwistedStageMap φ φ' ψ χ σ σ' T f).val g =
      c (∫ a : ℝ, f.val (ψ (ι (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2))) * g)) := by
  let E := coinducedTwistedTransitivity φ ψ χ σ
  let F := E.symm f
  change (T (F.val g)).val 1 = _
  rw [hT]
  have h := twoLine_oppositeUnipotent_integral_inductionInStages φ ψ ι χ σ F g
  change (∫ a : ℝ, (F.val g).val (ι (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2)))) =
    ∫ a : ℝ, (E F).val (ψ (ι (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2))) * g) at h
  rw [E.apply_symm_apply f] at h
  rw [h]


section OriginalWall

variable {Z J : Type} {n : ℕ} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ)
  (p q : J) (hpq : p ≠ q)
  (hd : ∀ i, d i ≠ 0) (hpqval : |d p| = |d q|)
  (he : Function.Injective (fun i : {j : J // j ≠ q} ↦ |d i.val|))
  (f : Fin 2 ≃ I p ⊕ I q)

local notation "ax" => realSplitTwoLineWallAxes I e p q hpq f
local notation "grades" => lemma47SplitAxis I e d
local notation "Φ" => realSplitTwoLineWallRoot I e d p q hpq hd hpqval he f
local notation "Flag" => symplecticSplitFlagParabolic

/-- In the original symplectic group, inducing the two-line local
intertwiner through a merged split flag gives the ambient integral
over the very same embedded opposite-unipotent representatives. -/
theorem realSplitTwoLineWall_inducedStageMap_apply
    (x x' y : Fin n → ℝ) (hx : Flag x ≤ Flag y) (hx' : Flag x' ≤ Flag y)
    (htie : let z (i : Fin n) := if decide (grades i < 0) then -y i else y i
      z (ax 1) = z (ax 0))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (χ : ↥(Flag y) →* ℂˣ) (σ : Representation ℂ ↥(Flag x) V) (σ' : Representation ℂ ↥(Flag x') V) :
    let φ := Subgroup.inclusion hx
    let φ' := Subgroup.inclusion hx'
    let ψ := (Flag y).subtype
    let ι := realSplitTwoLineWallMergedRoot I e d p q hpq hd hpqval he f y htie
    ∀ (T : (coind φ σ).IntertwiningMap (coind φ' σ')) (c : V →ₗ[ℂ] V),
      (∀ h : coindV φ σ, (T h).val 1 =
        c (∫ a : ℝ, h.val (ι (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2))))) →
      ∀ (F : coindV (ψ.comp φ) (scalarCharacterTwist (χ.comp φ) σ)) (g : Matrix.symplecticGroup (Fin n) ℝ),
        (coinducedTwistedStageMap φ φ' ψ χ σ σ' T F).val g =
          c (∫ a : ℝ, F.val (Φ (twoLineOppositeUnipotent a * sl2Rotation (Real.pi / 2)) * g)) := by
  intro φ φ' ψ ι T c hT F g
  exact twoLine_inducedStageMap_apply φ φ' ψ ι χ σ σ' T c hT F g

end OriginalWall

end ClassicalFPP.SectionFour
