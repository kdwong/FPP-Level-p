import ClassicalFPP.ParabolicCompactPBW
import ClassicalFPP.RationalCoinducedInfinitesimalCharacter
import ClassicalFPP.RightCohomologicalFunctor
import ClassicalFPP.RationalPointSeparation
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1600000

open Langlands.RealCoveringGroups LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (Z : Representations.{u} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
private abbrev normalizedCoinducedHere : Representations.{u} Q.ambientPair :=
  Q.normalizedCoinduced.{u, u, u} Z

local notation "X" => normalizedCoinducedHere Q Z
local notation "N" => Q.normalizedParabolic Z
local notation "ε" => Q.normalizedCoinductionCounit Z
local notation "D" => EnvelopingCoinduction.action Q.q (N).action
local notation "e" => EnvelopingCoinduction.counit Q.q (N).action
local notation "F" => RationalCoinduction.toEnveloping Q.q N Q.ambient_preservesBracket

set_option backward.isDefEq.respectTransparency false in
/-- Opposite-nilradical evaluation in normalized rational coinduction agrees
with restriction of the corresponding enveloping-algebra functional. -/
theorem normalizedCoinduction_evaluation_eq (a : U 𝔤) (v : (X).V) :
    ε (ρ (X).action a v) = F v a := by
  have h := congrArg e
    (RationalAdjunction.coefficientMap_enveloping.{u, u} (P := Q.ambientPair)
      (Q := Q.parabolicPair) N Q.ambient_preservesBracket D e a v)
  change ε (ρ (X).action a v) = e (ρ D a (F v)) at h
  rw [h]
  have hlift : ρ D = Algebra.lsmul ℂ ℂ (envelopingCoinduced Q.q (N).action) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change (ρ D) (UniversalEnvelopingAlgebra.ι ℂ x) = D x
    exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ D x
  rw [hlift]
  change F v (1 * a) = F v a
  exact congrArg (fun b : U 𝔤 ↦ F v b) (one_mul a)

set_option backward.isDefEq.respectTransparency false in
/-- The evaluations on the enveloping algebra of the opposite nilradical
separate vectors in normalized rational coinduction. -/
theorem normalizedCoinduction_oppositeEvaluation_separates {v : (X).V}
    (h : ∀ a : U Q.oppositeRadical, ε (ρ (X).action (inc Q.oppositeRadical.incl a) v) = 0) :
    v = 0 := by
  apply RationalCoinduction.toEnveloping_injective Q.q N Q.ambient_preservesBracket
  rw [map_zero]
  apply ModuleCat.CoextendScalars.ext
  apply LinearMap.ext
  intro b
  change F v b = 0
  obtain ⟨t, rfl⟩ := (LieSubalgebra.mulEquiv Q.q Q.oppositeRadical
    Q.isCompl_parabolic_oppositeRadical).surjective b
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact map_zero _
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | tmul a b =>
    rw [LieSubalgebra.mulEquiv_tmul, EnvelopingCoinduction.eval_mul]
    have hb : F v (inc Q.oppositeRadical.incl b) = 0 :=
      (Q.normalizedCoinduction_evaluation_eq Z _ v).symm.trans (h b)
    exact (congrArg (ρ (N).action a) hb).trans (map_zero _)

local instance : TauCeti.Comodule ℂ B (U Q.oppositeRadical) :=
  Q.oppositeRadicalEnvelopingCoaction
local instance : TauCeti.Comodule ℂ B (X).V := (X).coaction
local instance : TauCeti.Comodule ℂ B (N).V := (N).coaction
local instance : TauCeti.Comodule ℂ B (U Q.oppositeRadical ⊗[ℂ] (X).V) :=
  tensor ℂ B (U Q.oppositeRadical) (X).V

set_option backward.isDefEq.respectTransparency false in
/-- Opposite-nilradical evaluation is equivariant for the compact Levi group.
The target has the determinant twist used in normalized coinduction. -/
def normalizedCoinduction_oppositeEvaluation :
    Hom ℂ B (U Q.oppositeRadical ⊗[ℂ] (X).V) (N).V := by
  letI : TauCeti.Comodule ℂ B (U 𝔤) := Q.ambientEnvelopingCoaction
  letI : TauCeti.Comodule ℂ B (U 𝔤 ⊗[ℂ] (X).V) := tensor ℂ B (U 𝔤) (X).V
  have hcov : ∀ x v, (X).coact ((X).action x v) =
      (TensorProduct.lift (X).action.toLinearMap).rTensor B
        (tensorCombine (Q.ambientPair.adjoint.coact x ⊗ₜ[ℂ] (X).coact v)) := by
    let _ := Q.ambientPair.adjoint
    let _ := tensor ℂ B 𝔤 (X).V
    obtain ⟨a, ha⟩ := (X).covariance
    intro x v
    have he := (a.map_coact_apply (x ⊗ₜ[ℂ] v)).symm
    change (X).coact (a.toLinearMap (x ⊗ₜ[ℂ] v)) =
      a.toLinearMap.rTensor B
        (tensorCombine (Q.ambientPair.adjoint.coact x ⊗ₜ[ℂ] (X).coact v)) at he
    rwa [ha] at he
  let J : Hom ℂ B (U Q.oppositeRadical) (U 𝔤) :=
    ⟨(inc Q.oppositeRadical.incl).toLinearMap,
      EnvelopingCoaction.natural Q.oppositeRadicalCoaction Q.oppositeRadical_preservesBracket
        Q.ambientPair.adjoint Q.ambient_preservesBracket Q.oppositeRadical.incl
        Q.oppositeRadical_adjoint⟩
  let A : Hom ℂ B (U 𝔤 ⊗[ℂ] (X).V) (X).V :=
    ⟨TensorProduct.lift (ρ (X).action).toLinearMap,
      EnvelopingCoaction.action_rational Q.ambientPair.adjoint Q.ambient_preservesBracket
        (X).coaction (X).action hcov⟩
  let E : Hom ℂ B (X).V (N).V :=
    ⟨ε, (Q.normalizedCoinductionCounit_intertwines Z).2.symm⟩
  exact E.comp (A.comp (Hom.tensorMap J (Hom.id ℂ B (X).V)))

theorem normalizedCoinduction_oppositeEvaluation_tmul (a : U Q.oppositeRadical) (v : (X).V) :
    Q.normalizedCoinduction_oppositeEvaluation Z (a ⊗ₜ[ℂ] v) =
      ε (ρ (X).action (inc Q.oppositeRadical.incl a) v) := rfl


section PBW

open TauCeti.UniversalEnvelopingAlgebra

local notation "L" => Q.oppositeRadical
local notation "c" => Q.oppositeRadicalCoaction
local notation "ι" => _root_.UniversalEnvelopingAlgebra.ι ℂ
local notation "S" => pbwFiltration ℂ L

private def oppositeEnvelopingAtPoint (p : B →ₐ[ℂ] ℂ) : U L →ₐ[ℂ] U L :=
  (Algebra.TensorProduct.rid ℂ ℂ (U L)).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℂ (U L)) p).comp
      (EnvelopingCoaction.algebraMap c Q.oppositeRadical_preservesBracket))

private theorem oppositeEnvelopingAtPoint_apply (p : B →ₐ[ℂ] ℂ) (a : U L) :
    Q.oppositeEnvelopingAtPoint p a = atPoint p Q.oppositeRadicalEnvelopingCoaction a := by
  change (Algebra.TensorProduct.rid ℂ ℂ (U L))
      (Algebra.TensorProduct.map (AlgHom.id ℂ (U L)) p
        (Q.oppositeRadicalEnvelopingCoaction.coact a)) =
      LinearMap.tensorComponent p.toLinearMap (Q.oppositeRadicalEnvelopingCoaction.coact a)
  generalize Q.oppositeRadicalEnvelopingCoaction.coact a = t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact map_zero _
  | tmul a b => rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.rid_tmul,
      LinearMap.tensorComponent_tmul]; rfl
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem oppositeEnvelopingAtPoint_ι (p : B →ₐ[ℂ] ℂ) (x : L) :
    Q.oppositeEnvelopingAtPoint p (ι x) = ι (atPoint p c x) := by
  rw [Q.oppositeEnvelopingAtPoint_apply]
  change LinearMap.tensorComponent p.toLinearMap
      (EnvelopingCoaction.algebraMap c Q.oppositeRadical_preservesBracket (ι x)) =
    (ι : L →ₗ⁅ℂ⁆ U L).toLinearMap (LinearMap.tensorComponent p.toLinearMap ((c).coact x))
  rw [EnvelopingCoaction.algebraMap_ι]
  exact LinearMap.tensorComponent_map p.toLinearMap
    (ι : L →ₗ⁅ℂ⁆ U L).toLinearMap LinearMap.id _

/-- Each step of the opposite-nilradical PBW filtration is a compact
Levi subcomodule. -/
def oppositeRadicalPBWSubcomodule (hB : AlgebraicPointsSeparate B) (n : ℕ) :
    TauCeti.Subcomodule ℂ B (U L) := by
  apply subcomoduleOfAlgebraicPoints hB Q.oppositeRadicalEnvelopingCoaction (S n)
  intro p a ha
  let f := Q.oppositeEnvelopingAtPoint p
  let I := LinearMap.range (ι : L →ₗ⁅ℂ⁆ U L).toLinearMap
  have hr : I.map f.toLinearMap ≤ I := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨atPoint p c x, (Q.oppositeEnvelopingAtPoint_ι p x).symm⟩
  have h₁ : (1 ⊔ I : Submodule ℂ (U L)).map f.toLinearMap ≤ 1 ⊔ I := by
    rw [Submodule.map_sup, Submodule.map_one]
    exact sup_le_sup_left hr _
  rw [← Q.oppositeEnvelopingAtPoint_apply]
  have hmap : (S n).map f.toLinearMap ≤ S n := by
    rw [pbwFiltration_eq_pow, Submodule.map_pow]
    exact pow_le_pow_left' h₁ n
  exact hmap ⟨a, ha, rfl⟩

theorem oppositeRadicalPBWSubcomodule_finite (hB : AlgebraicPointsSeparate B) (n : ℕ) :
    Module.Finite ℂ (Q.oppositeRadicalPBWSubcomodule hB n) := by
  change Module.Finite ℂ (S n)
  apply Module.Finite.iff_fg.mpr
  rw [pbwFiltration_eq_pow]
  apply Submodule.FG.pow
  apply Submodule.FG.sup
  · rw [Submodule.one_eq_span]
    exact Submodule.fg_span_singleton _
  · exact Module.Finite.iff_fg.mp (Module.Finite.range (ι : L →ₗ⁅ℂ⁆ U L).toLinearMap)

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero compact Levi coefficient in the normalized coinduction yields
a nonzero map to the twisted inducing module after tensoring with a finite
step of the opposite-nilradical PBW filtration. -/
theorem exists_finite_oppositeEvaluation (hB : AlgebraicPointsSeparate B)
    {W : Type u} [AddCommGroup W] [Module ℂ W]
    [TauCeti.Comodule ℂ B W] (f : Hom ℂ B W (X).V) (w : W) (hw : f w ≠ 0) :
    ∃ n : ℕ, let E := Q.oppositeRadicalPBWSubcomodule hB n
      letI := tensor ℂ B E W
      ∃ (φ : Hom ℂ B (E ⊗[ℂ] W) (N).V) (a : E), φ (a ⊗ₜ[ℂ] w) ≠ 0 := by
  classical
  have hex : ∃ a : U L, Q.normalizedCoinduction_oppositeEvaluation Z (a ⊗ₜ[ℂ] f w) ≠ 0 := by
    by_contra! h
    apply hw
    apply Q.normalizedCoinduction_oppositeEvaluation_separates Z
    intro a
    rw [← Q.normalizedCoinduction_oppositeEvaluation_tmul Z]
    exact h a
  obtain ⟨a, ha⟩ := hex
  obtain ⟨n, hn⟩ := exists_mem_pbwFiltration ℂ L a
  let E := Q.oppositeRadicalPBWSubcomodule hB n
  letI := tensor ℂ B E W
  refine ⟨n, (Q.normalizedCoinduction_oppositeEvaluation Z).comp
    (Hom.tensorMap (TauCeti.Subcomodule.subtype E) f), ⟨a, hn⟩, ?_⟩
  exact ha

end PBW

end ClassicalFPP.ProperThetaStableParabolic
