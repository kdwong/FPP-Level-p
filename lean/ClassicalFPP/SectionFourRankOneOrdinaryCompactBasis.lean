import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourRankOneCompactCharacters
import ClassicalFPP.SectionFourZeroCompactReciprocity
import ClassicalFPP.SectionFourTrivialAlgebraicRankOne
import ClassicalFPP.SectionFourZeroFineOccurrence

/-! The evaluation-normalized compact basis of the original algebraic
rank-one principal series. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin 1) ℝ) := isKilling_sp
private local instance :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin 1) ℝ) := isKilling_complexification

local notation "A₀" => compactSymplecticCoordinateAlgebra 1
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "B" => ZeroSignCoordinateAlgebra 1
local notation "P" => originalSymplecticCartanPair 1
local notation "N" => originalZeroFinePrincipalData 1
local notation "χ" k => (((rankOneNativeCharacter) ^ k : GroupLike ℂ A) : A)
local notation "r" => zeroSignRestriction 1

/-- The parity of the inducing character on the original finite Cartan. -/
abbrev rankOneFineSignModule (a : ℤ) : Representations.{0} (zeroSignCartanPair 1) :=
  zeroFineSignModule (zeroSignCartanPair 1) (Multiplicative.ofAdd (fun _ : Fin 1 ↦ (a : ZMod 2)))

theorem rankOneFineSignModule_coact (a : ℤ) (z : ℂ) :
    (rankOneFineSignModule a).coact z = z ⊗ₜ[ℂ] r (χ a) := by
  rw [squareOneGKModule_coact, rankOneNativeCharacter_restriction]

private def rankOneCompactLine (k : ℤ) : TauCeti.Comodule ℂ A ℂ :=
  letI : TauCeti.Comodule ℂ A ℂ := TauCeti.Comodule.trivial
  RationalComodule.twist ((rankOneNativeCharacter) ^ k)

private theorem rankOneCompactLine_coact (k : ℤ) (z : ℂ) :
    (rankOneCompactLine k).coact z = z ⊗ₜ[ℂ] χ k := by
  change z ⊗ₜ[ℂ] ((1 : A) * χ k) = _
  rw [one_mul]

private theorem rankOneCompactLine_corestriction (k : ℤ) (z : ℂ) :
    (corestrictRationalComodule (r).toCoalgHom (rankOneCompactLine k)).coact z = z ⊗ₜ[ℂ] r (χ k) := by
  change TensorProduct.map LinearMap.id (r).toCoalgHom.toLinearMap ((rankOneCompactLine k).coact z) = _
  rw [rankOneCompactLine_coact, TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

private def rankOneCompactLineMap {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation A₀ V) (k : ℤ) (v : V)
    (hv : v ∈ (rankOneNativeCompactCartan c).eigenspace (k : ℂ)) :
    letI := rankOneCompactLine k
    letI := c
    Hom ℂ A ℂ V := by
  have h := (rankOneNativeCompactCartan_eigenspace_iff c k v).mp hv
  letI := rankOneCompactLine k
  letI := c
  refine ⟨LinearMap.toSpanSingleton ℂ V v, LinearMap.ext fun z ↦ ?_⟩
  rw [LinearMap.comp_apply, rankOneCompactLine_coact, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul, h, TensorProduct.smul_tmul']

private abbrev restrictedSignHom (c d : TauCeti.Comodule ℂ B ℂ) :=
  @TauCeti.Comodule.Hom ℂ B ℂ ℂ _ _ _ _ _ _ c _ _ d

/-- Compact reciprocity for a weight line only uses the evaluation
identity and the two restricted characters. -/
private theorem rankOne_weight_of_evaluation
    (a k : ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (C : RationalRepresentation A₀ V) (ε : V →ₗ[ℂ] ℂ) (D : TauCeti.Comodule ℂ B ℂ)
    (hd : ∀ z, D.coact z = z ⊗ₜ[ℂ] r (χ a))
    (heval : let _ := rankOneCompactLine k
             let _ := C
             let _ := corestrictRationalComodule (r).toCoalgHom (rankOneCompactLine k)
             let _ := D
             ∃ F : Hom ℂ A ℂ V ≃ₗ[ℂ] restrictedSignHom
                 (corestrictRationalComodule (r).toCoalgHom (rankOneCompactLine k)) D, ∀ f z, F f z = ε (f z)) :
    let U := (rankOneNativeCompactCartan C).eigenspace (k : ℂ)
    Function.Injective (ε.comp U.subtype) ∧
      (k % 2 = a % 2 → Function.Surjective (ε.comp U.subtype)) ∧
      (k % 2 ≠ a % 2 → U = ⊥) := by
  intro U
  let c := rankOneCompactLine k
  let c' := corestrictRationalComodule (r).toCoalgHom c
  letI := c
  letI := c'
  letI := C
  letI := D
  have hc' (z : ℂ) : c'.coact z = z ⊗ₜ[ℂ] r (χ k) := rankOneCompactLine_corestriction k z
  obtain ⟨F, hF⟩ := heval
  have hline (v : U) : ∀ z : ℂ, rankOneCompactLineMap C k v.val v.property z = z • v.val :=
    fun _ ↦ rfl
  have hz (v : U) (hv : ε v.val = 0) : v = 0 := by
    let f := rankOneCompactLineMap C k v.val v.property
    have hf : F f = 0 := by
      apply DFunLike.ext
      intro z
      change F f z = 0
      refine (hF f z).trans ?_
      rw [show f z = z • v.val from hline v z, map_smul, hv, smul_zero]
    have hf' : f = 0 := F.injective (hf.trans (map_zero F).symm)
    apply Subtype.ext
    change v.val = (0 : V)
    have h := DFunLike.congr_fun hf' (1 : ℂ)
    simpa only [f, hline, one_smul, Hom.zero_apply] using h
  refine ⟨LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr ?_), ?_, ?_⟩
  · intro v hv
    exact hz v (LinearMap.mem_ker.mp hv)
  · intro hpar z
    have hχ := (rankOneNativeCharacter_restriction_eq_iff k a).mpr hpar
    let i : restrictedSignHom c' D :=
       @TauCeti.Comodule.Hom.mk ℂ B ℂ ℂ _ _ _ _ _ _ c' _ _ D LinearMap.id (by
      apply LinearMap.ext
      intro x
      change LinearMap.id.rTensor B (c'.coact x) = D.coact x
      rw [hc', hd, LinearMap.rTensor_tmul,
        LinearMap.id_apply, hχ])
    let f := F.symm i
    have hf := f.map_coact_apply (1 : ℂ)
    change f.toLinearMap.rTensor A (c.coact 1) = C.coact (f 1) at hf
    rw [show c.coact (1 : ℂ) = 1 ⊗ₜ[ℂ] χ k from rankOneCompactLine_coact k 1,
      LinearMap.rTensor_tmul] at hf
    have hv : f 1 ∈ U := (rankOneNativeCompactCartan_eigenspace_iff C k _).mpr hf.symm
    refine ⟨z • ⟨f 1, hv⟩, ?_⟩
    have hs : ε (f 1) = 1 := by
      have hEval : (F f 1 : ℂ) = ε (f 1) := hF f 1
      have hAtOne : (F f 1 : ℂ) = (1 : ℂ) :=
        congrArg (fun g : restrictedSignHom c' D ↦ (g 1 : ℂ)) (F.apply_symm_apply i)
      exact hEval.symm.trans hAtOne
    change ε (z • f 1) = z
    rw [map_smul, hs, smul_eq_mul, mul_one]
  · intro hpar
    apply (Submodule.eq_bot_iff U).mpr
    intro v hv
    let x : U := ⟨v, hv⟩
    let f := rankOneCompactLineMap C k v hv
    have he := @TauCeti.Comodule.Hom.map_coact_apply ℂ B ℂ ℂ _ _ _ _ _ _ c' _ _ D (F f) (1 : ℂ)
    rw [hc', TensorProduct.map_tmul, LinearMap.id_apply] at he
    have hZ : D.coact (F f 1) = (F f 1 : ℂ) ⊗ₜ[ℂ] r (χ a) :=
      hd (F f 1)
    let z : ℂ := F f 1
    have he' : z ⊗ₜ[ℂ] r (χ k) = z ⊗ₜ[ℂ] r (χ a) := he.trans hZ
    have h : z • r (χ k) = z • r (χ a) := congrArg (TensorProduct.lid ℂ B) he'
    have hEval : z = ε v := by
      calc
        _ = ε (f 1) := hF f 1
        _ = ε v := congrArg ε (by simpa only [one_smul] using hline x (1 : ℂ))
    rw [hEval] at h
    have hv₀ : ε v = 0 := by
      by_contra hn
      have hhw : ε v • (r (χ k) - r (χ a)) = 0 := by rw [smul_sub, h, sub_self]
      exact hpar ((rankOneNativeCharacter_restriction_eq_iff k a).mp
        (sub_eq_zero.mp ((smul_eq_zero.mp hhw).resolve_left hn)))
    exact congrArg Subtype.val (hz x hv₀)

set_option maxHeartbeats 900000 in
/-- Evaluation is injective on every compact weight space. For the
inducing parity it is surjective, and the other weight spaces vanish. -/
theorem rankOneOrdinaryCompact_weightEvaluation
    (a k : ℤ) (ν : Module.Dual ℂ (Fin 1 → ℂ)) :
    let Z := rankOneFineSignModule a
    let X := (N).principal Z ν
    let H := rankOneNativeCompactCartan X.coaction
    let ε : X.V →ₗ[ℂ] ℂ :=
      (N).induction.parameterEvaluation (P).preservesBracket ((N).split.character ν) Z
    let U := H.eigenspace (k : ℂ)
    Function.Injective (ε.comp U.subtype) ∧
      (k % 2 = a % 2 → Function.Surjective (ε.comp U.subtype)) ∧
      (k % 2 ≠ a % 2 → U = ⊥) := by
  intro Z X H ε U
  exact rankOne_weight_of_evaluation a k X.coaction ε Z.coaction
    (rankOneFineSignModule_coact a)
    (zeroPrincipal_exists_evaluationEquiv (rankOneCompactLine k) Z ν)

set_option maxHeartbeats 900000 in
/-- The basis is indexed by the weights of the inducing parity and is
normalized by identity evaluation. This is the basis of the actual
ordinary algebraic rank-one principal series. -/
theorem rankOneOrdinaryCompact_exists_basis (a : ℤ) (ν : Module.Dual ℂ (Fin 1 → ℂ)) :
    let Z := rankOneFineSignModule a
    let X := (N).principal Z ν
    let H := rankOneNativeCompactCartan X.coaction
    let ε : X.V →ₗ[ℂ] ℂ :=
      (N).induction.parameterEvaluation (P).preservesBracket ((N).split.character ν) Z
    ∃ e : (ℤ →₀ ℂ) ≃ₗ[ℂ] X.V,
      (∀ k, ε (e (rankOneCompactWeightVector k)) = 1) ∧
      H.comp e.toLinearMap = e.toLinearMap.comp (rankOneCompactCartan a) := by
  intro Z X H ε
  apply exists_rankOneCompact_basis_of_evaluation a H ε
  · apply top_unique
    rw [← rankOneNativeCompactCartan_span X.coaction]
    refine iSup_le fun k ↦ ?_
    obtain ⟨_, _, hz⟩ := rankOneOrdinaryCompact_weightEvaluation a k ν
    by_cases he : k % 2 = a % 2
    · have hk : a + 2 * ((k - a) / 2) = k := by omega
      exact le_iSup_of_le ((k - a) / 2) (by rw [hk])
    · rw [hz he]
      exact bot_le
  · intro k
    obtain ⟨hi, hs, _⟩ := rankOneOrdinaryCompact_weightEvaluation a (a + 2 * k) ν
    exact ⟨hi, hs (by omega)⟩

end ClassicalFPP.SectionFour
