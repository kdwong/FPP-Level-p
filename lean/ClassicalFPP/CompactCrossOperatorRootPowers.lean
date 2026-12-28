import ClassicalFPP.CompactHighestWeightExtension
import ClassicalFPP.HighestTensorPowerPresentation
import ClassicalFPP.RationalCompactCompleteReducibility

noncomputable section

set_option quotPrecheck false

open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "N" => positiveRootSubalgebra D.h D.positiveElement
local notation "U" => UniversalEnvelopingAlgebra ℂ (N)

variable (T T' E : Representations.{u} (P.compactLiePair C.ambientPoints)) [FiniteDimensional ℂ T.V]
  [FiniteDimensional ℂ T'.V] [FiniteDimensional ℂ E.V]

local notation "coeff" => SectionFive.tensorDualHomLinearEquiv T.V E.V

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem compactTensor_action_eq_lie (x : P.k) (t : T.V ⊗[ℂ] E.V) :
    letI := LieRingModule.compLieHom T.V T.action
    letI := LieModule.compLieHom T.V T.action
    letI := LieRingModule.compLieHom E.V E.action
    letI := LieModule.compLieHom E.V E.action
    (tensorProduct T E C.ambientPoints).action x t = ⁅x, t⁆ := by
  letI := LieRingModule.compLieHom T.V T.action
  letI := LieModule.compLieHom T.V T.action
  letI := LieRingModule.compLieHom E.V E.action
  letI := LieModule.compLieHom E.V E.action
  have h : (tensorProduct T E C.ambientPoints).action x =
      LieModule.toEnd ℂ P.k (T.V ⊗[ℂ] E.V) x := by
    apply TensorProduct.ext'
    intro v w
    exact tensorProduct_action_tmul T E C.ambientPoints x v w
  exact LinearMap.congr_fun h t

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a compact tensor intertwiner on a highest vector
and on a specified lowest dual vector has precisely the simple-root
power constraints of the cyclic dual module. -/
theorem exists_compactTensorMorphism_iff_rootPowers
    {I : Type u} (x : I → N) (m : I → ℕ)
    (κ μ : C.Weight) (φ : Module.Dual ℂ T.V)
    (hφ :
      letI := LieRingModule.compLieHom T.V T.action
      letI := LieModule.compLieHom T.V T.action
      ∀ H : D.h, ⁅(H : P.k), φ⁆ = κ H • φ)
    (hT' : T'.IsIrreducible) (v : T'.V) (hv : v ≠ 0)
    (hvμ : C.IsCompactHighestVector T' μ v)
    (w : E.V) (hw : ∀ H : D.h, E.action (H : P.k) w = (μ + κ) H • w)
    (hpresentation :
      letI := LieRingModule.compLieHom T.V T.action
      letI := LieModule.compLieHom T.V T.action
      letI := asModule ℂ (N) (Module.Dual ℂ T.V)
      let J := Submodule.span U (Set.range fun i ↦ (UniversalEnvelopingAlgebra.ι ℂ (x i) : U) ^ m i)
      ∃ e : (U ⧸ J) ≃ₗ[U] Module.Dual ℂ T.V, e (J.mkQ 1) = φ) :
    (∃ b : T' ⟶ tensorProduct T E C.ambientPoints,
      (coeff) (linearMap b v) φ = w) ↔
      ∀ i, ((E.action (x i : P.k)) ^ m i) w = 0 := by
  classical
  letI := LieRingModule.compLieHom T.V T.action
  letI := LieModule.compLieHom T.V T.action
  letI := LieRingModule.compLieHom E.V E.action
  letI := LieModule.compLieHom E.V E.action
  have hnorm : ∀ H : D.h, ∀ X ∈ N, ⁅(H : P.k), X⁆ ∈ N := by
    let S : LieSubmodule ℂ D.h P.k := ⨆ a : Module.Dual ℂ D.h,
      ⨆ (_ : 0 < (a D.positiveElement).re), rootSpace D.h (a : D.h → ℂ)
    exact fun H X hX ↦ S.lie_mem (x := H) (show X ∈ S from hX)
  constructor
  · rintro ⟨b, hb⟩ i
    let b₀ : T'.V →ₗ[ℂ] T.V ⊗[ℂ] E.V := linearMap b
    let t : T.V ⊗[ℂ] E.V := b₀ v
    let f : Module.Dual ℂ T.V →ₗ[ℂ] E.V := (coeff) t
    have ht (X : N) : ⁅(X : P.k), t⁆ = 0 :=
      (C.compactTensor_action_eq_lie T E (X : P.k) t).symm.trans
        (((morphism_intertwines b).1 (X : P.k) v).symm.trans
          ((congrArg b₀ (hvμ.2 X)).trans b₀.map_zero))
    have hcov (X : N) (ψ : Module.Dual ℂ T.V) :
        E.action (X : P.k) (f ψ) = f ⁅(X : P.k), ψ⁆ := by
      let e := SectionFive.tensorDualHomLieEquiv (g := P.k) (M := T.V) (E := E.V)
      have h : ⁅(X : P.k), e t⁆ = 0 :=
        (e.toLieModuleHom.map_lie (X : P.k) t).symm.trans
          ((congrArg e (ht X)).trans (map_zero e))
      have he : E.action (X : P.k) (f ψ) - f ⁅(X : P.k), ψ⁆ = 0 :=
        LinearMap.congr_fun h ψ
      exact sub_eq_zero.mp he
    letI := asModule ℂ (N) (Module.Dual ℂ T.V)
    let J := Submodule.span U (Set.range fun j ↦ (UniversalEnvelopingAlgebra.ι ℂ (x j) : U) ^ m j)
    obtain ⟨e, he⟩ := hpresentation
    let a : U := (UniversalEnvelopingAlgebra.ι ℂ (x i) : U) ^ m i
    have hann : a • φ = 0 := by
      have hJ : a ∈ J := Submodule.subset_span ⟨i, rfl⟩
      have ha : J.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero (p := J)).mpr hJ
      have hq : a • J.mkQ 1 = 0 :=
        (J.mkQ.map_smul a 1).symm.trans ((congrArg J.mkQ (mul_one a)).trans ha)
      calc
        a • φ = a • e (J.mkQ 1) := congrArg (fun z ↦ a • z) he.symm
        _ = e (a • J.mkQ 1) := (e.map_smul a (J.mkQ 1)).symm
        _ = 0 := (congrArg e hq).trans (map_zero e)
    let X := x i
    let A : Module.End ℂ E.V := E.action (X : P.k)
    let u : U := UniversalEnvelopingAlgebra.ι ℂ X
    have hpow (j : ℕ) (ψ : Module.Dual ℂ T.V) : (A ^ j) (f ψ) = f (u ^ j • ψ) := by
      induction j with
      | zero => simp
      | succ j hj =>
        calc
          (A ^ (j + 1)) (f ψ) = A ((A ^ j) (f ψ)) := by
            rw [pow_succ', Module.End.mul_apply]
          _ = A (f (u ^ j • ψ)) := congrArg A hj
          _ = f ⁅(X : P.k), u ^ j • ψ⁆ := hcov X _
          _ = f (u ^ (j + 1) • ψ) := by
            rw [pow_succ', mul_smul, asModule_ι_smul] <;> rfl
    have hb' : f φ = w := hb
    have hw' : (A ^ m i) (f φ) = 0 :=
      (hpow (m i) φ).trans ((congrArg f hann).trans f.map_zero)
    exact (congrArg (fun z : E.V ↦ (A ^ m i) z) hb').symm.trans hw'
  · intro hp
    by_cases hw₀ : w = 0
    · refine ⟨0, ?_⟩
      have hz : linearMap (0 : T' ⟶ tensorProduct T E C.ambientPoints) v = 0 := by
        rw [linearMap_zero, LinearMap.zero_apply]
      rw [hz, map_zero, LinearMap.zero_apply]
      exact hw₀.symm
    have hν (H : D.h) : ⁅(H : P.k), w⁆ = (μ + κ) H • w := hw H
    have hp' (i : I) : (LieModule.toEnd ℂ P.k E.V (x i : P.k) ^ m i) w = 0 := hp i
    obtain ⟨t, ht, htφ⟩ := exists_tensor_highestWeight_of_positivePowerPresentation
      (g := P.k) (M := T.V) (E := E.V) D.h (N) x m κ (μ + κ) φ w hw₀ hnorm hφ hν hp'
      hpresentation
    have ht' : C.IsCompactHighestVector (tensorProduct T E C.ambientPoints) μ t := by
      refine ⟨fun H ↦ ?_, fun X ↦ ?_⟩
      · have hrestrict :
            LieModule.toEnd ℂ P.k (T.V ⊗[ℂ] E.V) (H : P.k) =
              LieModule.toEnd ℂ D.h (T.V ⊗[ℂ] E.V) H := by
          apply TensorProduct.ext'
          intro a b
          change ⁅(H : P.k), a ⊗ₜ[ℂ] b⁆ = ⁅H, a ⊗ₜ[ℂ] b⁆
          simp only [TensorProduct.LieModule.lie_tmul_right] <;> rfl
        refine (C.compactTensor_action_eq_lie T E (H : P.k) t).trans
          ((LinearMap.congr_fun hrestrict t).trans ?_)
        change ⁅H, t⁆ = μ H • t
        simpa only [add_sub_cancel_right] using (LieModule.mem_weightSpace _ _).mp ht.2.1 H
      · exact (C.compactTensor_action_eq_lie T E (X : P.k) t).trans (ht.2.2 X X.property)
    obtain ⟨b, hb⟩ := C.exists_compactMorphism_of_highestVector C.ambient_isLinearlyReductive
      hT' μ hv hvμ (tensorProduct T E C.ambientPoints) t ht'
    exact ⟨b, by rw [hb, htφ]⟩

set_option backward.isDefEq.respectTransparency false in
include C in
/-- A positive root operator raises the grading at each power. -/
theorem compactAction_pow_mem_gradingEigenspace
    (H y : P.k) (a b : ℂ) (w : E.V)
    (hy : ⁅H, y⁆ = a • y) (hw : w ∈ (E.action H).eigenspace b)
    (m : ℕ) :
    ((E.action y) ^ m) w ∈ (E.action H).eigenspace (b + (m : ℂ) * a) := by
  apply Module.End.mem_eigenspace_iff.mpr
  have hw' := Module.End.mem_eigenspace_iff.mp hw
  induction m with
  | zero =>
    simp only [pow_zero, Module.End.one_apply, Nat.cast_zero, zero_mul, add_zero]
    exact hw'
  | succ m hm =>
    rw [pow_succ', Module.End.mul_apply]
    let w₀ := ((E.action y) ^ m) w
    have hc : (E.action H) (E.action y w₀) - (E.action y) (E.action H w₀) =
        a • (E.action y w₀) := by
      have h := LinearMap.congr_fun (E.action.map_lie H y) w₀
      rw [hy, map_smul, Ring.lie_def] at h
      exact h.symm
    change (E.action H) w₀ = (b + (m : ℂ) * a) • w₀ at hm
    change (E.action H) (E.action y w₀) = (b + (m.succ : ℂ) * a) • E.action y w₀
    rw [sub_eq_iff_eq_add] at hc
    rw [hc, hm, map_smul, ← add_smul, Nat.cast_succ]
    ring_nf

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the root-power criterion, a root whose required power exceeds
the highest possible grading can be omitted. -/
theorem exists_compactTensorMorphism_of_gradingBounds
    {I : Type u} (x : I → N) (m : I → ℕ)
    (κ μ : C.Weight) (φ : Module.Dual ℂ T.V)
    (hφ :
      letI := LieRingModule.compLieHom T.V T.action
      letI := LieModule.compLieHom T.V T.action
      ∀ H : D.h, ⁅(H : P.k), φ⁆ = κ H • φ)
    (hT' : T'.IsIrreducible) (v : T'.V) (hv : v ≠ 0)
    (hvμ : C.IsCompactHighestVector T' μ v)
    (w : E.V) (hw : ∀ H : D.h, E.action (H : P.k) w = (μ + κ) H • w)
    (H : P.k) (b : ℂ) (hwgrade : w ∈ (E.action H).eigenspace b)
    (a : I → ℂ) (hxgrade : ∀ i, ⁅H, (x i : P.k)⁆ = a i • (x i : P.k))
    (R : ℝ) (hupper : ∀ z : ℂ, R < z.re → (E.action H).eigenspace z = ⊥)
    (hpow : ∀ i, (b + (m i : ℂ) * a i).re ≤ R →
      ((E.action (x i : P.k)) ^ m i) w = 0)
    (hpresentation :
      letI := LieRingModule.compLieHom T.V T.action
      letI := LieModule.compLieHom T.V T.action
      letI := asModule ℂ (N) (Module.Dual ℂ T.V)
      let J := Submodule.span U (Set.range fun i ↦ (UniversalEnvelopingAlgebra.ι ℂ (x i) : U) ^ m i)
      ∃ e : (U ⧸ J) ≃ₗ[U] Module.Dual ℂ T.V, e (J.mkQ 1) = φ) :
    ∃ f : T' ⟶ tensorProduct T E C.ambientPoints, (coeff) (linearMap f v) φ = w := by
  apply (C.exists_compactTensorMorphism_iff_rootPowers T T' E x m κ μ φ hφ hT' v hv
    hvμ w hw hpresentation).mpr
  intro i
  by_cases hi : (b + (m i : ℂ) * a i).re ≤ R
  · exact hpow i hi
  · have he := C.compactAction_pow_mem_gradingEigenspace E H (x i : P.k)
      (a i) b w (hxgrade i) hwgrade (m i)
    rw [hupper _ (lt_of_not_ge hi)] at he
    exact (Submodule.mem_bot ℂ).mp he

end ClassicalFPP.BottomLayerCartan
