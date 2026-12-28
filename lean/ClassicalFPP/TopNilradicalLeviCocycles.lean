import ClassicalFPP.TopNilradicalCohomology
import ClassicalFPP.DeterminantIsotypicUntwist
import ClassicalFPP.ComoduleHomCongr

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
universe u v

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (P.k.comap Q.u.incl).toSubmodule
local notation "R" => Q.noncompactRadicalDegree
local notation "L" => (⋀[ℂ]^R T)
local notation "χ" => Q.noncompactDeterminantCharacter hC hB
local notation "dT" => Q.transverseRadicalCoaction hB hC
local notation "dL" => exteriorPowerComodule (dT) R

set_option maxHeartbeats 800000 in
/-- The determinant character on the transverse quotient is the character
of the actual noncompact radical. -/
theorem transverseRadicalDeterminant_atPoint (p : B →ₐ[ℂ] ℂ) (v : L) :
    atPoint p (dL) v = p (χ : B) • v := by
  let e := (Q.transverseRadicalEquivNoncompact).symm
  let c := Q.noncompactRadicalCoaction hC hB
  let q := (N).toSubmodule.mkQ
  let i := Q.noncompactRadicalSubspace.subtype
  have he (x : Q.noncompactRadicalSubspace) :
      atPoint p (dT) (e x) = e (atPoint p c x) := by
    change atPoint p (dT) (q (i x)) = q (i (atPoint p c x))
    exact (atPoint_natural p q (Q.transverseRadicalCoaction_projection hB hC) (i x)).trans
      (congrArg (fun y ↦ q y) (atPoint_natural p i (Q.noncompactRadicalCoaction_inclusion hC hB) x))
  have hc : atPoint p (dT) = e.conj (atPoint p c) := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := e.surjective v
    rw [he]
    change _ = e (atPoint p c (e.symm (e x)))
    rw [e.symm_apply_apply]
  have hdet : (atPoint p (dT)).det = p (χ : B) := by
    rw [hc]
    change (e.toLinearMap.comp ((atPoint p c).comp e.symm.toLinearMap)).det = _
    rw [LinearMap.det_conj, Q.noncompactDeterminantCharacter_atPoint]
  have h (n : ℕ) (hn : n = Module.finrank ℂ T) (w : ⋀[ℂ]^n T) :
      atPoint p (exteriorPowerComodule (dT) n) w = p (χ : B) • w := by
    subst n
    rw [exteriorPower_atPoint, topExteriorMap_eq_det, hdet]
    rfl
  exact h R Q.transverseRadical_finrank.symm v

variable (X : Representations.{u} Q.ambientPair)

local notation "J" => Q.nilradicalComplexAtLevi hB X
local notation "F" => Q.nilradicalCochainFiltration hB X
local notation "S" => Q.nilradicalCochainFiltrationSubcomodule hB X hC
local notation "Gr" => Cochain N (L →ₗ[ℂ] X.V) 0
local notation "dGr" => Q.gradedNilradicalCochainCoaction hB X hC 0 R
local notation "π" => Q.nilradicalGradeProjection hB X hC Q.transverseRadicalSection
  Q.transverseRadicalSection_mkQ 0 R

theorem topNilradicalGradeProjection_bijective :
    letI := ((J).term (0 + R)).coaction
    letI := (S (0 + R) R).instComodule
    letI := dGr
    Function.Bijective (π) := by
  let _ := ((J).term (0 + R)).coaction
  let _ := (S (0 + R) R).instComodule
  let _ := dGr
  refine ⟨(injective_iff_map_eq_zero (π).toLinearMap).mpr ?_,
    Q.nilradicalGradeProjection_surjective hB X hC Q.transverseRadicalSection
      Q.transverseRadicalSection_mkQ 0 R⟩
  intro z hz
  apply Subtype.ext
  have hm := (Q.nilradicalMixedRestriction_eq_zero_iff hB X Q.transverseRadicalSection
    Q.transverseRadicalSection_mkQ 0 R z.property).mp hz
  rw [Q.nilradicalCochainFiltration_eq_bot_above hB X _ _ (Nat.lt_succ_self _), Submodule.mem_bot] at hm
  exact hm

variable {U : Type v} [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ B U)
local notation "cχ" => (letI := c; twist (V := U) (χ))

set_option maxHeartbeats 1300000 in
private theorem exists_topGrade_map_of_twistedMap
    (g : letI := cχ; letI := X.coaction; Hom ℂ B U X.V) (hg : Function.Injective g)
    (hN : ∀ (x : N) v, X.action (Q.u.incl x) (g v) = 0) :
    letI := c
    letI := dGr
    ∃ (φ : L ≃ₗ[ℂ] ℂ) (f : Hom ℂ B U Gr), Function.Injective f ∧
      (∀ v (t : L), f v 0 t = φ t • g v) ∧
      ∀ (x : N) v (t : L), X.action (Q.u.incl x) (f v 0 t) = 0 := by
  let _ := c
  let _ := X.coaction
  let _ := dGr
  let _ : FiniteDimensional ℂ L := Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower R)
  have hL : Module.finrank ℂ L = 1 := by
    rw [exteriorPower.finrank_eq, Q.transverseRadical_finrank, Nat.choose_self]
  let φ : L ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ (hL.trans (Module.finrank_self ℂ).symm)
  let A : U →ₗ[ℂ] (L →ₗ[ℂ] X.V) :=
    { toFun := fun v ↦ φ.toLinearMap.smulRight (g v)
      map_add' := fun v w ↦ LinearMap.ext fun t ↦ by
        change φ t • g (v + w) = φ t • g v + φ t • g w
        rw [map_add, smul_add]
      map_smul' := fun a v ↦ LinearMap.ext fun t ↦ by
        change φ t • g (a • v) = a • (φ t • g v)
        rw [map_smul, smul_comm] }
  let e₀ : (L →ₗ[ℂ] X.V) ≃ₗ[ℂ] Gr := AlternatingMap.constLinearEquivOfIsEmpty
  let f : U →ₗ[ℂ] Gr := e₀.toLinearMap.comp A
  have hf (v : U) (x : Fin 0 → N) (t : L) : f v x t = φ t • g v := rfl
  refine ⟨φ, ⟨f, ?_⟩, ?_, fun v t ↦ hf v 0 t, ?_⟩
  · apply colinear_of_algebraicPoints hB
    intro p v
    let q := toConv p
    apply AlternatingMap.ext
    intro x
    apply LinearMap.ext
    intro t
    have he : atPoint p X.coaction (g v) = g (atPoint p (cχ) v) := by
      let _ := cχ
      exact atPoint_natural p g.toLinearMap g.map_coact v
    have hg' : atPoint p X.coaction (g v) = p (χ : B) • g (atPoint p c v) := by
      letI : TauCeti.Comodule ℂ B U := cχ
      letI : TauCeti.Comodule ℂ B X.V := X.coaction
      let g₀ : U →ₗ[ℂ] X.V := g.toLinearMap
      exact he.trans ((congrArg (fun w : U ↦ g₀ w) (twist_atPoint (χ) c p v)).trans
        (g₀.map_smul (p (χ : B)) (atPoint p c v)))
    have hφ : p (χ : B) • φ (atPoint (q⁻¹).ofConv (dL) t) = φ t := by
      rw [← map_smul, ← Q.transverseRadicalDeterminant_atPoint hC hB]
      change φ (atPoint q.ofConv (dL) (atPoint (q⁻¹).ofConv (dL) t)) = _
      rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne]
    let hL := homComodule (dL) X.coaction hB
    let x' := (atPoint (q⁻¹).ofConv (Q.compactRadicalComodule hC hB)) ∘ x
    let t' := atPoint (q⁻¹).ofConv (dL) t
    have h₁ : atPoint q.ofConv dGr (f v) x t = atPoint q.ofConv hL (f v x') t :=
      congrArg (fun k : Gr ↦ k x t)
        (cochainComodule_atPoint (Q.compactRadicalComodule hC hB) hL hB q 0 (f v))
    have h₂ : atPoint q.ofConv hL (f v x') t = atPoint p X.coaction (f v x' t') :=
      homComodule_atPoint (dL) X.coaction hB q (f v x') t
    have h₃ : atPoint p X.coaction (f v x' t') = φ t' • atPoint p X.coaction (g v) :=
      (congrArg (fun k ↦ atPoint p X.coaction k) (hf v x' t')).trans (map_smul _ _ _)
    change f (atPoint p c v) x t = atPoint q.ofConv dGr (f v) x t
    symm
    calc
      _ = φ t' • atPoint p X.coaction (g v) := h₁.trans (h₂.trans h₃)
      _ = φ t' • (p (χ : B) • g (atPoint p c v)) := congrArg (fun k ↦ φ t' • k) hg'
      _ = (p (χ : B) • φ t') • g (atPoint p c v) :=
        (smul_comm (φ t') (p (χ : B)) _).trans (smul_assoc _ _ _).symm
      _ = φ t • g (atPoint p c v) := congrArg (fun k : ℂ ↦ k • g (atPoint p c v)) hφ
      _ = _ := (hf _ _ _).symm
  · intro v w h
    apply hg
    have e := congrArg (fun a : Gr ↦ a 0 (φ.symm 1)) h
    change f v 0 (φ.symm 1) = f w 0 (φ.symm 1) at e
    simpa only [hf, φ.apply_symm_apply, one_smul] using e
  · intro x v t
    change X.action (Q.u.incl x) (f v 0 t) = 0
    rw [hf, map_smul, hN, smul_zero]

set_option maxHeartbeats 2000000 in
/-- An injective determinant-twisted compact Levi map with values
annihilated by the compact nilradical yields an injective map from
the untwisted type to the top filtered nilradical cocycles. -/
theorem exists_topNilradicalCocycleMap_of_twistedMap_with_evaluation
    (g : letI := cχ; letI := X.coaction; Hom ℂ B U X.V) (hg : Function.Injective g)
    (hN : ∀ (x : N) v, X.action (Q.u.incl x) (g v) = 0) :
    letI := c
    letI := ((J).term (0 + R)).coaction
    ∃ (φ : L ≃ₗ[ℂ] ℂ) (f : Hom ℂ B U ((J).term (0 + R)).V), Function.Injective f ∧
      (∀ v, f v ∈ F (0 + R) R ∧ (J).d (0 + R) (f v) = 0) ∧
      ∀ v (t : L), mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection 0 R
        (Q.nilradicalCochainEval hB X (0 + R) (f v)) 0 t = φ t • g v := by
  let _ := c
  let _ := ((J).term (0 + R)).coaction
  let _ := (S (0 + R) R).instComodule
  let _ := dGr
  obtain ⟨φ, a, ha, haE, haN⟩ := Q.exists_topGrade_map_of_twistedMap hC hB X c g hg hN
  let e := LinearEquiv.ofBijective (π).toLinearMap (Q.topNilradicalGradeProjection_bijective hC hB X)
  let s := comoduleInverse e (π).map_coact
  let f := (S (0 + R) R).subtype.comp (s.comp a)
  refine ⟨φ, f, Subtype.val_injective.comp (e.symm.injective.comp ha), ?_, ?_⟩
  · intro v
    have hf : f v ∈ F (0 + R) R := (s (a v)).property
    refine ⟨hf, (Q.topNilradicalCycle_iff hB X (f v) hf).mpr ?_⟩
    intro x t
    have he : (π) (s (a v)) = a v := e.apply_symm_apply (a v)
    have he' := congrArg (fun u : Gr ↦ X.action (Q.u.incl x) (u 0 t)) he
    exact he'.trans (haN x v t)
  · intro v t
    have he : (π) (s (a v)) = a v := e.apply_symm_apply (a v)
    exact (congrArg (fun u : Gr ↦ u 0 t) he).trans (haE v t)

/-- The injective cocycle map obtained from a determinant-twisted compact
Levi map whose values are annihilated by the compact nilradical. -/
theorem exists_topNilradicalCocycleMap_of_twistedMap
    (g : letI := cχ; letI := X.coaction; Hom ℂ B U X.V) (hg : Function.Injective g)
    (hN : ∀ (x : N) v, X.action (Q.u.incl x) (g v) = 0) :
    letI := c
    letI := ((J).term (0 + R)).coaction
    ∃ f : Hom ℂ B U ((J).term (0 + R)).V, Function.Injective f ∧
      ∀ v, f v ∈ F (0 + R) R ∧ (J).d (0 + R) (f v) = 0 := by
  obtain ⟨_, f, hfi, hf, _⟩ :=
    Q.exists_topNilradicalCocycleMap_of_twistedMap_with_evaluation hC hB X c g hg hN
  exact ⟨f, hfi, hf⟩

end ClassicalFPP.ProperThetaStableParabolic
