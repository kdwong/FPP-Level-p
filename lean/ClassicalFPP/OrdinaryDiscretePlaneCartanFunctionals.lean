import ClassicalFPP.OrdinaryLinearLeviCoordinates
import ClassicalFPP.SectionFourPlaneOriginalReflection
import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality

/-! Lowest Cartan coefficients of the prescribed tensor of discrete planes. -/

noncomputable section

open Module LieAlgebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction

open SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

namespace DiscretePlaneTensorRealization

variable {B g I : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [Fintype I] [DecidableEq I] {P : GKCoordinates B g} [P.Presentation] {Z : Representations P}
    {k : I → ℕ} {plane : I → g →ₗ⁅ℂ⁆ planeLie}
    {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B} {chi : GroupLike ℂ B}
    (R : DiscretePlaneTensorRealization Z k plane compact chi)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ Z.action

/-- The tensor coefficient at the lowest index in each of the
chosen positive or negative discrete-series strings. -/
def lowestCoefficient (ε : I → Bool) : Z.V →ₗ[ℂ] ℂ :=
  R.basis.coord (fun i ↦ (ε i, 0))

private theorem action_one_plane (i : I) (x : g)
    (hother : ∀ j, j ≠ i → plane j x = 0) (t : I → Bool × ℕ) :
    Z.action x (R.basis t) =
      Finsupp.linearCombination ℂ (fun w : Bool × ℕ ↦ R.basis (Function.update t i w))
        (planeDiscreteLieAction (k i) (plane i x) (planeDiscreteBasis (t i).1 (t i).2)) := by
  rw [R.lie, Finset.sum_eq_single i]
  · intro j _ hj
    rw [hother j hj, map_zero, LinearMap.zero_apply, map_zero]
  · simp

private theorem basisCoord_eq_ite (t u : I → Bool × ℕ) :
    R.basis.coord u (R.basis t) = if t = u then 1 else 0 := by
  simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

private theorem lowering_coefficient (i : I) (x : g) (u : I → Bool × ℕ)
    (n : ℕ) (hu : (u i).2 = n + 1)
    (hx : plane i x = if (u i).1 then planeF else planeE)
    (hother : ∀ j, j ≠ i → plane j x = 0) :
    (R.basis.coord (Function.update u i ((u i).1, n))).comp (Z.action x) =
      (-((n + 1 : ℂ) * ((k i : ℂ) + n))) • R.basis.coord u := by
  apply R.basis.ext
  intro t
  let v := Function.update u i ((u i).1, n)
  change R.basis.coord v (Z.action x (R.basis t)) =
    (-((n + 1 : ℂ) * ((k i : ℂ) + n))) * R.basis.coord u (R.basis t)
  rw [action_one_plane R i x hother t, hx]
  have hv (w : Bool × ℕ) : Function.update t i w = v ↔
      w = ((u i).1, n) ∧ ∀ j, j ≠ i → t j = u j := by
    constructor
    · intro he
      refine ⟨?_, fun j hj ↦ ?_⟩
      · simpa [v] using congrFun he i
      · simpa [v, Function.update_of_ne hj] using congrFun he j
    · rintro ⟨he, ht⟩
      funext j
      by_cases hj : j = i
      · subst j; simpa [v] using he
      · simpa [v, Function.update_of_ne hj] using ht j hj
  have ht : t = u ↔ t i = ((u i).1, n + 1) ∧ ∀ j, j ≠ i → t j = u j := by
    constructor
    · rintro rfl
      exact ⟨Prod.ext rfl hu, fun _ _ ↦ rfl⟩
    · rintro ⟨he, ht⟩
      funext j
      by_cases hj : j = i
      · subst j; exact he.trans (Prod.ext rfl hu.symm)
      · exact ht j hj
  rcases hti : t i with ⟨ε, m⟩
  cases hui : (u i).1 <;> cases ε <;> cases m <;>
    simp only [Bool.false_eq_true, if_false, if_true,
      planeDiscreteLieAction_E, planeDiscreteLieAction_F,
      planeDiscreteE_positive, planeDiscreteE_negative_zero, planeDiscreteE_negative_succ,
      planeDiscreteF_negative, planeDiscreteF_positive_zero, planeDiscreteF_positive_succ,
      map_smul, map_zero]
  all_goals
    simp only [planeDiscreteBasis, Finsupp.linearCombination_single, one_smul,
      basisCoord_eq_ite, hv, ht, hui, hti, Prod.mk.injEq, Nat.succ.injEq,
      Bool.false_eq_true, Bool.true_eq_false, true_and, false_and,
      mul_zero, smul_eq_mul, if_false]
  all_goals split_ifs <;> simp_all

/-- The lowest coefficients in the discrete-series strings, together
with their enveloping translates, separate the entire tensor. Each
plane has positive lowest degree, and its operators can be realized
independently in the actual inducing Lie algebra. -/
theorem lowestCoefficients_separate
    (hk : ∀ i, 0 < k i)
    (hplane : ∀ (i : I) (a : planeLie), ∃ x : g,
      plane i x = a ∧ ∀ j, j ≠ i → plane j x = 0)
    (v : Z.V) (hv : ∀ ε (a : U), R.lowestCoefficient ε (ρ a v) = 0) :
    v = 0 := by
  let degree (t : I → Bool × ℕ) : ℕ := ∑ i, (t i).2
  have hall (m : ℕ) : ∀ t, degree t = m → ∀ a : U, R.basis.coord t (ρ a v) = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro t ht a
      by_cases hzero : ∀ i, (t i).2 = 0
      · let ε := fun i ↦ (t i).1
        have he : (fun i ↦ (ε i, 0)) = t := funext fun i ↦ Prod.ext rfl (hzero i).symm
        simpa only [lowestCoefficient, he] using hv ε a
      · obtain ⟨i, hi⟩ := not_forall.mp hzero
        let n := (t i).2 - 1
        have hn : (t i).2 = n + 1 := by dsimp [n]; omega
        let t₀ := Function.update t i ((t i).1, n)
        have hlt : degree t₀ < m := by
          rw [← ht]
          apply Finset.sum_lt_sum
          · intro j _
            by_cases hji : j = i
            · subst j; simp [t₀, hn]
            · simp [t₀, Function.update_of_ne hji]
          · exact ⟨i, Finset.mem_univ _, by simp [t₀, hn]⟩
        obtain ⟨x, hx, ho⟩ := hplane i (if (t i).1 then planeF else planeE)
        have hz := ih (degree t₀) hlt t₀ rfl (ι x * a)
        rw [map_mul, UniversalEnvelopingAlgebra.lift_ι_apply, Module.End.mul_apply] at hz
        have he := LinearMap.congr_fun (lowering_coefficient R i x t n hn hx ho) (ρ a v)
        change R.basis.coord t₀ (Z.action x (ρ a v)) =
          (-((n + 1 : ℂ) * ((k i : ℂ) + n))) * R.basis.coord t (ρ a v) at he
        rw [hz] at he
        have hc : -((n + 1 : ℂ) * ((k i : ℂ) + n)) ≠ 0 := by
          have h₁ : (n + 1 : ℕ) ≠ 0 := by omega
          have h₂ : k i + n ≠ 0 := by specialize hk i; omega
          exact neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast h₁) (by exact_mod_cast h₂))
        exact (mul_eq_zero.mp he.symm).resolve_left hc
  apply R.basis.repr.injective
  ext t
  have he := hall (degree t) t rfl 1
  rw [map_one, Module.End.one_apply] at he
  simpa only [Basis.coord_apply, map_zero, Finsupp.zero_apply] using he

private theorem lowest_update_iff (i : I) (ε : I → Bool) (t : I → Bool × ℕ)
    (w : Bool × ℕ) :
    Function.update t i w = (fun j ↦ (ε j, 0)) ↔
      w = (ε i, 0) ∧ ∀ j, j ≠ i → t j = (ε j, 0) := by
  constructor
  · intro he
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simpa using congrFun he i
    · simpa [Function.update_of_ne hj] using congrFun he j
  · rintro ⟨he, ht⟩
    funext j
    by_cases hj : j = i
    · subst j; simpa using he
    · simpa [Function.update_of_ne hj] using ht j hj

/-- The tensor's lowest coefficient is an eigenfunctional on the
Cartan of each plane and annihilates the corresponding oriented
nilpotent direction. The orientation is independent in each plane. -/
theorem lowestCoefficient_action
    (ε : I → Bool) (x : g) (a b : I → ℂ)
    (hx : ∀ i, plane i x = a i • planeH + b i • (if ε i then planeE else planeF))
    (v : Z.V) :
    R.lowestCoefficient ε (Z.action x v) =
      (∑ i, (if ε i then (k i : ℂ) else -(k i : ℂ)) * a i) * R.lowestCoefficient ε v := by
  have h : (R.lowestCoefficient ε).comp (Z.action x) =
      (∑ i, (if ε i then (k i : ℂ) else -(k i : ℂ)) * a i) • R.lowestCoefficient ε := by
    apply R.basis.ext
    intro t
    let t₀ : I → Bool × ℕ := fun i ↦ (ε i, 0)
    change R.basis.coord t₀ (Z.action x (R.basis t)) = _ * R.basis.coord t₀ (R.basis t)
    rw [R.lie, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hx i, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      planeDiscreteLieAction_H]
    have hH : R.basis.coord t₀
          (Finsupp.linearCombination ℂ (fun w ↦ R.basis (Function.update t i w))
            (planeDiscreteH (k i) (planeDiscreteBasis (t i).1 (t i).2))) =
        (if ε i then (k i : ℂ) else -(k i : ℂ)) * R.basis.coord t₀ (R.basis t) := by
      rw [planeDiscreteH_basis, map_smul, map_smul, smul_eq_mul]
      have hupdate : Function.update t i ((t i).1, (t i).2) = t := by simp
      rw [planeDiscreteBasis, Finsupp.linearCombination_single, one_smul, hupdate]
      by_cases ht : t = t₀
      · subst t
        simp [t₀, planeDiscreteWeight]
      · rw [basisCoord_eq_ite R _ _, if_neg ht, mul_zero, mul_zero]
    have hnil : R.basis.coord t₀
          (Finsupp.linearCombination ℂ (fun w ↦ R.basis (Function.update t i w))
            (planeDiscreteLieAction (k i) (if ε i then planeE else planeF)
              (planeDiscreteBasis (t i).1 (t i).2))) = 0 := by
      rcases hti : t i with ⟨sign, n⟩
      cases hε : ε i <;> cases sign <;> cases n <;>
        simp only [hti, Prod.fst, Prod.snd, hε, Bool.false_eq_true, if_true, if_false,
          planeDiscreteLieAction_E, planeDiscreteLieAction_F,
          planeDiscreteE_positive, planeDiscreteE_negative_zero, planeDiscreteE_negative_succ,
          planeDiscreteF_negative, planeDiscreteF_positive_zero, planeDiscreteF_positive_succ,
          map_zero, map_smul]
      all_goals
        simp [planeDiscreteBasis, Finsupp.linearCombination_single, basisCoord_eq_ite,
          t₀, lowest_update_iff, hε]
    rw [hH, hnil, smul_zero, add_zero, smul_eq_mul]
    ring
  exact LinearMap.congr_fun h v

end DiscretePlaneTensorRealization

namespace LinearLeviCoordinates

universe u
variable {O g Q : Type u} [CommRing O] [HopfAlgebra ℝ O]
    [LieRing g] [LieAlgebra ℂ g] [Fintype Q] [DecidableEq Q]
    (F : Q → Type u) [∀ q, Fintype (F q)] [∀ q, DecidableEq (F q)]
    {P : GKCoordinates (ℂ ⊗[ℝ] O) g} [P.Presentation] (D : LinearLeviCoordinates F P)

/-- Each traceless plane operator has a lift supported in its own
actual ordinary Levi factor. -/
theorem exists_isolated_plane (i : LinearLeviPlaneIndices F) (a : planeLie) :
    ∃ x : g, plane F P D i x = a ∧ ∀ j, j ≠ i → plane F P D j x = 0 := by
  let S : ∀ q, Matrix (F q) (F q) ℂ :=
    Pi.single i.val (Matrix.reindexLieEquiv (D.planeIndex i) a.val)
  let x := D.lieEquiv.symm S
  have hx : D.lieEquiv x = S := D.lieEquiv.apply_symm_apply S
  refine ⟨x, ?_, fun j hj ↦ ?_⟩
  · change planeTracelessProjection
      (Matrix.reindexLieEquiv (D.planeIndex i).symm (D.lieEquiv x i.val)) = a
    rw [hx, show S i.val = _ from Pi.single_eq_same _ _]
    have ha := (Matrix.reindexLieEquiv (D.planeIndex i)).symm_apply_apply a.val
    exact (congrArg planeTracelessProjection ha).trans (planeTracelessProjection_val a)
  · have hj' : j.val ≠ i.val := fun e ↦ hj (Subtype.ext e)
    change planeTracelessProjection
      (Matrix.reindexLieEquiv (D.planeIndex j).symm (D.lieEquiv x j.val)) = 0
    rw [hx, show S j.val = 0 from Pi.single_eq_of_ne hj' _, map_zero, map_zero]

end LinearLeviCoordinates

end ClassicalFPP.OrdinaryInduction
