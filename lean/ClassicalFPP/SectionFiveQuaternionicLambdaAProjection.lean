import ClassicalFPP.SectionFiveQuaternionicCoordinateMetric
import ClassicalFPP.SectionFiveQuaternionicBottomInputGeometry
import ClassicalFPP.SectionFiveQuaternionicChosenRho

/-! The original content weight is the actual lambda-a projection. -/

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators

namespace ClassicalFPP.SectionFive

private theorem content_projection_minimal {p q n : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (e : Fin n ≃ Fin p ⊕ Fin q)
    (hb : Antitone (fun i ↦ Sum.elim (site α) (site β) (e i)))
    (z : Fin n → ℝ) (hz : Antitone z) (hp : ∀ i, 0 ≤ z i) :
    (∑ i : Fin n, (content (sites α β) (Sum.elim (site α) (site β) (e i)) -
      (((Sum.elim (site α) (site β) (e i) : ℕ) : ℝ) - n + i.val)) ^ 2) ≤
      ∑ i : Fin n, (z i - (((Sum.elim (site α) (site β) (e i) : ℕ) : ℝ) - n + i.val)) ^ 2 := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    have h := (content_projection hα hβ e hb).2.2 z hz hp
    simp only [Nat.cast_add, Nat.cast_one] at h ⊢
    have hn : 0 ≤ ∑ i : Fin (n + 1),
        (z i - content (sites α β) (Sum.elim (site α) (site β) (e i))) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact (le_add_of_nonneg_right hn).trans h

variable {p q : ℕ}
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "H" => quaternionicFullCartan ε hε
local notation "D" => originalQuaternionicCompactWeightData p q
local notation "b" => originalQuaternionicFullWeightBasis p q
local notation "E" => originalQuaternionicCartanEquiv p q
local notation "W" => originalQuaternionicCoordinateWeight p q

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification
private local instance : IsKilling ℂ (originalQuaternionicSymplecticCartanPair p q).k :=
  originalQuaternionicCompact_isKilling p q

attribute [local irreducible] originalQuaternionicCoordinateWeight
  originalQuaternionicFullWeightBasis originalQuaternionicCartanEquiv
  originalQuaternionicCompactCartanBasis

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "F" => quaternionicContentCompatiblePositiveCartan α β hα hβ

include i₀

private theorem chosen_rho_coordinates (e : Fin (p + q) ≃ Idx)
    (ho : StrictAnti (fun i ↦ (b (e i) (F).positiveElement).re))
    (hp : ∀ i, 0 < (b i (F).positiveElement).re) :
    (quaternionicContentBottomLayerCartan α β hα hβ i₀).rho (fun _ ↦ True) =
      W (fun k ↦ (((p + q : ℕ) : ℂ) - (e.symm k).val)) := by
  classical
  have hroot (γ : (H).root) :
      (quaternionicContentBottomLayerCartan α β hα hβ i₀).root γ =
        γ.val.toLinear.comp (E).toLinearMap := rfl
  have hrestrict : (quaternionicContentBottomLayerCartan α β hα hβ i₀).rho (fun _ ↦ True) =
      (cartanRootHalfSum H (F).rootBase.IsPos).comp (E).toLinearMap := by
    unfold BottomLayerCartan.rho
    ext Z
    simp only [true_and, cartanRootHalfSum, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.comp_apply]
    simp only [hroot, LinearMap.comp_apply]
    rfl
  have hpos : (F).rootBase.IsPos = (fun γ : (H).root ↦
      0 < (γ.val (F).positiveElement).re) :=
    funext fun γ ↦ propext ((F).rootBase_isPos_iff γ)
  have hfull := (congrArg (cartanRootHalfSum H) hpos).trans
    (symplectic_cartanRootHalfSum_ordered H (b)
      (originalQuaternionicFull_rootSystem_range p q) e (F).positiveElement ho hp)
  exact hrestrict.trans ((congrArg
    (fun ν : Module.Dual ℂ H ↦ ν.comp (E).toLinearMap) hfull).trans
      (originalQuaternionicCoordinateWeight_full_sum p q e
        (fun i ↦ (((p + q : ℕ) : ℂ) - i.val))))

private theorem dominant_parameter_coordinates (e : Fin (p + q) ≃ Idx)
    (ho : StrictAnti (fun i ↦ (b (e i) (F).positiveElement).re))
    (hp : ∀ i, 0 < (b i (F).positiveElement).re)
    (a : Idx → ℝ)
    (ha : (quaternionicContentBottomLayerCartan α β hα hβ i₀).Dominant
      (fun _ ↦ True) (W (fun i ↦ (a i : ℂ)))) :
    Antitone (a ∘ e) ∧ ∀ i, 0 ≤ a i := by
  have hd (γ : (H).root) (hγ : 0 < (γ.val (F).positiveElement).re) :
      0 ≤ (γ.val (quaternionicFullCartanParameter ε hε a)).re := by
    have hh := ha.2 γ trivial (((F).rootBase_isPos_iff γ).mpr hγ)
    change 0 ≤ originalQuaternionicCompactCoordinateForm p q
      (W (fun i ↦ (a i : ℂ)))
      (γ.val.toLinear.comp (E).toLinearMap) at hh
    have he := originalQuaternionicCoordinateForm_full_evaluation p q a γ.val.toLinear
    exact he ▸ hh
  have h := symplectic_dominant_coordinates H (b)
    (originalQuaternionicFull_rootSystem_range p q) e (F).positiveElement
    (quaternionicFullCartanParameter ε hε a) ho hp hd
  simpa only [originalQuaternionicFullWeightBasis_parameter, Complex.ofReal_re,
    Function.comp_def] using h

/-- For the original quaternionic Cartan and actual compact weight form,
the content weight is lambda-a of the original row weight. -/
theorem quaternionicContentBottomCartan_isLambdaA :
    (quaternionicContentBottomLayerCartan α β hα hβ i₀).IsLambdaA (originalQuaternionicRowWeight p q α β)
      (originalQuaternionicContentWeight p q α β) := by
  classical
  obtain ⟨e, ho, hp, hs⟩ := quaternionicContentCompatiblePositiveCartan_order α β hα hβ
  let u : Idx → ℝ := fun k ↦ quaternionicSiteCoordinates α β k -
    (((p + q : ℕ) : ℝ) - (e.symm k).val)
  let ρ : Module.Dual ℂ (originalQuaternionicCompactCartan p q) :=
    (quaternionicContentBottomLayerCartan α β hα hβ i₀).rho (fun _ ↦ True)
  let ν := originalQuaternionicRowWeight p q α β + 2 • (D).rho -
    ρ
  have hρ : ρ = W (fun k ↦ (((p + q : ℕ) : ℂ) - (e.symm k).val)) :=
    chosen_rho_coordinates α β hα hβ i₀ e ho hp
  have hν : ν = W (fun k ↦ (u k : ℂ)) := by
    calc
      ν = W (fun k ↦ (quaternionicSiteCoordinates α β k : ℂ)) -
          W (fun k ↦ (((p + q : ℕ) : ℂ) - (e.symm k).val)) :=
        congrArg₂ (fun (ξ ζ : Module.Dual ℂ (originalQuaternionicCompactCartan p q)) ↦ ξ - ζ)
          (originalQuaternionicRowWeight_add_two_rho p q α β) hρ
      _ = W ((fun k ↦ (quaternionicSiteCoordinates α β k : ℂ)) -
          (fun k ↦ (((p + q : ℕ) : ℂ) - (e.symm k).val))) := ((W).map_sub _ _).symm
      _ = _ := congrArg (W) (by funext k; simp [u])
  have hdist (d : Idx → ℝ) :
      (D).weightForm (ν - W (fun k ↦ (d k : ℂ))) (ν - W (fun k ↦ (d k : ℂ))) =
        ∑ i : Fin (p + q), (d (e i) - u (e i)) ^ 2 := by
    calc
      _ = (D).weightForm (W (fun k ↦ (u k : ℂ)) - W (fun k ↦ (d k : ℂ)))
          (W (fun k ↦ (u k : ℂ)) - W (fun k ↦ (d k : ℂ))) :=
        congrArg (fun ξ : Module.Dual ℂ (originalQuaternionicCompactCartan p q) ↦ (D).weightForm
          (ξ - W (fun k ↦ (d k : ℂ))) (ξ - W (fun k ↦ (d k : ℂ)))) hν
      _ = ∑ k : Idx, (u k - d k) ^ 2 := originalQuaternionicCoordinateForm_sq_dist p q u d
      _ = ∑ i : Fin (p + q), (u (e i) - d (e i)) ^ 2 := (e.sum_comp _).symm
      _ = _ := Finset.sum_congr rfl fun i _ ↦ sub_sq_comm _ _
  refine ⟨quaternionicContentBottomCartan_shifted_dominant α β hα hβ i₀,
    quaternionicContentBottomCartan_content_dominant α β hα hβ i₀, ?_⟩
  intro η hη
  have hex : ∃ a : Idx → ℝ, W (fun k ↦ (a k : ℂ)) = η :=
    originalQuaternionicCompactWeight_exists_real_coordinates p q η hη.1
  obtain ⟨a, rfl⟩ := hex
  have ha := dominant_parameter_coordinates α β hα hβ i₀ e ho hp a hη
  have hn := content_projection_minimal hα hβ e hs (a ∘ e) ha.1 (fun i ↦ ha.2 (e i))
  have hu (i : Fin (p + q)) : u (e i) =
      (((Sum.elim (site α) (site β) (e i) : ℕ) : ℝ)) - (p + q) + i.val := by
    simp only [u, quaternionicSiteCoordinates, e.symm_apply_apply]
    push_cast
    ring
  have hnum : (∑ i : Fin (p + q),
      (quaternionicContentCoordinates α β (e i) - u (e i)) ^ 2) ≤
      ∑ i : Fin (p + q), (a (e i) - u (e i)) ^ 2 := by
    simpa only [quaternionicContentCoordinates, hu, Function.comp_apply, Nat.cast_add] using hn
  exact (hdist (quaternionicContentCoordinates α β)).le.trans
    (hnum.trans (hdist a).symm.le)

end ClassicalFPP.SectionFive
