import ClassicalFPP.SectionFiveMinusculeOpposite
import ClassicalFPP.SectionFiveMinusculePositive
import ClassicalFPP.SectionFivePowerRelations
import ClassicalFPP.SectionFiveRootPowerEquivalence
import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality

/-! Opposite simple-root-power quotients with canonical positive root vectors. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra

set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "𝔤" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "P" => minusculePositiveAlgebra n

local notation "N" H:max => positiveRootSubalgebra 𝔥 (-H)

private local instance : Module.Finite ℂ 𝔤 := inferInstance
private local instance : LieModule.IsTriangularizable ℂ 𝔥 𝔤 := inferInstance

theorem exists_opposite_simple_power_quotient_equiv
    (base : (IsKilling.rootSystem 𝔥).Base) (s : base.support ≃ Fin (n + 1))
    (hcoord : ∀ i : base.support, (IsKilling.rootSystem 𝔥).root i = minusculeSimpleWeight (s i))
    (H : 𝔥) (hpos : P = positiveRootSubalgebra 𝔥 H)
    (F : base.support → (N H))
    (hF : ∀ i, F i ≠ 0 ∧ (F i : 𝔤) ∈ rootSpace 𝔥 (-(i.val.val : 𝔥 → ℂ)))
    (m : base.support → ℕ) :
    let Y (i : base.support) : P := ⟨minusculeIndexedRoot n (s i), minusculeIndexedRoot_mem n (s i)⟩
    let J := Submodule.span (UniversalEnvelopingAlgebra ℂ (N H))
      (Set.range fun i ↦ (UniversalEnvelopingAlgebra.ι ℂ (F i)) ^ (m i + 1))
    let K := Submodule.span (UniversalEnvelopingAlgebra ℂ P)
      (Set.range fun i ↦ (UniversalEnvelopingAlgebra.ι ℂ (Y i)) ^ (m i + 1))
    ∃ e : (N H) ≃ₗ⁅ℂ⁆ P, (∀ X, (e X : 𝔤) = minusculeOpposite (X : 𝔤)) ∧
      ∃ q : (UniversalEnvelopingAlgebra ℂ (N H) ⧸ J) ≃ₗ[ℂ] (UniversalEnvelopingAlgebra ℂ P ⧸ K),
        (∀ u, q (J.mkQ u) = K.mkQ (mapEquiv ℂ e u)) ∧
        ∀ a x, q (a • x) = mapEquiv ℂ e a • q x := by
  intro Y J K
  have hmap : (N H).map minusculeOpposite.toLieHom = P := by
    simpa only [neg_neg, hpos] using minusculeOpposite_map_positive (I := Fin (n + 1)) (-H)
  let e : (N H) ≃ₗ⁅ℂ⁆ P := (minusculeOpposite (I := Fin (n + 1))).ofSubalgebras (N H) P hmap
  have he (X : (N H)) : (e X : 𝔤) = minusculeOpposite (X : 𝔤) := rfl
  have hY (i : base.support) : (Y i : 𝔤) ∈ rootSpace 𝔥 (i.val.val : 𝔥 → ℂ) := by
    have hf : (minusculeSimpleWeight (s i) : 𝔥 → ℂ) = i.val.val :=
      funext fun Z ↦ (LinearMap.congr_fun (hcoord i) Z).symm
    have hx : minusculeIndexedRoot n (s i) = (Y i : 𝔤) := by dsimp only [Y]
    exact Eq.mp (congrArg₂ (fun (X : 𝔤) (α : 𝔥 → ℂ) ↦ X ∈ rootSpace 𝔥 α) hx hf)
      (minusculeIndexedRoot_weight n (s i))
  have hEF (i : base.support) : (e (F i) : 𝔤) ∈ rootSpace 𝔥 (i.val.val : 𝔥 → ℂ) := by
    have hin : (-(i.val.val : 𝔥 → ℂ)) = ((-(i.val.val : Module.Dual ℂ 𝔥)) : 𝔥 → ℂ) := by
      funext Z
      simp only [Pi.neg_apply, LinearMap.neg_apply, LieModule.Weight.toLinear_apply]
    have hout : ((-(-(i.val.val : Module.Dual ℂ 𝔥))) : 𝔥 → ℂ) = (i.val.val : 𝔥 → ℂ) := by
      funext Z
      simp only [LinearMap.neg_apply, neg_neg, LieModule.Weight.toLinear_apply]
    have hFr := Eq.mp (congrArg (fun α : 𝔥 → ℂ ↦ (F i : 𝔤) ∈ rootSpace 𝔥 α) hin) (hF i).2
    have ht := minusculeOpposite_rootSpace (I := Fin (n + 1))
      (-(i.val.val : Module.Dual ℂ 𝔥)) (F i : 𝔤) hFr
    exact Eq.mp (congrArg₂ (fun (X : 𝔤) (α : 𝔥 → ℂ) ↦ X ∈ rootSpace 𝔥 α)
      (he (F i)).symm hout) ht
  have hneY (i : base.support) : (Y i : 𝔤) ≠ 0 := minusculeIndexedRoot_ne_zero n (s i)
  refine Exists.intro e (And.intro he ?_)
  exact exists_root_power_quotient_equiv (g := 𝔤) 𝔥 (fun i : base.support ↦ i.val) (N H) P e F Y
    (fun i ↦ (hF i).1) hneY hEF hY m

end ClassicalFPP.SectionFive
