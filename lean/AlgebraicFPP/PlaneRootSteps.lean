import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpectralSupport
import AlgebraicFPP.PlaneWeightSeparation

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
open Module

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A root operator of weight 2r in plane i, of weight zero on all other planes. -/
def RootStep (H : Fin n → End ℂ V) (i : Fin n) (r : ℂ) (T : End ℂ V) : Prop :=
  ∀ j v, H j (T v) = T (H j v) + (if j = i then 2*r else 0) • T v

/-- The eigenvalue after a root step, whether or not the image vanishes. -/
theorem RootStep.weight {H : Fin n → End ℂ V} {i : Fin n} {r : ℂ} {T : End ℂ V}
    (ht : RootStep H i r T) {v : V} {f : Fin n → ℂ} (hv : ∀ j, H j v = f j • v) :
    ∀ j, H j (T v) = (f j + if j = i then 2*r else 0) • T v := by
  intro j
  rw [ht j v,hv j,map_smul,add_smul]

variable (e : Basis (PlaneSigns n × (Fin n → ℕ)) ℂ V) {d : Fin n → ℕ}
  (hd : ∀ i, 0 < d i) (H : Fin n → End ℂ V)
  (he : ∀ u i, H i (e u) = frequency d u i • e u)

include hd he in
/-- An operator commuting with the circle actions preserves each oriented space. -/
theorem commuting_mem {T : End ℂ V} (hc : ∀ i v, H i (T v) = T (H i v))
    (s : PlaneSigns n) (a : Fin n → ℕ) :
    T (e (s,a)) ∈ Submodule.span ℂ (Set.range fun b ↦ e (s,b)) := by
  have ht (j) : H j (T (e (s,a))) = frequency d (s,a) j • T (e (s,a)) := by
    rw [hc,he,map_smul]
  apply mem_of_support e
  intro u hu
  exact ⟨a,congrArg e (frequency_injective hd (support_weight e H (frequency d) he ht hu)).symm⟩

include hd he in
/-- Once the two possible transitions at absolute weight one vanish,
every root vector preserves each orientation separately. -/
theorem root_mem {T : End ℂ V} {i : Fin n} {r : ℂ} (hr : r*r = 1)
    (ht : RootStep H i r T)
    (hz : d i = 1 → ∀ u, frequency d u i = -r → T (e u) = 0)
    (s : PlaneSigns n) (a : Fin n → ℕ) :
    T (e (s,a)) ∈ Submodule.span ℂ (Set.range fun b ↦ e (s,b)) := by
  apply mem_of_support e
  rintro ⟨t,b⟩ hu
  have h := support_weight e H (frequency d) he (ht.weight (he (s,a))) hu
  have hst : s = t := by
    apply Subtype.ext
    funext j
    have hj := congrFun h j
    by_cases hji : j = i
    · subst j
      rw [if_pos rfl] at hj
      by_contra hne
      obtain ⟨h1,hw⟩ := root_step_exception (a := a i) (b := b i) (hd i)
        (s.property i) (t.property i) hr hj hne
      exact hu (by rw [hz h1 (s,a) hw,map_zero]; rfl)
    rw [if_neg hji,add_zero] at hj
    exact (recover_sign (a := a j) (b := b j) (hd j) (s.property j) (t.property j) hj.symm).1
  subst t
  exact ⟨b,rfl⟩

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
