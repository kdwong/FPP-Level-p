import AlgebraicFPP.Symplectic.PolarOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterLieEquiv

/-! Restriction of compact matrix coefficients to the fixed algebra. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PolarRestriction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := g)

variable (κ : g ≃ₗ⁅ℂ⁆ g) (T : g)

/-- A transversality condition at T. The compact algebra, its tangent
space to the orbit of T, and the fixed algebra span the Lie algebra. -/
def Transverse (K : Set g) : Prop :=
  κ T = T ∧ ∀ X : g, ∃ A ∈ K, ∃ B ∈ K, ∃ C, κ C = C ∧ X = A + ⁅B,T⁆ + C

variable {K : Set g} (ht : Transverse κ T K) (F : UniversalEnvelopingAlgebra ℂ g →ₗ[ℂ] V)

include ht in
theorem kills_words
    (hc : ∀ A ∈ K, ∀ u : UniversalEnvelopingAlgebra ℂ g,
      F ⁅UniversalEnvelopingAlgebra.ι ℂ (L := g) A,u⁆ = 0)
    (hl : ∀ A ∈ K, ∃ c : ℂ, ∀ u : UniversalEnvelopingAlgebra ℂ g,
      F (UniversalEnvelopingAlgebra.ι ℂ (L := g) A * u) = c • F u)
    (hf : ∀ L : List g, (∀ X ∈ L, κ X = X) → F (word L) = 0) (L : List g) : F (word L) = 0 := by
  suffices aux : ∀ N : ℕ, ∀ W : List g, degree κ T W = N → F (word W) = 0 from aux _ L rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have h₀ (w : List g) (hw : degree κ T w < N) : F (word w) = 0 := ih _ hw w rfl
    intro W hW
    by_cases h : ∀ X ∈ W, κ X = X
    · exact hf W h
    push Not at h
    obtain ⟨X,hX,hx⟩ := h
    obtain ⟨P,R,rfl⟩ := List.append_of_mem hX
    simp only [degree_append,degree_cons,weight_moving κ T ht.1 hx] at hW
    have he := commute κ T ht.1 F N h₀ [] P R X (by
      simp only [degree_nil,weight_moving κ T ht.1 hx]
      omega)
    simp only [word_nil,one_mul,mul_assoc] at he
    rw [word_append,word_cons,← he]
    let w := P ++ R
    have hw : 3 + degree κ T w = N := by unfold w;rw [degree_append];omega
    have hz := h₀ w (by omega)
    rw [← word_append]
    change F (ι X * word w) = 0
    obtain ⟨A,hA,B,hB,C,hC,hf'⟩ := ht.2 X
    obtain ⟨c,hc'⟩ := hl A hA
    have ht' := kills_orbit κ T ht.1 F N h₀ B (hc B hB) w hw.le
    have hs := h₀ (C :: w) (by
      rw [degree_cons]
      have := weight_fixed κ T hC
      omega)
    rw [word_cons] at hs
    rw [hf',map_add,map_add,add_mul,add_mul,map_add,map_add,hc',hz,smul_zero,ht',hs,
      zero_add,zero_add]

include ht in
/-- A coefficient with a prescribed scalar action on both sides is
determined by its restriction to the enveloping algebra of the fixed
subalgebra. -/
theorem vanishing
    (hc : ∀ A ∈ K, ∀ u : UniversalEnvelopingAlgebra ℂ g,
      F ⁅UniversalEnvelopingAlgebra.ι ℂ (L := g) A,u⁆ = 0)
    (hl : ∀ A ∈ K, ∃ c : ℂ, ∀ u : UniversalEnvelopingAlgebra ℂ g,
      F (UniversalEnvelopingAlgebra.ι ℂ (L := g) A * u) = c • F u)
    (hf : ∀ L : List g, (∀ X ∈ L, κ X = X) → F (word L) = 0) : F = 0 := by
  let P (u : U) : Prop := ∀ L : List g, F (word L * u) = 0
  have main (a : U) : ∀ u, P u → P (a * u) := by
    induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | «ι» X =>
      intro u hu L
      have h := hu (L ++ [X])
      simpa only [word_append,word_cons,word_nil,mul_one,mul_assoc] using h
    | algebraMap z =>
      intro u hu L
      rw [← Algebra.smul_def,mul_smul_comm,map_smul,hu L,smul_zero]
    | add a b ha hb =>
      intro u hu L
      rw [add_mul,mul_add,map_add,ha u hu L,hb u hu L,zero_add]
    | mul a b ha hb =>
      intro u hu
      rw [mul_assoc]
      exact ha _ (hb _ hu)
  have ho : P 1 := fun L ↦ by rw [mul_one]; exact kills_words κ T ht F hc hl hf L
  apply LinearMap.ext
  intro a
  simpa only [word_nil,mul_one,one_mul,LinearMap.zero_apply] using main a 1 ho []

local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ
include ht in
theorem invariant
    (hs : ∀ A ∈ K, ∃ c : ℂ, ∀ u : U,
      F (ι A * u) = c • F u ∧ F (u * ι A) = c • F u ∧
      F (ι (κ A) * u) = c • F u ∧ F (u * ι (κ A)) = c • F u)
    (u : U) : F (Umap κ u) = F u := by
  let D := F.comp (Umap κ).toLinearMap - F
  have ha (A : g) (hA : A ∈ K) : ∃ c : ℂ, ∀ v : U,
      D (ι A * v) = c • D v ∧ D (v * ι A) = c • D v := by
    obtain ⟨c,h⟩ := hs A hA
    refine ⟨c,fun v ↦ ?_⟩
    simp only [D,LinearMap.sub_apply,LinearMap.comp_apply,AlgEquiv.toLinearMap_apply,
      map_mul,TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,(h v).1,(h v).2.1,
      (h (Umap κ v)).2.2.1,(h (Umap κ v)).2.2.2,smul_sub, and_self]
  have hd : D = 0 := by
    apply vanishing κ T ht D
    · intro A hA v
      obtain ⟨c,h⟩ := ha A hA
      rw [Ring.lie_def,map_sub,(h v).1,(h v).2,sub_self]
    · intro A hA
      obtain ⟨c,h⟩ := ha A hA
      exact ⟨c,fun v ↦ (h v).1⟩
    · intro L hL
      have hw : Umap κ (word L) = word L := by
        induction L with
        | nil => rw [word_nil,map_one]
        | cons X L ih =>
          rw [word_cons,map_mul,TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,
            hL X (by simp), ih (fun Y hY ↦ hL Y (List.mem_cons_of_mem _ hY))]
      change F (Umap κ (word L)) - F (word L) = 0
      rw [hw,sub_self]
  exact LinearMap.congr_fun (sub_eq_zero.mp hd) u

end ClassicalFPP.PolarRestriction
