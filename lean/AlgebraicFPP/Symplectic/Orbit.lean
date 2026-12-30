import Mathlib.Analysis.Complex.Polynomial.Basic
import AlgebraicFPP.Symplectic.FlowCenter
import Mathlib.RingTheory.Noetherian.Basic

/-! Polynomial parametrizations of unions of inner orbits. -/

noncomputable section
open LieAlgebra MvPolynomial
open scoped Pointwise
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 2500

namespace ClassicalFPP.InnerConjugacy
open CommonPoint

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
variable {Y : g} (hn : IsNilpotent (ad ℂ g Y))

theorem scaled_arc {c : ℂ → g} {v a : g} (hc : Arc c v a) (d : ℂ) :
    Arc (fun t ↦ flow hn (t * d) (c t)) v (a + d • ⁅Y,v⁆) := by
  have hn' : IsNilpotent (ad ℂ g (d • Y)) := by
    rw [map_smul]
    exact nil_smul hn d
  have he (t : ℂ) : flow hn (t * d) (c t) = flow hn' t (c t) := by
    rw [flow_apply, flow_apply, map_smul, smul_smul]
  simp only [he, ← smul_lie]
  exact flow_arc hn' hc

/-- Appending a root exponential preserves polynomial dependence on all
the parameters. -/
theorem regular_flow {I : Type} {F : (I → ℂ) → g} (hF : RegularMap F) :
    RegularMap (fun b : Option I → ℂ ↦ flow hn (b none) (F (b ∘ some))) := by
  intro L
  let n := nilpotencyClass (ad ℂ g Y)
  have h : ad ℂ g Y ^ n = 0 := pow_nilpotencyClass hn
  let D (i : ℕ) : Module.End ℂ g := (i.factorial : ℂ)⁻¹ • (ad ℂ g Y ^ i)
  choose p hp using fun i : ℕ ↦ hF (L.comp (D i))
  refine ⟨∑ i ∈ Finset.range n, X none ^ i * rename some (p i), ?_⟩
  intro b
  dsimp only
  rw [flow_series hn h, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_pow, eval_X, eval_rename, hp, map_smul]
  rfl

/-- A polynomial family through v with tangent directions containing A.
On a nonempty principal open set its values are conjugate to members of S
by automorphisms fixing the enveloping center. -/
def Reachable (S : Set g) (v : g) (A : Submodule ℂ g) : Prop :=
  ∃ (I : Type) (_ : Finite I) (F : (I → ℂ) → g) (p : MvPolynomial I ℂ),
    RegularMap F ∧ p ≠ 0 ∧
    (∀ b, eval b p ≠ 0 → ∃ (z : g) (f : g ≃ₗ⁅ℂ⁆ g), z ∈ S ∧ FixesCenter f ∧ f z = F b) ∧
    ∀ a ∈ A, ∃ c : ℂ → I → ℂ, Arc (fun t ↦ F (c t)) v a

variable {S : Set g} {v : g} {A : Submodule ℂ g}

theorem Reachable.enlarge (h : Reachable S v A) (hY : IsNilpotent (ad ℂ g Y)) :
    Reachable S v (A ⊔ Submodule.span ℂ {⁅Y,v⁆}) := by
  obtain ⟨I,hI,F,p,hF,hp,hS,hA⟩ := h
  let G (b : Option I → ℂ) := flow hY (b none) (F (b ∘ some))
  refine ⟨Option I, inferInstance, G, rename some p, regular_flow hY hF, ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (rename_injective some (Option.some_injective I))).mpr hp
  · intro b h
    rw [eval_rename] at h
    obtain ⟨z,f,hz,hf,he⟩ := hS _ h
    exact ⟨z, f.trans (flow hY (b none)), hz, hf.trans (flow_center hY _), by
      change flow hY (b none) (f z) = _
      rw [he]⟩
  · intro a ha
    obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨c,hc⟩ := hA x hx
    refine ⟨fun t i ↦ Option.elim i (t*d) (c t), ?_⟩
    exact scaled_arc hY hc d

variable [FiniteDimensional ℂ g]

/-- When the initial tangent space and brackets with nilpotent elements
span the Lie algebra, finitely many exponentials suffice for dominance. -/
theorem Reachable.full (h : Reachable S v A)
    (hspan : ∀ B : Submodule ℂ g, A ≤ B →
      (∀ Y : g, IsNilpotent (ad ℂ g Y) → ⁅Y,v⁆ ∈ B) → B = ⊤) :
    Reachable S v ⊤ := by
  let T := {B : Submodule ℂ g | A ≤ B ∧ Reachable S v B}
  obtain ⟨B,⟨hB,hR⟩,hm⟩ := wellFounded_gt.has_min T ⟨A,le_rfl,h⟩
  suffices he : B = ⊤ by rwa [← he]
  apply hspan B hB
  intro Y hY
  by_contra hn
  have ht : B ⊔ Submodule.span ℂ {⁅Y,v⁆} ∈ T :=
    ⟨hB.trans le_sup_left,hR.enlarge hY⟩
  apply hm _ ht
  exact lt_of_le_not_ge le_sup_left (fun hle ↦ hn
    (hle (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))))

/-- Two such sets contain elements conjugate by an automorphism acting
trivially on the center. -/
theorem Reachable.conjugate {T : Set g} {w : g}
    (h : Reachable S v ⊤) (h' : Reachable T w ⊤) :
    ∃ (x y : g) (f : g ≃ₗ⁅ℂ⁆ g), x ∈ S ∧ y ∈ T ∧ FixesCenter f ∧ f x = y := by
  obtain ⟨I,hI,F,p,hF,hp,hS,hv⟩ := h
  obtain ⟨J,hJ,G,q,hG,hq,hT,hw⟩ := h'
  obtain ⟨b,c,hb,hc,e⟩ := meet hF (fun a ↦ hv a Submodule.mem_top)
    hG (fun a ↦ hw a Submodule.mem_top) hp hq
  obtain ⟨x,f,hx,hf,ex⟩ := hS b hb
  obtain ⟨y,k,hy,hk,ey⟩ := hT c hc
  refine ⟨x,y,f.trans k.symm,hx,hy,hf.trans hk.symm,?_⟩
  exact k.symm_apply_eq.mpr (ex.trans (e.trans ey.symm))

end ClassicalFPP.InnerConjugacy
