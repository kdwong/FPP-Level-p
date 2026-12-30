import AlgebraicFPP.AngularRootStep

/-! Character equations on a split Cartan and the nilradical of a chamber. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular

set_option autoImplicit false
set_option maxHeartbeats 430000

open CategoryTheory Representations
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  {W : Type} [AddCommGroup W] [Module ℂ W]

open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (r : A →ₐ[ℂ] B) (d : TauCeti.Comodule ℂ B W)

open Module
open scoped Pointwise
variable (𝔞 : LieSubalgebra ℂ g)

/-- The infinitesimal character of the inducing fibre on the Cartan,
together with trivial action of the chosen nilradical. -/
def Chamber (P : GKCoordinates A g) [P.Presentation] (r : A →ₐ[ℂ] B)
    (d : TauCeti.Comodule ℂ B W) (𝔞 : LieSubalgebra ℂ g)
    (lam₀ : Dual ℂ 𝔞) (n : Submodule ℂ g) : Condition P W :=
  fun X e ↦ Compact P r d X e ∧
    (∀ H : 𝔞, ∀ v, e (X.action H.val v) = lam₀ H • e v) ∧
    (∀ Y ∈ n, ∀ v, e (X.action Y v) = 0)

/-- The nilpotent equations together with the character equations
on the hyperplane of a root. -/
def common (α lam₀ : Dual ℂ 𝔞) (n : Submodule ℂ g) : Set (g × ℂ) :=
  {y | (y.1 ∈ n ∧ y.2 = 0) ∨ ∃ H : 𝔞, α H = 0 ∧ y = (H.val, lam₀ H)}

theorem common_stable (α lam₀ : Dual ℂ 𝔞) (n : Submodule ℂ g) (L : g)
    (hn : ∀ Y ∈ n, ⁅L,Y⁆ ∈ n) (hc : ∀ H : 𝔞, α H = 0 → ⁅L,H.val⁆ = 0) :
    Stable L (common 𝔞 α lam₀ n) := by
  intro y hy
  left
  refine ⟨?_, rfl⟩
  rcases hy with h | ⟨H,hH,rfl⟩
  · exact hn _ h.1
  · change ⁅L,H.val⁆ ∈ n
    rw [hc H hH]
    exact n.zero_mem

theorem chamber_iff_side (α lam₀ μ : Dual ℂ 𝔞) (n : Submodule ℂ g)
    (H : 𝔞) (E : g) (s : ℂ) (hH : α H ≠ 0)
    (hker : ∀ Y, α Y = 0 → lam₀ Y = μ Y) (hμ : μ H = s+1)
    (X : Representations.{0} P) (e : X.V →ₗ[ℂ] W) :
    Chamber P r d 𝔞 μ (n ⊔ Submodule.span ℂ {E}) X e ↔
      Side P r d (common 𝔞 α lam₀ n) H.val E s X e := by
  constructor
  · rintro ⟨hk,hm,hn⟩
    refine ⟨hk, ?_, fun v ↦ (hm H v).trans (by rw [hμ]), fun v ↦ hn E
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton E))) v⟩
    intro y hy v
    rcases hy with h | ⟨Y,hY,rfl⟩
    · rw [hn _ (Submodule.mem_sup_left h.1), h.2, zero_smul]
    · exact (hm Y v).trans (by change μ Y • e v = lam₀ Y • e v; rw [hker Y hY])
  · rintro ⟨hk,hm,ha,he⟩
    refine ⟨hk,?_,?_⟩
    · intro Y v
      let z := α Y / α H
      let Z := Y - z • H
      have hz : α Z = 0 := by
        rw [show Z = Y - z • H from rfl, map_sub, map_smul, smul_eq_mul,
          show z * α H = α Y from div_mul_cancel₀ _ hH, sub_self]
      have ht := hm (Z.val,lam₀ Z) (Or.inr ⟨Z,hz,rfl⟩) v
      change e (X.action (Y.val - z • H.val) v) = lam₀ Z • e v at ht
      rw [hker Z hz, show Z = Y - z • H from rfl, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, map_sub, map_smul, ha, map_sub, map_smul, hμ,
        smul_eq_mul, sub_smul, mul_smul] at ht
      exact sub_left_inj.mp ht
    · intro Y hY v
      obtain ⟨Z,hZ,T,hT,rfl⟩ := Submodule.mem_sup.mp hY
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hT
      have h₀ : e (X.action Z v) = (0 : ℂ) • e v := hm (Z,0) (Or.inl ⟨hZ,rfl⟩) v
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_add,
        map_smul, h₀, he, zero_smul, smul_zero, add_zero]

/-- In a single adjacent passage the parameter on the Cartan
decreases by the root, exactly compensating the change of half sum. -/
theorem adjacent_change (α lam₀ : Dual ℂ 𝔞) (n : Submodule ℂ g)
    (H : 𝔞) (E F : g) (hH : α H = 2) (ht : IsSl2Triple H.val E F)
    (hr : PreservesLine P r (angular E F))
    (hn : ∀ Y ∈ n, ⁅angular E F,Y⁆ ∈ n)
    (hc : ∀ Y : 𝔞, α Y = 0 → ⁅angular E F,Y.val⁆ = 0)
    (D : Set ℂ) (hw : ∀ X : Representations.{0} P, Weights (X.action (angular E F)) D)
    (hs : lam₀ H - 1 ∉ exceptional D) :
    Changes (Chamber P r d 𝔞 lam₀ (n ⊔ Submodule.span ℂ {E}))
      (Chamber P r d 𝔞 (lam₀ - α) (n ⊔ Submodule.span ℂ {-F})) := by
  let C := common 𝔞 α lam₀ n
  have h₀ : α H ≠ 0 := by rw [hH]; norm_num
  have h₁ : α (-H) ≠ 0 := by rw [map_neg]; exact neg_ne_zero.mpr h₀
  have hk (Y) (hy : α Y = 0) : lam₀ Y = (lam₀ - α) Y := by rw [LinearMap.sub_apply, hy, sub_zero]
  have hμ : (lam₀ - α) (-H) = -(lam₀ H - 1) + 1 := by
    rw [map_neg, LinearMap.sub_apply, hH]
    ring
  refine (Changes.of_iff (chamber_iff_side (P := P) r d 𝔞 α lam₀ lam₀ n H E (lam₀ H-1)
    h₀ (fun _ _ ↦ rfl) (sub_add_cancel _ _).symm)).trans ?_
  exact (simple_root_change r d C H.val E F (lam₀ H-1) ht hr
    (common_stable 𝔞 α lam₀ n _ hn hc) D hw hs).trans
      (Changes.of_iff fun X e ↦
        (chamber_iff_side r d 𝔞 α lam₀ (lam₀ - α) n (-H) (-F) (-(lam₀ H - 1)) h₁ hk hμ X e).symm)

end ClassicalFPP.OrdinaryInduction.Angular
