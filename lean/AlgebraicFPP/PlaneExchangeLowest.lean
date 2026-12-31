import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallCosts
import AlgebraicFPP.PlaneExchangeWeights
import ClassicalFPP.SectionSevenBranching

/-! The lowest compact type of the entire Levi at a two-plane exchange. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionSeven.PlaneExchange
open PlaneRotation CompactPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι Y : Type} [Fintype ι] [AddCommGroup Y] [Module ℂ Y]
    {r b : ℕ} {l : Fin r → ℕ} {R : Fin r → End ℂ Y} {z : Fin r → ℤ}

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    {d : Mat →ₗ⁅ℂ⁆ End ℂ W} {T : ι → End ℂ W} {𝒜 : Set (End ℂ W)}
    {𝒮 : Set (End ℂ Y)} {i k : Fin r} {s t : ℤ} {S : Submodule ℂ W}
    {u : ι → Fin r}

def highSpace (d : Mat →ₗ⁅ℂ⁆ End ℂ W) (s t : ℤ) (S : Submodule ℂ W) : Submodule ℂ W where
  carrier := { v | High d s t v ∧ v ∈ S }
  zero_mem' := ⟨⟨⟨by simp,by simp⟩,map_zero _,map_zero _⟩,S.zero_mem⟩
  add_mem' := fun {a b} ha hb ↦ ⟨⟨ha.1.toWt.add hb.1.toWt,by
    rw [map_add,ha.1.first,hb.1.first,zero_add],by
    rw [map_add,ha.1.second,hb.1.second,zero_add]⟩,S.add_mem ha.2 hb.2⟩
  smul_mem' := fun c a ha ↦ ⟨⟨Wt.smul c ha.1.toWt,by
    rw [map_smul,ha.1.first,smul_zero],by
    rw [map_smul,ha.1.second,smul_zero]⟩,S.smul_mem c ha.2⟩

def Preserves (d : Mat →ₗ⁅ℂ⁆ End ℂ W) (S : Submodule ℂ W) (Z : End ℂ W) : Prop :=
  (∀ w ∈ S, Z w ∈ S) ∧ ∀ B, Function.Commute (d B) Z

theorem Preserves.high {Z : End ℂ W} (h : Preserves d S Z)
    (v : W) (hv : v ∈ highSpace d s t S) : Z v ∈ highSpace d s t S := by
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,h.1 _ hv.2⟩
  · rw [h.2 _ _,hv.1.left,map_smul]
  · rw [h.2 _ _,hv.1.right,map_smul]
  · rw [h.2 _ _,hv.1.first,map_zero]
  rw [h.2 _ _,hv.1.second,map_zero]

def Least (R : Fin r → End ℂ Y) (u : ι → Fin r) (i k : Fin r)
    (s t : ℤ) (y : ι → ℤ) : Prop :=
  ∀ (z : Fin r → ℤ), Visible R z → ∀ (A B p q : ℤ), ExchangeWeight A B p q →
    |p| = |z i| → |q| = |z k| →
    (s+2)^2+t^2 + ∑ j, (y j)^2 ≤ (A+2)^2+B^2 + cost u z

theorem retain (hs : Strings l R) (a₀ : Fin r → ℤˣ)
    (h : Factors T 𝒜 (R ∘ u) 𝒮 (fun j ↦ (stringWeight l a₀ 0 (u j):ℂ)))
    (ht : ∀ j, Preserves d S (T j)) (ha : ∀ A ∈ 𝒜, Preserves d S A)
    (hn : ∀ y : ι → ℤ, Least R u i k s t y → ∀ v, High d s t v →
      (∀ j, T j v = (y j:ℂ) • v) → v ∈ S → v = 0)
    (hl : ∀ A B p q : ℤ, ExchangeWeight A B p q → (l i:ℤ) ≤ |p| →
      (l k:ℤ) ≤ |q| → (s+2)^2+t^2 ≤ (A+2)^2+B^2)
    (v : W) (hv : High d s t v) (he : v ∈ S) : v = 0 := by
  by_contra hne
  have hP : Stable T (highSpace d s t S) := fun j ↦ (ht j).high
  obtain ⟨a,w,hw,hw',eq⟩ := h.occurs hP (fun A hA ↦ (ha A hA).high) (v := v) ⟨hv,he⟩ hne
  let y := fun j ↦ (a j).val * stringWeight l a₀ 0 (u j)
  refine hw' (hn y ?_ w hw.1 (fun j ↦ ?_) hw.2)
  · intro z hz A B p q hc hp hq
    have cy : ∑ j, (y j)^2 = cost u (stringWeight l a₀ 0) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [y,mul_pow,show (a j).val ^ 2 = 1 by
        rw [sq,← Units.val_mul,Int.units_mul_self];rfl,one_mul]
    rw [cy]
    exact add_le_add (hl A B p q hc (hp.symm ▸ hz.degree hs i)
      (hq.symm ▸ hz.degree hs k)) (hz.cost_le hs u a₀)
  simpa only [y,Int.cast_mul] using eq j

#print axioms retain
end ClassicalFPP.SectionSeven.PlaneExchange
