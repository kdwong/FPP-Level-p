import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeCircles

/-! Detection of an exchange by parabolic evaluation of its kernel. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneExchange
attribute [local instance 100] LieRing.ofAssociativeRing

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    (d : Mat →ₗ⁅ℂ⁆ End ℂ W) {s t : ℂ} {v : W}

variable {F : Type} [AddCommGroup F] [Module ℂ F] (φ : W →ₗ[ℂ] F) {σ u : ℂ}


variable {r m : ℕ} {l : Fin r → ℕ} {i k j : Fin r}
    {x : Fin r → ℝ} {h y b : ℝ} {d φ}

open CompactPlane
variable {Y₀ : Type} [AddCommGroup Y₀] [Module ℂ Y₀]
    {T : Fin r → End ℂ Y₀} {B : Fin r → End ℂ W} {R₀ : Fin r → End ℂ F}
    {p : Y₀ →ₗ[ℂ] W} {a : Fin r → ℤˣ}

variable (hR : Strings l R₀) (ev : ∀ i w, R₀ i (φ w) = φ (B i w))
    (C : Circles B d a i k)

include C hR ev in
theorem Circles.fibre (p q : ℤ) (w : W) (hw : Wt d p q w) (hn : φ w ≠ 0) :
    (l i : ℤ) ≤ |p| ∧ (l k : ℤ) ≤ |q| := by
  have left : R₀ i (φ w) = (↑((a i).val*p):ℂ) • φ w := by
    rw [ev,C.first,LinearMap.smul_apply,hw.left,map_smul,map_smul,Int.cast_mul,mul_smul]
  have right : R₀ k (φ w) = (↑((a k).val*q):ℂ) • φ w := by
    rw [ev,C.second,LinearMap.smul_apply,hw.right,map_smul,map_smul,Int.cast_mul,mul_smul]
  obtain ⟨b,hb⟩ := hR.spectrum hn i left
  obtain ⟨c,hc⟩ := hR.spectrum hn k right
  rw [rotate] at hb hc
  omega

/-- An exchange complementary to the constant comparison, or a
permutation from the dominant order to the moving order. -/
def Crossing (l : Fin r → ℕ) (x : Fin r → ℝ) (h b : ℝ) (i k : Fin r) (y : ℝ) :=
  ExchangeParameter l x h b i k y ∨
    (i ∉ moving l x h ∧ k ∈ moving l x h ∧ x k + b ≤ x i ∧ y = x i - (x k + b))

include hR ev in
theorem kernel (D : Planes m l x h) (J : FirstDegree l x h j) (hb : 0 ≤ b)
    (hd : i ≠ k) (hk : l k ≤ l i) (hc : Crossing l x h b i k y)
    (A : WeightSpan l j T) (S : Submodule ℂ W)
    (hp : LinearMap.range p ≤ S) (rot : ∀ i v, B i (p v) = p (T i v))
    (blocks : ∀ a : Fin r → ℤˣ, ∃ (d : Mat →ₗ⁅ℂ⁆ End ℂ W) (σ : ℂ),
      Circles B d a i k ∧ CompactMap T B d p ∧ Evaluation d φ σ y ∧
      (∀ X w, w ∈ S → d X w ∈ S) ∧
      ∀ w ∈ S, High d (l i) (l k) w → φ w = 0) :
    φ.comp p = 0 := by
  by_contra hne
  obtain ⟨a,v,hv,hwt⟩ := A.detect (fun n ↦ (D.degrees n).1) (φ.comp p) hne
    (R := R₀) (fun i v ↦ by rw [LinearMap.comp_apply,ev,rot];rfl) hR
  obtain ⟨d,σ,C,H,E,hs,lowest⟩ := blocks a
  have ht := C.trial H A hd (fun n ↦ (D.degrees n).1) (show p v ∈ LinearMap.range p from ⟨v,rfl⟩)
    (fun n ↦ by rw [rot,hwt,map_smul])
  have hstr := C.fibre hR ev
  have hw : p v ∈ S := hp ⟨v,rfl⟩
  change φ (p v) ≠ 0 at hv
  rcases hc with hc|⟨hi,hk',hbk,_⟩
  · exact hv (active S hs lowest hstr E D J hd hk hb hc ht hw)
  exact hv (sorting S hs lowest hstr E D J hi hk' hb hbk ht hw)

#print axioms kernel
end ClassicalFPP.SectionSeven.PlaneExchange
