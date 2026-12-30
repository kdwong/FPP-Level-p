import ClassicalFPP.SphericalMomentsValue

/-! Rational continuation in the two exponents of a complex spherical kernel. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ComplexMoments
open SphericalMoments

/-- First evaluate in the second parameter, then in the first. -/
def Value (x y : ℂ) (F : ℕ → ℕ → ℂ) (c : ℂ) : Prop :=
  ∃ f : ℕ → ℂ, (∀ m, HasValue y (F m) (f m)) ∧ HasValue x f c

namespace Value

variable {x y c e : ℂ} {F G : ℕ → ℕ → ℂ}

theorem unique (h : Value x y F c) (k : Value x y F e) : c = e := by
  obtain ⟨f,hf,hc⟩ := h
  obtain ⟨g,hg,he⟩ := k
  exact (hc.congr fun m ↦ (hf m).unique (hg m)).unique he

theorem const (x y c : ℂ) : Value x y (fun _ _ ↦ c) c :=
  ⟨fun _ ↦ c,fun _ ↦ HasValue.const _ _,HasValue.const _ _⟩

theorem first (x y : ℂ) : Value x y (fun m _ ↦ (m:ℂ)) x :=
  ⟨fun m ↦ (m:ℂ),fun _ ↦ HasValue.const _ _,HasValue.parameter x⟩

theorem second (x y : ℂ) : Value x y (fun _ n ↦ (n:ℂ)) y :=
  ⟨fun _ ↦ y,fun _ ↦ HasValue.parameter y,HasValue.const x y⟩

theorem congr (h : Value x y F c) (e : ∀ m n, F m n = G m n) : Value x y G c :=
  (show F = G from funext fun m ↦ funext (e m)) ▸ h

theorem add (h : Value x y F c) (k : Value x y G e) :
    Value x y (fun m n ↦ F m n + G m n) (c+e) := by
  obtain ⟨f,hf,hc⟩ := h
  obtain ⟨g,hg,he⟩ := k
  exact ⟨fun m ↦ f m + g m,fun m ↦ (hf m).add (hg m),hc.add he⟩

theorem mul (h : Value x y F c) (k : Value x y G e) :
    Value x y (fun m n ↦ F m n * G m n) (c*e) := by
  obtain ⟨f,hf,hc⟩ := h
  obtain ⟨g,hg,he⟩ := k
  exact ⟨fun m ↦ f m * g m,fun m ↦ (hf m).mul (hg m),hc.mul he⟩

theorem sub (h : Value x y F c) (k : Value x y G e) :
    Value x y (fun m n ↦ F m n - G m n) (c-e) := by
  obtain ⟨f,hf,hc⟩ := h
  obtain ⟨g,hg,he⟩ := k
  exact ⟨fun m ↦ f m - g m,fun m ↦ (hf m).sub (hg m),hc.sub he⟩

end Value

end ClassicalFPP.ComplexMoments
