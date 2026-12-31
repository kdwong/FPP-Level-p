import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndObstruction
import AlgebraicFPP.PlaneCompactStrings

/-! Selection of a pure tensor with nonzero evaluation at an end. -/
noncomputable section
open Module ClassicalFPP.SpinClifford
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd

variable {I : Type} [Fintype I] {X W : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup W] [Module ℂ W]
variable {F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X} {D : Finset I} {E : End ℂ W} {K : I → I → End ℂ W} {θ q : ℂ}
    {p : X →ₗ[ℂ] W} {L : I → End ℂ W}


open CompactPlane
variable {Y Z V : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup V] [Module ℂ V] {u : V} {r : ℕ} {l : Fin r → ℕ} {j : Fin r}
    (C : EvenRow (increment l j) u) (e : PairedAxes r I)
    (f : V →ₗ[ℂ] X →ₗ[ℂ] Y)
    {T : Fin r → End ℂ Y} {R : Fin r → End ℂ Z} {g : Y →ₗ[ℂ] Z}

def RotationLaw (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X) (θ : ℂ)
    (T : Fin r → End ℂ Y) : Prop :=
  ∀ w, ∀ v ∈ C.space w, ∀ s i, (2:ℂ) • T i (f v s) =
    (w i : ℂ) • f v s + f v (spinWeightOp F e θ i s)

theorem detect (hθ : θ * θ = -1) (hl : ∀ i, 2 ≤ l i)
    (hf : Function.Surjective (TensorProduct.lift f)) (h : RotationLaw C e f F θ T)
    (hR : Strings l R) (hg : ∀ i y, R i (g y) = g (T i y)) (hne : g ≠ 0) :
    ∃ (a : Fin r → ℤˣ) (w d : Fin r → ℤ) (v : V) (s : X), v ∈ C.space w ∧
      s ∈ polarization F e (fun i ↦ (d i:ℂ)*θ) Finset.univ ∧ g (f v s) ≠ 0 ∧
      ∀ i, |d i| = 1 ∧ 2*(a i).val*(l i:ℤ) = w i + d i := by
  let M := f.compr₂ g
  obtain ⟨y,hy⟩ : ∃ y, g y ≠ 0 := by
    by_contra! hu
    exact hne (LinearMap.ext hu)
  obtain ⟨v,hv⟩ : ∃ v, M v ≠ 0 := by
    by_contra! hu
    have hz : g.comp (TensorProduct.lift f) = 0 := TensorProduct.ext' fun v s ↦
      LinearMap.congr_fun (hu v) s
    obtain ⟨z,rfl⟩ := hf y
    exact hy (LinearMap.congr_fun hz z)
  obtain ⟨w,v,hv,hn⟩ := C.component M hv
  obtain ⟨s,hs⟩ : ∃ s, M v s ≠ 0 := by
    by_contra! hu
    exact hn (LinearMap.ext hu)
  obtain ⟨d,s,hd,hz,hn'⟩ := polarization.component F e θ hθ (M v) hs Finset.univ
  obtain ⟨a,n,φ,hφ,hφ'⟩ := hR _ hn'
  let B := f.compr₂ (φ.comp g)
  have hrot : Rotations C F e θ (stringWeight l a n) B := by
    intro w v hv s i
    change (w i:ℂ) • φ (g (f v s)) + φ (g (f v (spinWeightOp F e θ i s))) =
      (↑(2*stringWeight l a n i:ℤ):ℂ) • φ (g (f v s))
    rw [←map_smul,←map_smul,←map_add,←map_add,←h _ v hv,map_smul,map_smul,
      ← hg,hφ',Int.cast_mul,Int.cast_ofNat,mul_smul]
  have kw := hrot.weight hθ hv hd hz hφ
  have hw : C.space w ≠ ⊥ := fun h₀ ↦ hn (by
    rw [show v = 0 from by rwa [h₀,Submodule.mem_bot] at hv,map_zero])
  let P : PairedWeight l {j} (stringWeight l a n) :=
    ⟨_,(increment_row l j) ▸ C.diagram,w,d,hw,hd,kw⟩
  have hzero := no_raise _ (P.polytope hl) a n rfl
  subst n
  refine ⟨a,w,d,v,s,hv,hz,hn',fun i ↦ ⟨hd i,?_⟩⟩
  simpa [stringWeight,mul_assoc] using kw i

#print axioms detect
end ClassicalFPP.SectionSeven.PlaneEnd
