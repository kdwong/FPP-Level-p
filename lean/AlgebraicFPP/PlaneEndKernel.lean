import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndCoefficient

/-! Exclusion of a vanishing end intertwiner on the selected neighbour. -/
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


theorem change_orientation (a : ℤˣ) (hθ : θ * θ = -1) :
    (a.val:ℂ)*θ*((a.val:ℂ)*θ) = -1 := by
  rcases Int.units_eq_one_or a with rfl|rfl <;> simp [hθ]

theorem end_weight {a : ℤˣ} {w d : ℤ} {k : ℕ}
    (hd : |d| = 1) (hw : 2*a.val*(k:ℤ) = w + d) :
    (w:ℂ)/2 = (a.val:ℂ)*((k:ℂ)-1/2) ∨
    ((w:ℂ)/2 = (a.val:ℂ)*((k:ℂ)+1/2) ∧ (d:ℂ) = -(a.val:ℂ)) := by
  have hsign : d = a.val ∨ d = -a.val := by
    rw [abs_eq_max_neg] at hd
    rcases Int.units_eq_one_or a with rfl|rfl <;> norm_num <;> omega
  have hw' : (2:ℂ) * (a.val:ℂ) * (k:ℂ) = (w:ℂ) + (d:ℂ) := by exact_mod_cast hw
  rcases hsign with rfl|rfl
  · left
    linear_combination -hw'/2
  · right
    push_cast at hw' ⊢
    exact ⟨by linear_combination -hw'/2,rfl⟩

theorem Row.oriented {c q' : ℂ} (hp : Row F D E K θ q p)
    (he : q = c*q') : Row F D E K (c*θ) q' p where
  even s := by rw [hp.even,he]; congr 1;ring
  odd := hp.odd

theorem evaluation_kernel
    {S : Submodule ℂ W} {b : ℕ} {x : ℂ} (i : Fin r)
    (hi : e (i,false) ∈ D) (hj : e (i,true) ∈ D) (hD : D.card = 2*b+1)
    (hθ : θ * θ = -1) (hl : ∀ i, 2 ≤ l i) (hu : l i ≤ 2*b+1)
    (hx : x ≠ (l i:ℂ)/2)
    (hf : Function.Surjective (TensorProduct.lift f)) (h : RotationLaw C e f F θ T)
    (hR : Strings l R) (p₀ : Y →ₗ[ℂ] W) (φ : W →ₗ[ℂ] Z)
    (hg : ∀ a y, R a (φ (p₀ y)) = φ (p₀ (T a y)))
    (hp : ∀ y, p₀ y ∈ S)
    (hc : ∀ w, ∀ v ∈ C.space w, Row F D E K θ ((w i:ℂ)/2) (p₀.comp (f v)))
    (he : ∀ a : ℤˣ, Retains S F D E K (a.val*θ) (l i) b ∧
      ∃ L, Vector D E K (a.val*θ) L ∧ Evaluation D E K (a.val*θ) L φ
        (e (i,false)) (e (i,true)) b x ∧ ∀ t ∈ D, ∀ z ∈ S, L t z ∈ S) :
    φ.comp p₀ = 0 := by
  by_contra hn
  obtain ⟨a,w,d,v,s,hv,hz,hnz,hw⟩ := detect C e f hθ hl hf h hR hg hn
  obtain ⟨hr,L,hlv,hev,hS⟩ := he (a i)
  have hv' := hc _ v hv
  have hp' : ∀ t, (p₀.comp (f v)) t ∈ S := fun _ ↦ hp _
  rcases end_weight (hw i).1 (hw i).2 with hh|⟨hh,hd⟩
  · have hzero := hr.least (hl i) hu (hv'.oriented hh) hp' s
    exact hnz (show φ ((p₀.comp (f v)) s) = 0 by rw [hzero,map_zero])
  · have hz' := hz i (Finset.mem_univ i)
    simp only [hd,neg_mul] at hz'
    have hij : e (i,false) ≠ e (i,true) := fun h ↦ Bool.false_ne_true
      (congrArg Prod.snd (e.injective h))
    exact hx (hr.adjacent (hl i) hu (change_orientation _ hθ) hi hj hij hD
      (hv'.oriented hh) hev hlv hS hp' hz' hnz)

#print axioms evaluation_kernel
end ClassicalFPP.SectionSeven.PlaneEnd
