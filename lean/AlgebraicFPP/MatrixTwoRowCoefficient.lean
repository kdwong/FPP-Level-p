import AlgebraicFPP.BilinearRootConditions
import AlgebraicFPP.MatrixRowCoefficient

/-! The simultaneous highest coefficient for two commuting matrix actions. -/
noncomputable section
open Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace BilinearCoefficient
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m n : ℕ}
  {U V T S W : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
  [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
local notation "M" => Matrix (Fin (m+1)) (Fin (m+1)) ℂ
local notation "N" => Matrix (Fin (n+1)) (Fin (n+1)) ℂ
local notation "L" => T →ₗ[ℂ] Module.Dual ℂ U →ₗ[ℂ] W

/-- Simultaneous tensor inclusion for a product of general linear
groups, specified on a pair of highest lines. Each pair of row
weights satisfies the ordinary integral matrix tensor hypotheses. -/
theorem two_rows
    (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ U) (ρ' : N →ₗ⁅ℂ⁆ Module.End ℂ V)
    (τ : M →ₗ⁅ℂ⁆ Module.End ℂ T) (τ' : N →ₗ⁅ℂ⁆ Module.End ℂ S)
    (σ : M →ₗ⁅ℂ⁆ Module.End ℂ W) (σ' : N →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hc : ∀ X Y, Commute (σ X) (σ' Y))
    {a c : Fin (m+1) → ℤ} {b d : Fin (n+1) → ℤ}
    (ha : Antitone a) (hb : Antitone b) (hc' : Antitone c) (hd : Antitone d)
    (hu : MatrixActionIrreducible ρ) (hv : MatrixActionIrreducible ρ')
    (ht : MatrixActionIrreducible τ) (hs : MatrixActionIrreducible τ')
    (hU : MatrixActionHasHighestWeight ρ a) (hV : MatrixActionHasHighestWeight ρ' b)
    (hT : MatrixActionHasHighestWeight τ c) (hS : MatrixActionHasHighestWeight τ' d)
    {w : W} (hw : MatrixWeightRootConditions σ a c w)
    (hw' : MatrixWeightRootConditions σ' b d w) :
    ∃ (u : U) (v : V) (t : T) (s : S) (φ : Module.Dual ℂ U) (ψ : Module.Dual ℂ V)
      (G : S →ₗ[ℂ] Module.Dual ℂ V →ₗ[ℂ] (L)),
      φ u = 1 ∧ ψ v = 1 ∧ G s ψ t φ = w ∧
      (∀ (x : Fin (m+1) → ℂ) y, φ (ρ (diagonal x) y) = (∑ i, (a i : ℂ) * x i) * φ y) ∧
      (∀ (x : Fin (n+1) → ℂ) y, ψ (ρ' (diagonal x) y) = (∑ i, (b i : ℂ) * x i) * ψ y) ∧
      (∀ X r l y f, G r l (τ X y) f = σ X (G r l y f) + G r l y (f.comp (ρ X))) ∧
      (∀ X r l y f, G (τ' X r) l y f = σ' X (G r l y f) + G r (l.comp (ρ' X)) y f) := by
  obtain ⟨u,t,φ,F,hφ,hF,hφ',h₁,h₂⟩ :=
    matrix_row_coefficient ρ σ τ a c ha hc' hu ht hU hT w hw
  have hroot := root_conditions σ σ' hc hw' hF h₂
  obtain ⟨v,s,ψ,G,hψ,hG,hψ',h₃,h₄⟩ :=
    matrix_row_coefficient ρ' (action T (Module.Dual ℂ U) σ') τ'
      b d hb hd hv hs hV hS F hroot
  refine ⟨u,v,t,s,φ,ψ,G,hφ,hψ,by rw [hG,hF],hφ',hψ',?_,?_⟩
  · intro X r l y f
    let A : Module.End ℂ (Module.Dual ℂ U) := LinearMap.lcomp ℂ ℂ (ρ X)
    let B := defect (τ X) (σ X) A
    have he : B F = 0 := by
      ext z η
      exact sub_eq_zero.mpr (h₁ X z η)
    have H : B (G r l) = 0 := h₄ B
      (defect_commutes (τ X) (σ X) A σ' (fun Y w ↦ LinearMap.congr_fun (hc X Y).eq w)) he r l
    exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun H y) f)
  intro X r l y f
  exact LinearMap.congr_fun (LinearMap.congr_fun (h₃ X r l) y) f

end BilinearCoefficient

end ClassicalFPP
