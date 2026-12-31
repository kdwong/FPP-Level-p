import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeInside

/-! Compact orientations of the embedded exchange. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace ClassicalFPP.SectionSeven.PlaneExchange
attribute [local instance 100] LieRing.ofAssociativeRing
open Axes

open OrdinaryGrading
variable {J g : Type} [Fintype J] [DecidableEq J] [LieRing g] [LieAlgebra ℂ g]
    {Q : Matrix J J ℂ} (L : g →ₗ⁅ℂ⁆ Matrix J J ℂ) (P : PairedFrame Q (Fin 4))

variable {r : ℕ} {i k : Fin r} {T : Fin r → g} {H : g} {θ s : ℂ}
local notation "F" => P.frame

theorem signed_square (a : ℤˣ) : (a.val:ℂ)*a.val = 1 := by
  rw [← Int.cast_mul,←Units.val_mul,Int.units_mul_self];simp

theorem placed (V : Inside L P.frame)
    (hθ : θ * θ = -1) (hs : s = 1 ∨ s = -1)
    (hh : L H = s • P.frame.gl M)
    (h₁' : L (T i) = θ • P.frame.gl J₁) (h₂' : L (T k) = θ • P.frame.gl J₂)
    (hR : ∀ n, n ≠ i → n ≠ k → P.frame.gl 1 * L (T n) = 0 ∧ L (T n) * P.frame.gl 1 = 0)
    (a : Fin r → ℤˣ) :
    ∃ B₀ : Placement H T a i k,
      (L (B₀.emb X))ᵀ = -(L (B₀.emb X)) ∧ (L (B₀.emb U))ᵀ = -(L (B₀.emb U)) ∧
        ∀ Z : g, P.frame.gl 1 * L Z = 0 → L Z * P.frame.gl 1 = 0 →
          ∀ W, ⁅Z,B₀.emb W⁆ = 0 := by
  let z := fun n ↦ ((a n).val:ℂ)*θ
  have hz (n : Fin r) : z n * z n = -1 := by
    unfold z
    rw [mul_mul_mul_comm,signed_square,hθ,one_mul]
  obtain ⟨C,hC⟩ := unit_basis (hz i) (hz k)
  let d := V.lift.comp (change C)
  have hd (x) : L (d x) = P.frame.gl (change C x) := V.realize _
  have hc : change C M = M := change_eq _ (by rw [hC,grading])
  have h₁'' : change C h₁ = z i • J₁ := change_eq _ (by rw [hC,first_axis (hz i)])
  have h₂'' : change C h₂ = z k • J₂ := change_eq _ (by rw [hC,second_axis (hz k)])
  have hr (Z) (he : P.frame.gl 1 * L Z = 0) (hf : L Z * P.frame.gl 1 = 0)
      (x : Mat) : ⁅Z,d x⁆ = 0 := V.disjoint he hf _
  have ht (x : Mat) (e : xᵀ * duality = -(duality * x)) : (L (d x))ᵀ = -L (d x) := by
    rw [hd]
    exact P.compact _ (compact_change (hz i) (hz k) C hC x e)
  refine ⟨⟨d,V.inj.comp (inj_change C),s,hs,V.faithful ?_,V.spans hh C,
      V.faithful ?_,V.faithful ?_,fun n hi hk ↦ hr _ (hR n hi hk).1 (hR n hi hk).2⟩,
    ht _ duality_X,ht _ duality_U,hr⟩
  · rw [hh,map_smul d,map_smul L,hd,hc]
  · rw [h₁',map_smul L,hd,h₁'',map_smul,smul_smul,show (↑(a i).val:ℂ) * z i = θ by
      unfold z; rw [←mul_assoc,signed_square,one_mul]]
  rw [h₂',map_smul L,hd,h₂'',map_smul,smul_smul,show (↑(a k).val:ℂ) * z k = θ by
    unfold z; rw [←mul_assoc,signed_square,one_mul]]

#print axioms placed
end ClassicalFPP.SectionSeven.PlaneExchange
