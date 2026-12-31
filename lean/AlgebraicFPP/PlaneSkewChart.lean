import SharedGK.Modules.Basic
import ClassicalFPP.ConjugateCartanGrading
import ClassicalFPP.SpectralPartEigenbasis

/-! Alternating forms in a joint eigenbasis of two split semisimple elements.
The first element cuts out the Levi and the second determines the parabolic. -/
noncomputable section
open Module Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd
variable {ι Ω g : Type} [LieRing g] [LieAlgebra ℂ g]
    {d h : ι → ℝ} {H : g}

/-- The $(p,q)$-entry represents the alternating form $(v,w)↦B(v,Xw)$.
Only pairs of opposite first weights lie in the Levi. -/
structure SkewChart (d h : ι → ℝ) (H : g) where
  form : g →ₗ[ℂ] Matrix ι ι ℂ
  inj : Function.Injective form
  skew : ∀ X p q, form X p q = -form X q p
  support : ∀ X p q, d p + d q ≠ 0 → form X p q = 0
  onto : ∀ Y : Matrix ι ι ℂ, (∀ p q, Y p q = -Y q p) →
    (∀ p q, d p + d q ≠ 0 → Y p q = 0) → ∃ X, form X = Y
  action : ∀ X p q, form ⁅H,X⁆ p q = (↑(-(h p + h q)):ℂ) * form X p q

/-- A choice of one order for each alternating pair of positive degree. -/
structure PositivePairs (d h : ι → ℝ) (Ω : Type) where
  a : Ω → ι
  b : Ω → ι
  unique : ∀ k l, a k = a l → b k = b l → k = l
  oriented : ∀ k l, a k = b l → b k ≠ a l
  supported : ∀ k, d (a k) + d (b k) = 0
  pos : ∀ k, h (a k) + h (b k) < 0
  full : ∀ p q, p ≠ q → d p + d q = 0 → h p + h q < 0 →
    ∃ k, (p = a k ∧ q = b k) ∨ (q = a k ∧ p = b k)

def skewEntry (i j : ι) : Matrix ι ι ℂ :=
  of fun p q ↦ (if p = i ∧ q = j then 1 else 0) - (if q = i ∧ p = j then 1 else 0)

namespace SkewChart
variable (C : SkewChart d h H) (P : PositivePairs d h Ω)

theorem vanishes {p q : ι} (he : 0 ≤ h p + h q) (X : g) (hx : X ∈ positiveAdjointSpace H) :
    C.form X p q = 0 := by
  let f : g →ₗ[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ p q).comp C.form
  suffices ht : positiveAdjointSpace H ≤ LinearMap.ker f from ht hx
  refine iSup_le fun z ↦ iSup_le fun hz U hu ↦ ?_
  have heq : ⁅H,U⁆ = z • U := End.mem_eigenspace_iff.mp hu
  have he' := C.action U p q
  rw [heq,map_smul,Matrix.smul_apply,smul_eq_mul] at he'
  have hn : z ≠ (↑(-(h p + h q)):ℂ) := by
    intro hh
    rw [hh,Complex.ofReal_re] at hz
    linarith
  exact (mul_eq_zero.mp (show (z-(↑(-(h p+h q)):ℂ)) * C.form U p q = 0 by
    rw [sub_mul,he',sub_self])).resolve_left (sub_ne_zero.mpr hn)

theorem basis_element (k : Ω) :
    ∃ X ∈ positiveAdjointSpace H, C.form X = skewEntry (P.a k) (P.b k) := by
  let Y := skewEntry (P.a k) (P.b k)
  obtain ⟨X,hX⟩ := C.onto Y (fun p q ↦ by simp [Y,skewEntry,neg_sub])
    (fun p q h ↦ by
      have h₁ : ¬ (p = P.a k ∧ q = P.b k) := by rintro ⟨rfl,rfl⟩; exact h (P.supported _)
      have h₂ : ¬ (q = P.a k ∧ p = P.b k) := by
        rintro ⟨rfl,rfl⟩; exact h ((add_comm _ _).trans (P.supported _))
      simp [Y,skewEntry,h₁,h₂])
  let t : ℂ := ↑(-(h (P.a k) + h (P.b k)))
  have ht : 0 < t.re := by unfold t;rw [Complex.ofReal_re];exact neg_pos.mpr (P.pos k)
  refine ⟨X,Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem ht
    (End.mem_eigenspace_iff.mpr ?_)),hX⟩
  change ⁅H,X⁆ = t • X
  apply C.inj
  ext p q
  rw [C.action,map_smul,Matrix.smul_apply,smul_eq_mul,hX]
  simp only [Y,skewEntry,of_apply]
  by_cases he : p = P.a k ∧ q = P.b k
  · rcases he with ⟨rfl,rfl⟩; rfl
  by_cases he' : q = P.a k ∧ p = P.b k
  · rcases he' with ⟨rfl,rfl⟩; rw [add_comm (h (P.b k))]
  simp [he,he']

#print axioms basis_element
end SkewChart
end ClassicalFPP.SectionSeven.PlaneEnd
