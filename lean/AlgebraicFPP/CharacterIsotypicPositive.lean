import AlgebraicFPP.CompactInCoordinates
import AlgebraicFPP.HCForms
import ClassicalFPP.PairHermitianFormDescent

/-! Positivity on the whole character isotypic space. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open RationalComodule WithConv
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {γ : PairConjugation P}
  {X J : HC.{0} R.pair}
local notation "M" => inCoordinates R X
local notation "N" => inCoordinates R J

/-- Positivity at one normalized generator implies positivity on the
full character isotypic space when its eigenspace is one-dimensional. -/
theorem character_isotypic_positive {μ : CompactType A}
    (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ) (χ : R.K → ℂ)
    (hb : ∀ k v, b (R.action μ.action k v) = χ k * b v)
    (H : (N).InvariantHermitianForm γ) (u : J.obj.V) (hn : H.toForm u u = 1)
    (hline : ∀ x, (∀ k, J.obj.compactAction k x = χ k • x) → ∃ a : ℂ, x = a • u) :
    ∀ x : μ.isotypic (N).coaction, x.val ≠ 0 → 0 < (H.toForm x x).re := by
  letI := μ.action
  letI := (N).coaction
  obtain ⟨E,hE⟩ := compact_in_coordinates (N) μ.action
  have hs : μ.isotypic (N).coaction ≤ Submodule.span ℂ ({u} : Set J.obj.V) := by
    refine iSup_le fun f w hw ↦ ?_
    obtain ⟨v,rfl⟩ := hw
    have he (k : R.K) : J.obj.compactAction k (E f v) = χ k • E f v := by
      have h : R.action μ.action k v = χ k • v := by
        apply b.injective
        rw [hb,map_smul,smul_eq_mul]
      rw [← (E f).isIntertwining _ _,h,map_smul]
    obtain ⟨a,ha⟩ := hline _ he
    rw [hE] at ha
    exact Submodule.mem_span_singleton.mpr ⟨a,ha.symm⟩
  intro x hx
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hs x.property)
  have ha' : a ≠ 0 := fun hz ↦ hx (ha.symm.trans (by rw [hz,zero_smul]))
  rw [← ha,map_smulₛₗ H.toForm,LinearMap.smul_apply,map_smul,hn,smul_eq_mul,smul_eq_mul,mul_one]
  change 0 < (conj a * a).re
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_pos.mpr ha'

end ABPTV

end ClassicalFPP
