import SharedGK.Modules.Basic
import ClassicalFPP.RightDerivedShortExact

/-! Exactness at the first object of a short exact sequence after right derivation. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 640000
set_option maxRecDepth 2900
namespace ClassicalFPP
namespace RightDerived
open private ClassicalFPP.RightDerived.derivedSingleTriangle
  ClassicalFPP.RightDerived.derivedSingleTriangle_distinguished
  from ClassicalFPP.RightDerivedShortExact

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive]

/-- The portion of the long exact sequence ending in the map
induced by the subobject. -/
theorem previous_exact (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ) :
    ∃ E : ShortComplex D, E.Exact ∧
      Nonempty (E.X₁ ≅ (F.rightDerived n).obj S.X₃) ∧
      Nonempty (E.X₂ ≅ (F.rightDerived (n+1)).obj S.X₁) ∧
      Nonempty (E.X₃ ≅ (F.rightDerived (n+1)).obj S.X₂) := by
  let T := ClassicalFPP.RightDerived.derivedSingleTriangle F S hS
  have hd : T ∈ distTriang (DerivedCategory D) :=
    ClassicalFPP.RightDerived.derivedSingleTriangle_distinguished F S hS
  have hn : (n:ℤ) + 1 = ((n+1:ℕ):ℤ) := by simp
  let E := ShortComplex.mk _ _
    (DerivedCategory.HomologySequence.δ_comp T hd (n:ℤ) ((n+1:ℕ):ℤ) hn)
  exact ⟨E,DerivedCategory.HomologySequence.exact₁ T hd _ _ hn,
    ⟨(totalOnInjectives_singleHomologyNatIso F n).app S.X₃⟩,
    ⟨(totalOnInjectives_singleHomologyNatIso F (n+1)).app S.X₁⟩,
    ⟨(totalOnInjectives_singleHomologyNatIso F (n+1)).app S.X₂⟩⟩

end RightDerived

end ClassicalFPP
