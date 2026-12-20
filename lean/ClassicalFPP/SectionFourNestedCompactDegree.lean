import ClassicalFPP.ParabolicCompactDegree
import ClassicalFPP.SectionFourNormalizedStagesInput

/-! Additivity of the compact nilradical dimensions in genuine nested parabolics. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

universe u v
variable {A₀ B₁ B₂ : Type u} {g₀ : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B₁] [HopfAlgebra ℂ B₁]
  [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀}
local notation "g" => ℂ ⊗[ℝ] g₀

/-- The actual parabolic projection sends compact vectors to compact vectors. -/
theorem parabolicProjection_mem_compact (Q : ProperThetaStableParabolic P B₂)
    (x : Q.q) (hx : (x : g) ∈ P.k) : (Q.projection x : g) ∈ P.k := by
  exact (Q.compactParabolicProjection ⟨⟨x.val, hx⟩, x.property⟩).val.property

/-- An actual nilradical and its Levi have zero intersection. -/
theorem parabolic_radical_levi_disjoint (Q : ProperThetaStableParabolic P B₂) :
    Disjoint Q.u.toSubmodule Q.l.toSubmodule := by
  rw [disjoint_iff]
  apply le_antisymm ?_ bot_le
  intro x hx
  let l : Q.l := ⟨x, hx.2⟩
  have he := (Q.projection_kernel (LieSubalgebra.inclusion Q.levi_le_parabolic l)).mpr hx.1
  rw [Q.projection_levis] at he
  exact congrArg Subtype.val he

/-- The decomposition of a nested nilradical restricts to the actual compact part. -/
theorem nested_compact_radical_split (Q₁ : ProperThetaStableParabolic P B₁)
    (Q₂ : ProperThetaStableParabolic P B₂) (hqq : Q₁.q ≤ Q₂.q)
    (hu : Q₂.u ≤ Q₁.u)
    (hsplit : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔
      (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule)) :
    Q₁.u.toSubmodule ⊓ P.k.toSubmodule =
      (Q₂.u.toSubmodule ⊓ P.k.toSubmodule) ⊔
        ((Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule) ⊓ P.k.toSubmodule) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hsplit ▸ hx.1)
    let l : Q₂.l := ⟨b, hb.2⟩
    let y : Q₂.q := ⟨x, hqq (Q₁.radical_le_parabolic hx.1)⟩
    let z : Q₂.q := ⟨a, Q₂.radical_le_parabolic ha⟩
    have hz : Q₂.projection z = 0 := (Q₂.projection_kernel z).mpr ha
    have he : z + LieSubalgebra.inclusion Q₂.levi_le_parabolic l = y :=
      Subtype.ext hab
    have hproj : Q₂.projection y = l := by
      rw [← he, map_add, hz, Q₂.projection_levis, zero_add]
    have hbK : b ∈ P.k := by
      have hh := parabolicProjection_mem_compact Q₂ y hx.2
      rw [hproj] at hh
      exact hh
    have haK : a ∈ P.k := by
      have hh := P.k.sub_mem hx.2 hbK
      have heq : x - b = a := by rw [← hab]; abel
      exact heq ▸ hh
    exact Submodule.mem_sup.mpr ⟨a, ⟨ha, haK⟩, b, ⟨hb, hbK⟩, hab⟩
  · exact sup_le (inf_le_inf hu le_rfl) (inf_le_inf inf_le_left le_rfl)

/-- The compact middle degrees add with the dimension of the embedded
relative compact nilradical. This requires only the actual nilradical
decomposition, rather than a cohomological concentration assertion. -/
theorem nested_compact_degree_add (Q₁ : ProperThetaStableParabolic P B₁)
    (Q₂ : ProperThetaStableParabolic P B₂) (hqq : Q₁.q ≤ Q₂.q)
    (hu : Q₂.u ≤ Q₁.u)
    (hsplit : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔
      (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule)) :
    Q₁.degree = Q₂.degree + Module.finrank ℂ
      ↥((Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule) ⊓ P.k.toSubmodule) := by
  have hd : Disjoint (Q₂.u.toSubmodule ⊓ P.k.toSubmodule)
      ((Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule) ⊓ P.k.toSubmodule) :=
    (parabolic_radical_levi_disjoint Q₂).mono inf_le_left (inf_le_left.trans inf_le_right)
  have he := Submodule.finrank_sup_add_finrank_inf_eq
    (Q₂.u.toSubmodule ⊓ P.k.toSubmodule)
    ((Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule) ⊓ P.k.toSubmodule)
  rw [hd.eq_bot, finrank_bot, add_zero,
    ← nested_compact_radical_split Q₁ Q₂ hqq hu hsplit] at he
  exact he

end ClassicalFPP.SectionFour
