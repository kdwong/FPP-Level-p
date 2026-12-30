import ClassicalFPP.SectionFourNestedRelativeCenterProjection
import ClassicalFPP.SectionFourParabolicCartanProjectionTransport
import ClassicalFPP.ParabolicCartanProjection

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

universe u
variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]

/-- The common full Cartan, with its two specified presentations. -/
def nestedRelativeCartanEquiv (N : NestedNormalizedParabolicData Q₁ Q₂) :
    Q₁.C.h ≃ₗ⁅ℂ⁆ Q₂.C.h :=
  LieEquiv.ofEq _ _ (congrArg (fun C : PositiveCartan (ℂ ⊗[ℝ] g₀) ↦
    (C.h : Set (ℂ ⊗[ℝ] g₀)))
    N.commonCartan)

theorem nestedRelativeCartanEquiv_square (N : NestedNormalizedParabolicData Q₁ Q₂) :
    (LieSubalgebra.inclusion Q₂.cartan_le_levi).comp (nestedRelativeCartanEquiv N).toLieHom =
      (LieSubalgebra.inclusion N.levi_le).comp
        (LieSubalgebra.inclusion Q₁.cartan_le_levi) := by
  apply LieHom.ext
  intro x
  rfl

theorem nestedRelative_positive_inclusion (N : NestedNormalizedParabolicData Q₁ Q₂)
    (x : Q₁.leviPositiveRootSubalgebra) :
    LieSubalgebra.inclusion N.levi_le (x : Q₁.l) ∈ Q₂.leviPositiveRootSubalgebra := by
  change ((x : Q₁.l) : ℂ ⊗[ℝ] g₀) ∈
    positiveRootSubalgebra Q₂.C.h Q₂.C.positiveElement
  have he := congrArg (fun C : PositiveCartan (ℂ ⊗[ℝ] g₀) ↦
    positiveRootSubalgebra C.h C.positiveElement) N.commonCartan
  rw [← he]
  exact x.property

theorem nestedRelative_radical_positive (N : NestedNormalizedParabolicData Q₁ Q₂)
    (x : Q₁.u.comap Q₂.l.incl) : (x : Q₂.l) ∈ Q₂.leviPositiveRootSubalgebra := by
  change ((x : Q₂.l) : ℂ ⊗[ℝ] g₀) ∈
    positiveRootSubalgebra Q₂.C.h Q₂.C.positiveElement
  have he := congrArg (fun C : PositiveCartan (ℂ ⊗[ℝ] g₀) ↦
    positiveRootSubalgebra C.h C.positiveElement) N.commonCartan
  rw [← he]
  exact Q₁.radical_le_positiveRootSubalgebra x.property

/-- Composing the genuine relative central projection with any fine-Levi
Cartan projection gives the outer-Levi Cartan projection congruence.
Both the full centre and the specified positive system are retained. -/
theorem nestedRelativeCartanProjection_congruence
    (N : NestedNormalizedParabolicData Q₁ Q₂)
    (p : Subalgebra.center ℂ (U Q₁.l) →ₐ[ℂ] U Q₁.C.h)
    (hp : ∀ z : Subalgebra.center ℂ (U Q₁.l), z.val -
      inc (LieSubalgebra.inclusion Q₁.cartan_le_levi) (p z) ∈
        Submodule.span ℂ {v : U Q₁.l | ∃ (x : Q₁.leviPositiveRootSubalgebra) (w : U Q₁.l),
          v = ι (x : Q₁.l) * w})
    (z : Subalgebra.center ℂ (U Q₂.l)) :
    z.val - inc (LieSubalgebra.inclusion Q₂.cartan_le_levi)
      (((inc (nestedRelativeCartanEquiv N).toLieHom).comp
        (p.comp (nestedRelativeCentralProjection N))) z) ∈
      Submodule.span ℂ {v : U Q₂.l | ∃ (x : Q₂.leviPositiveRootSubalgebra) (w : U Q₂.l),
        v = ι (x : Q₂.l) * w} := by
  let J := Submodule.span ℂ {v : U Q₂.l |
    ∃ (x : Q₂.leviPositiveRootSubalgebra) (w : U Q₂.l), v = ι (x : Q₂.l) * w}
  let j := inc (LieSubalgebra.inclusion N.levi_le)
  let a := nestedRelativeCentralProjection N z
  have h₁ : z.val - j a.val ∈ J := by
    refine (Submodule.span_mono ?_) (nestedRelativeCentralProjection_congruence N z)
    rintro _ ⟨x, w, rfl⟩
    exact ⟨⟨x.val, nestedRelative_radical_positive N x⟩, w, rfl⟩
  have h₂ : j (a.val - inc (LieSubalgebra.inclusion Q₁.cartan_le_levi) (p a)) ∈ J :=
    envelopingMap_mem_positive_left_span (LieSubalgebra.inclusion N.levi_le)
      Q₁.leviPositiveRootSubalgebra Q₂.leviPositiveRootSubalgebra
      (nestedRelative_positive_inclusion N) (hp a)
  have he : j.comp (inc (LieSubalgebra.inclusion Q₁.cartan_le_levi)) =
      (inc (LieSubalgebra.inclusion Q₂.cartan_le_levi)).comp
        (inc (nestedRelativeCartanEquiv N).toLieHom) := by
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp, nestedRelativeCartanEquiv_square]
  change z.val - inc (LieSubalgebra.inclusion Q₂.cartan_le_levi)
    (inc (nestedRelativeCartanEquiv N).toLieHom (p a)) ∈ J
  have hev : j (inc (LieSubalgebra.inclusion Q₁.cartan_le_levi) (p a)) =
      inc (LieSubalgebra.inclusion Q₂.cartan_le_levi)
        (inc (nestedRelativeCartanEquiv N).toLieHom (p a)) := DFunLike.congr_fun he (p a)
  rw [← hev]
  have hsum : z.val - j (inc (LieSubalgebra.inclusion Q₁.cartan_le_levi) (p a)) =
      (z.val - j a.val) + j (a.val - inc (LieSubalgebra.inclusion Q₁.cartan_le_levi) (p a)) := by
    rw [map_sub]
    abel
  rw [hsum]
  exact J.add_mem h₁ h₂

end ClassicalFPP.SectionFour
