import ClassicalFPP.SectionSevenHermitian
import ClassicalFPP.SectionSevenLineTest
import ClassicalFPP.SectionSevenPlaneTest
import ClassicalFPP.SectionSevenCentral
import ClassicalFPP.SectionSevenLineFactors
import ClassicalFPP.SectionSevenPlaneFactors

/-! The two residual deformations in Section 7. -/

noncomputable section
open Representation Module Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open ClassicalFPP.SectionFive (ResidualSigns)
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2048
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing
open LieAlgebra
variable {A g K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {S J : Ray → Representations.{0} P.pairCoordinates} {δ τ : CompactType A}

namespace Family
variable (F : Family P κ S J δ)

local notation "γ" => P.pairCoordinatesConjugation F.real
local notation "η" => fun t ↦ compactAt κ (J t)

variable {c d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)} {allowed : CompactType A → Prop}

/-- For a minimal factor the ordering never changes, so there are
no factors arising from a change of order. -/
theorem minimal_deformation (M : LineMotion d x I) (h : F.LineSymmetry d x I)
    (T : LineTest (n := CompactType.dim) d I (restriction F.action) (typeAt κ δ) (typeAt κ) allowed)
    (ops : ∀ ν, allowed ν → Nonempty (Intertwiners x I (typeAt κ ν) (η)
      (LineFactor d x I) (fun _ _ _ ↦ False))) :
    ∃ ν, allowed ν ∧ ResidualSigns (γ) (J origin) δ ν := by
  obtain ⟨m, hm⟩ := F.occurrence
  obtain ⟨hμ, ν, ha, det⟩ := T.detect M.nonempty m hm
  obtain ⟨L⟩ := ops ν ha
  refine ⟨ν, ha, F.signs (τ := ν) hμ (F.line_forms M hμ h) m det L.fixed ?_ ?_⟩
  · exact fun _ hv _ _ A ↦ A.regular M hv
  · exact fun _ _ _ _ hfalse ↦ hfalse.elim

variable {r m : ℕ} {l : Fin r → ℕ} {y : Fin r → ℝ} {h : ℝ} {j : Fin r}

/-- The exceptional factor. Both the moving set and the threshold
are determined by the original exponents. Permutations of equal degrees
are made before applying the theorem. -/
theorem exceptional_deformation (B : Planes m l y h) (D : FirstDegree l y h j)
    (hj : j ∈ moving l y h) (hi : Inner P)
    (T : PlaneTest l (moving l y h) j (restriction F.action) (typeAt κ δ) (typeAt κ τ))
    (L : Intertwiners y (moving l y h) (typeAt κ τ) (η) (PlaneFactor l y h j)
      (Inversion l y h j)) :
    ResidualSigns (γ) (J origin) δ τ := by
  obtain ⟨f, hf⟩ := F.occurrence
  obtain ⟨hμ, det⟩ := T.detect (fun i ↦ (B.degrees i).1) hj f hf
  exact F.signs (τ := τ) hμ (F.inner_forms hi) f det L.fixed
    (fun _ hv _ _ A ↦ A.regular B D hv) (fun _ hv _ _ A ↦ A.normalized B D hv)

end Family

variable {c d : ℕ} {x : Fin c → ℝ} {allowed : CompactType A → Prop}
    {J₀ : Representations.{0} P.pairCoordinates} (real : P.AdjointDefinedOverReal)

/-- Compact and Langlands realizations of the minimal principal series
with fixed initial constituent. The allowed types are the constituents
of the Clifford target. -/
def MinimalSeries (x : Fin c → ℝ) (d : ℕ) (δ : CompactType A)
    (allowed : CompactType A → Prop) (J₀ : Representations.{0} P.pairCoordinates)
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) : Prop :=
  ∀ I, LineMotion d x I →
    ∃ (S J : Ray → Representations.{0} P.pairCoordinates) (F : Family P κ S J δ),
      J origin = J₀ ∧ F.LineSymmetry d x I ∧ LineTest (n := CompactType.dim) d I (restriction F.action) (typeAt κ δ) (typeAt κ) allowed ∧
      ∀ ν, allowed ν → Nonempty (Intertwiners x I (typeAt κ ν)
        (fun t ↦ compactAt κ (J t)) (LineFactor d x I) (fun _ _ _ ↦ False))

/-- Lemma 7.1, for the indicated minimal principal series. The
split zero is the odd split consequence of the initial Hermitian form. -/
theorem lemma71 (hc : 0 < c) (hn : ∀ i, 0 ≤ x i)
    (hz : d = 0 → c % 2 = 1 → ∃ i, x i = 0)
    (out : IntegralDatum.Violation d (minimalParameter d x))
    (B : MinimalSeries (P := P) x d δ allowed J₀ κ) :
    ∃ ν, allowed ν ∧ ResidualSigns (P.pairCoordinatesConjugation real) J₀ δ ν := by
  obtain ⟨I, M⟩ := minimal_motion hc hn hz out
  obtain ⟨S, J, F, rfl, h, T, ops⟩ := B I M
  exact F.minimal_deformation M h T ops

end ClassicalFPP.SectionSeven
